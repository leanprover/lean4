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
lean_object* l_Lean_registerPersistentEnvExtensionUnsafe___redArg(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_registerSimpleScopedEnvExtension___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___closed__0 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtension___redArg___closed__0_value;
static const lean_closure_object l_Lean_registerSimpleScopedEnvExtension___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___closed__1 = (const lean_object*)&l_Lean_registerSimpleScopedEnvExtension___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg(lean_object* v_ofOLeanEntry_117_, lean_object* v_addImportedEntry_118_, lean_object* v_as_119_, size_t v_sz_120_, size_t v_i_121_, lean_object* v_b_122_, lean_object* v___y_123_){
_start:
{
lean_object* v_a_126_; uint8_t v___x_130_; 
v___x_130_ = lean_usize_dec_lt(v_i_121_, v_sz_120_);
if (v___x_130_ == 0)
{
lean_object* v___x_131_; 
lean_dec(v_addImportedEntry_118_);
lean_dec_ref(v_ofOLeanEntry_117_);
v___x_131_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_131_, 0, v_b_122_);
return v___x_131_;
}
else
{
lean_object* v_a_132_; 
v_a_132_ = lean_array_uget_borrowed(v_as_119_, v_i_121_);
if (lean_obj_tag(v_a_132_) == 0)
{
lean_object* v_a_133_; lean_object* v___x_134_; 
v_a_133_ = lean_ctor_get(v_a_132_, 0);
lean_inc_ref(v_ofOLeanEntry_117_);
lean_inc_ref(v___y_123_);
lean_inc(v_a_133_);
lean_inc(v_b_122_);
v___x_134_ = lean_apply_4(v_ofOLeanEntry_117_, v_b_122_, v_a_133_, v___y_123_, lean_box(0));
if (lean_ptr_tag(v___x_134_) == 0)
{
lean_object* v_a_135_; lean_object* v___x_136_; 
v_a_135_ = lean_ctor_get(v___x_134_, 0);
lean_inc(v_a_135_);
lean_dec_ref_known(v___x_134_, 1);
lean_inc(v_addImportedEntry_118_);
v___x_136_ = lean_apply_2(v_addImportedEntry_118_, v_b_122_, v_a_135_);
v_a_126_ = v___x_136_;
goto v___jp_125_;
}
else
{
lean_object* v_a_137_; lean_object* v___x_139_; uint8_t v_isShared_140_; uint8_t v_isSharedCheck_144_; 
lean_dec(v_b_122_);
lean_dec(v_addImportedEntry_118_);
lean_dec_ref(v_ofOLeanEntry_117_);
v_a_137_ = lean_ctor_get(v___x_134_, 0);
v_isSharedCheck_144_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_144_ == 0)
{
v___x_139_ = v___x_134_;
v_isShared_140_ = v_isSharedCheck_144_;
goto v_resetjp_138_;
}
else
{
lean_inc(v_a_137_);
lean_dec(v___x_134_);
v___x_139_ = lean_box(0);
v_isShared_140_ = v_isSharedCheck_144_;
goto v_resetjp_138_;
}
v_resetjp_138_:
{
lean_object* v___x_142_; 
if (v_isShared_140_ == 0)
{
v___x_142_ = v___x_139_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_143_; 
v_reuseFailAlloc_143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_143_, 0, v_a_137_);
v___x_142_ = v_reuseFailAlloc_143_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
return v___x_142_;
}
}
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg___boxed(lean_object* v_ofOLeanEntry_145_, lean_object* v_addImportedEntry_146_, lean_object* v_as_147_, lean_object* v_sz_148_, lean_object* v_i_149_, lean_object* v_b_150_, lean_object* v___y_151_, lean_object* v___y_152_){
_start:
{
size_t v_sz_boxed_153_; size_t v_i_boxed_154_; lean_object* v_res_155_; 
v_sz_boxed_153_ = lean_unbox_usize(v_sz_148_);
lean_dec(v_sz_148_);
v_i_boxed_154_ = lean_unbox_usize(v_i_149_);
lean_dec(v_i_149_);
v_res_155_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg(v_ofOLeanEntry_145_, v_addImportedEntry_146_, v_as_147_, v_sz_boxed_153_, v_i_boxed_154_, v_b_150_, v___y_151_);
lean_dec_ref(v___y_151_);
lean_dec_ref(v_as_147_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg(lean_object* v_ofOLeanEntry_156_, lean_object* v_addImportedEntry_157_, lean_object* v_as_158_, size_t v_sz_159_, size_t v_i_160_, lean_object* v_b_161_, lean_object* v___y_162_){
_start:
{
lean_object* v_a_165_; uint8_t v___x_169_; 
v___x_169_ = lean_usize_dec_lt(v_i_160_, v_sz_159_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; 
lean_dec(v_addImportedEntry_157_);
lean_dec_ref(v_ofOLeanEntry_156_);
v___x_170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_170_, 0, v_b_161_);
return v___x_170_;
}
else
{
lean_object* v_a_171_; lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v___x_174_; 
v_a_171_ = lean_array_uget_borrowed(v_as_158_, v_i_160_);
v___x_172_ = lean_array_get_size(v_a_171_);
v___x_173_ = lean_unsigned_to_nat(0u);
v___x_174_ = lean_nat_dec_eq(v___x_172_, v___x_173_);
if (v___x_174_ == 0)
{
size_t v_sz_175_; size_t v___x_176_; lean_object* v___x_177_; 
v_sz_175_ = lean_array_size(v_a_171_);
v___x_176_ = ((size_t)0ULL);
lean_inc(v_addImportedEntry_157_);
lean_inc_ref(v_ofOLeanEntry_156_);
v___x_177_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg(v_ofOLeanEntry_156_, v_addImportedEntry_157_, v_a_171_, v_sz_175_, v___x_176_, v_b_161_, v___y_162_);
if (lean_ptr_tag(v___x_177_) == 0)
{
lean_object* v_a_178_; 
v_a_178_ = lean_ctor_get(v___x_177_, 0);
lean_inc(v_a_178_);
lean_dec_ref_known(v___x_177_, 1);
v_a_165_ = v_a_178_;
goto v___jp_164_;
}
else
{
lean_dec(v_addImportedEntry_157_);
lean_dec_ref(v_ofOLeanEntry_156_);
return v___x_177_;
}
}
else
{
v_a_165_ = v_b_161_;
goto v___jp_164_;
}
}
v___jp_164_:
{
size_t v___x_166_; size_t v___x_167_; 
v___x_166_ = ((size_t)1ULL);
v___x_167_ = lean_usize_add(v_i_160_, v___x_166_);
v_i_160_ = v___x_167_;
v_b_161_ = v_a_165_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg___boxed(lean_object* v_ofOLeanEntry_179_, lean_object* v_addImportedEntry_180_, lean_object* v_as_181_, lean_object* v_sz_182_, lean_object* v_i_183_, lean_object* v_b_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
size_t v_sz_boxed_187_; size_t v_i_boxed_188_; lean_object* v_res_189_; 
v_sz_boxed_187_ = lean_unbox_usize(v_sz_182_);
lean_dec(v_sz_182_);
v_i_boxed_188_ = lean_unbox_usize(v_i_183_);
lean_dec(v_i_183_);
v_res_189_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg(v_ofOLeanEntry_179_, v_addImportedEntry_180_, v_as_181_, v_sz_boxed_187_, v_i_boxed_188_, v_b_184_, v___y_185_);
lean_dec_ref(v___y_185_);
lean_dec_ref(v_as_181_);
return v_res_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___redArg(lean_object* v_mkInitial_190_, lean_object* v_ofOLeanEntry_191_, lean_object* v_addImportedEntry_192_, lean_object* v_as_193_, lean_object* v_a_194_){
_start:
{
lean_object* v___x_196_; 
v___x_196_ = lean_apply_1(v_mkInitial_190_, lean_box(0));
if (lean_ptr_tag(v___x_196_) == 0)
{
lean_object* v_a_197_; size_t v_sz_198_; size_t v___x_199_; lean_object* v___x_200_; 
v_a_197_ = lean_ctor_get(v___x_196_, 0);
lean_inc(v_a_197_);
lean_dec_ref_known(v___x_196_, 1);
v_sz_198_ = lean_array_size(v_as_193_);
v___x_199_ = ((size_t)0ULL);
v___x_200_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg(v_ofOLeanEntry_191_, v_addImportedEntry_192_, v_as_193_, v_sz_198_, v___x_199_, v_a_197_, v_a_194_);
return v___x_200_;
}
else
{
lean_dec(v_addImportedEntry_192_);
lean_dec_ref(v_ofOLeanEntry_191_);
return v___x_196_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___redArg___boxed(lean_object* v_mkInitial_201_, lean_object* v_ofOLeanEntry_202_, lean_object* v_addImportedEntry_203_, lean_object* v_as_204_, lean_object* v_a_205_, lean_object* v_a_206_){
_start:
{
lean_object* v_res_207_; 
v_res_207_ = l_Lean_ScopedEnvExtension_addImportedGlobals___redArg(v_mkInitial_201_, v_ofOLeanEntry_202_, v_addImportedEntry_203_, v_as_204_, v_a_205_);
lean_dec_ref(v_a_205_);
lean_dec_ref(v_as_204_);
return v_res_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals(lean_object* v_00_u03c3_208_, lean_object* v_00_u03b1_209_, lean_object* v_00_u03b2_210_, lean_object* v_mkInitial_211_, lean_object* v_ofOLeanEntry_212_, lean_object* v_addImportedEntry_213_, lean_object* v_as_214_, lean_object* v_a_215_){
_start:
{
lean_object* v___x_217_; 
v___x_217_ = l_Lean_ScopedEnvExtension_addImportedGlobals___redArg(v_mkInitial_211_, v_ofOLeanEntry_212_, v_addImportedEntry_213_, v_as_214_, v_a_215_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___boxed(lean_object* v_00_u03c3_218_, lean_object* v_00_u03b1_219_, lean_object* v_00_u03b2_220_, lean_object* v_mkInitial_221_, lean_object* v_ofOLeanEntry_222_, lean_object* v_addImportedEntry_223_, lean_object* v_as_224_, lean_object* v_a_225_, lean_object* v_a_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l_Lean_ScopedEnvExtension_addImportedGlobals(v_00_u03c3_218_, v_00_u03b1_219_, v_00_u03b2_220_, v_mkInitial_221_, v_ofOLeanEntry_222_, v_addImportedEntry_223_, v_as_224_, v_a_225_);
lean_dec_ref(v_a_225_);
lean_dec_ref(v_as_224_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0(lean_object* v_00_u03b1_228_, lean_object* v_00_u03c3_229_, lean_object* v_00_u03b2_230_, lean_object* v_ofOLeanEntry_231_, lean_object* v_addImportedEntry_232_, lean_object* v_as_233_, size_t v_sz_234_, size_t v_i_235_, lean_object* v_b_236_, lean_object* v___y_237_){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg(v_ofOLeanEntry_231_, v_addImportedEntry_232_, v_as_233_, v_sz_234_, v_i_235_, v_b_236_, v___y_237_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___boxed(lean_object* v_00_u03b1_240_, lean_object* v_00_u03c3_241_, lean_object* v_00_u03b2_242_, lean_object* v_ofOLeanEntry_243_, lean_object* v_addImportedEntry_244_, lean_object* v_as_245_, lean_object* v_sz_246_, lean_object* v_i_247_, lean_object* v_b_248_, lean_object* v___y_249_, lean_object* v___y_250_){
_start:
{
size_t v_sz_boxed_251_; size_t v_i_boxed_252_; lean_object* v_res_253_; 
v_sz_boxed_251_ = lean_unbox_usize(v_sz_246_);
lean_dec(v_sz_246_);
v_i_boxed_252_ = lean_unbox_usize(v_i_247_);
lean_dec(v_i_247_);
v_res_253_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0(v_00_u03b1_240_, v_00_u03c3_241_, v_00_u03b2_242_, v_ofOLeanEntry_243_, v_addImportedEntry_244_, v_as_245_, v_sz_boxed_251_, v_i_boxed_252_, v_b_248_, v___y_249_);
lean_dec_ref(v___y_249_);
lean_dec_ref(v_as_245_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1(lean_object* v_00_u03b1_254_, lean_object* v_00_u03c3_255_, lean_object* v_00_u03b2_256_, lean_object* v_ofOLeanEntry_257_, lean_object* v_addImportedEntry_258_, lean_object* v_as_259_, size_t v_sz_260_, size_t v_i_261_, lean_object* v_b_262_, lean_object* v___y_263_){
_start:
{
lean_object* v___x_265_; 
v___x_265_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg(v_ofOLeanEntry_257_, v_addImportedEntry_258_, v_as_259_, v_sz_260_, v_i_261_, v_b_262_, v___y_263_);
return v___x_265_;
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
v_res_279_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1(v_00_u03b1_266_, v_00_u03c3_267_, v_00_u03b2_268_, v_ofOLeanEntry_269_, v_addImportedEntry_270_, v_as_271_, v_sz_boxed_277_, v_i_boxed_278_, v_b_274_, v___y_275_);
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
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0(lean_object* v_x_414_, lean_object* v___y_415_, lean_object* v___y_416_){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_418_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__1));
v___x_419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_419_, 0, v___x_418_);
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___boxed(lean_object* v_x_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_){
_start:
{
lean_object* v_res_424_; 
v_res_424_ = l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0(v_x_420_, v___y_421_, v___y_422_);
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
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial___redArg(lean_object* v_descr_471_){
_start:
{
lean_object* v_mkInitial_473_; lean_object* v___x_474_; 
v_mkInitial_473_ = lean_ctor_get(v_descr_471_, 1);
lean_inc_ref(v_mkInitial_473_);
lean_dec_ref(v_descr_471_);
v___x_474_ = lean_apply_1(v_mkInitial_473_, lean_box(0));
if (lean_ptr_tag(v___x_474_) == 0)
{
lean_object* v_a_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_492_; 
v_a_475_ = lean_ctor_get(v___x_474_, 0);
v_isSharedCheck_492_ = !lean_is_exclusive(v___x_474_);
if (v_isSharedCheck_492_ == 0)
{
v___x_477_ = v___x_474_;
v_isShared_478_ = v_isSharedCheck_492_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_a_475_);
lean_dec(v___x_474_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_492_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v___x_479_; lean_object* v___x_480_; uint8_t v___x_481_; uint8_t v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_490_; 
v___x_479_ = lean_thunk_pure(v_a_475_);
v___x_480_ = l_Lean_NameSet_empty;
v___x_481_ = 1;
v___x_482_ = 0;
v___x_483_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_484_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_484_, 0, v___x_479_);
lean_ctor_set(v___x_484_, 1, v___x_480_);
lean_ctor_set(v___x_484_, 2, v___x_483_);
lean_ctor_set_uint8(v___x_484_, sizeof(void*)*3, v___x_481_);
lean_ctor_set_uint8(v___x_484_, sizeof(void*)*3 + 1, v___x_482_);
v___x_485_ = lean_box(0);
v___x_486_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_486_, 0, v___x_484_);
lean_ctor_set(v___x_486_, 1, v___x_485_);
v___x_487_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4);
v___x_488_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_488_, 0, v___x_486_);
lean_ctor_set(v___x_488_, 1, v___x_487_);
lean_ctor_set(v___x_488_, 2, v___x_485_);
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 0, v___x_488_);
v___x_490_ = v___x_477_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v___x_488_);
v___x_490_ = v_reuseFailAlloc_491_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
return v___x_490_;
}
}
}
else
{
lean_object* v_a_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_500_; 
v_a_493_ = lean_ctor_get(v___x_474_, 0);
v_isSharedCheck_500_ = !lean_is_exclusive(v___x_474_);
if (v_isSharedCheck_500_ == 0)
{
v___x_495_ = v___x_474_;
v_isShared_496_ = v_isSharedCheck_500_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_a_493_);
lean_dec(v___x_474_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_500_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v___x_498_; 
if (v_isShared_496_ == 0)
{
v___x_498_ = v___x_495_;
goto v_reusejp_497_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v_a_493_);
v___x_498_ = v_reuseFailAlloc_499_;
goto v_reusejp_497_;
}
v_reusejp_497_:
{
return v___x_498_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial___redArg___boxed(lean_object* v_descr_501_, lean_object* v_a_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_Lean_ScopedEnvExtension_mkInitial___redArg(v_descr_501_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial(lean_object* v_00_u03b1_504_, lean_object* v_00_u03b2_505_, lean_object* v_00_u03c3_506_, lean_object* v_descr_507_){
_start:
{
lean_object* v___x_509_; 
v___x_509_ = l_Lean_ScopedEnvExtension_mkInitial___redArg(v_descr_507_);
return v___x_509_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial___boxed(lean_object* v_00_u03b1_510_, lean_object* v_00_u03b2_511_, lean_object* v_00_u03c3_512_, lean_object* v_descr_513_, lean_object* v_a_514_){
_start:
{
lean_object* v_res_515_; 
v_res_515_ = l_Lean_ScopedEnvExtension_mkInitial(v_00_u03b1_510_, v_00_u03b2_511_, v_00_u03c3_512_, v_descr_513_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(lean_object* v_a_516_, lean_object* v_x_517_){
_start:
{
if (!lean_is_scalar(v_x_517_))
{
lean_object* v_key_519_; lean_object* v_value_520_; lean_object* v_tail_521_; uint8_t v___x_522_; 
v_key_519_ = lean_ctor_get(v_x_517_, 0);
v_value_520_ = lean_ctor_get(v_x_517_, 1);
v_tail_521_ = lean_ctor_get(v_x_517_, 2);
v___x_522_ = lean_name_eq(v_key_519_, v_a_516_);
if (v___x_522_ == 0)
{
v_x_517_ = v_tail_521_;
goto _start;
}
else
{
lean_object* v___x_524_; 
lean_inc(v_value_520_);
v___x_524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_524_, 0, v_value_520_);
return v___x_524_;
}
}
else
{
lean_object* v___x_518_; 
v___x_518_ = lean_box(0);
return v___x_518_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_a_525_, lean_object* v_x_526_){
_start:
{
lean_object* v_res_527_; 
v_res_527_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(v_a_525_, v_x_526_);
lean_dec(v_x_526_);
lean_dec(v_a_525_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(lean_object* v_m_528_, lean_object* v_a_529_){
_start:
{
lean_object* v_buckets_530_; lean_object* v___x_531_; uint64_t v___y_533_; 
v_buckets_530_ = lean_ctor_get(v_m_528_, 1);
v___x_531_ = lean_array_get_size(v_buckets_530_);
if (lean_obj_tag(v_a_529_) == 0)
{
uint64_t v___x_547_; 
v___x_547_ = 1723ULL;
v___y_533_ = v___x_547_;
goto v___jp_532_;
}
else
{
uint64_t v_hash_548_; 
v_hash_548_ = lean_ctor_get_uint64(v_a_529_, sizeof(void*)*2);
v___y_533_ = v_hash_548_;
goto v___jp_532_;
}
v___jp_532_:
{
uint64_t v___x_534_; uint64_t v___x_535_; uint64_t v_fold_536_; uint64_t v___x_537_; uint64_t v___x_538_; uint64_t v___x_539_; size_t v___x_540_; size_t v___x_541_; size_t v___x_542_; size_t v___x_543_; size_t v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_534_ = 32ULL;
v___x_535_ = lean_uint64_shift_right(v___y_533_, v___x_534_);
v_fold_536_ = lean_uint64_xor(v___y_533_, v___x_535_);
v___x_537_ = 16ULL;
v___x_538_ = lean_uint64_shift_right(v_fold_536_, v___x_537_);
v___x_539_ = lean_uint64_xor(v_fold_536_, v___x_538_);
v___x_540_ = lean_uint64_to_usize(v___x_539_);
v___x_541_ = lean_usize_of_nat(v___x_531_);
v___x_542_ = ((size_t)1ULL);
v___x_543_ = lean_usize_sub(v___x_541_, v___x_542_);
v___x_544_ = lean_usize_land(v___x_540_, v___x_543_);
v___x_545_ = lean_array_uget_borrowed(v_buckets_530_, v___x_544_);
v___x_546_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(v_a_529_, v___x_545_);
return v___x_546_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg___boxed(lean_object* v_m_549_, lean_object* v_a_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_m_549_, v_a_550_);
lean_dec(v_a_550_);
lean_dec_ref(v_m_549_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_keys_552_, lean_object* v_vals_553_, lean_object* v_k_554_, lean_object* v_miss_555_, size_t v_i_556_){
_start:
{
size_t v___x_557_; uint8_t v___x_558_; 
v___x_557_ = lean_array_size(v_keys_552_);
v___x_558_ = lean_usize_dec_lt(v_i_556_, v___x_557_);
if (v___x_558_ == 0)
{
lean_inc(v_miss_555_);
return v_miss_555_;
}
else
{
lean_object* v_key_559_; uint8_t v___x_560_; 
v_key_559_ = lean_array_uget_borrowed(v_keys_552_, v_i_556_);
v___x_560_ = lean_name_eq(v_k_554_, v_key_559_);
if (v___x_560_ == 0)
{
size_t v___x_561_; size_t v___x_562_; 
v___x_561_ = ((size_t)1ULL);
v___x_562_ = lean_usize_add(v_i_556_, v___x_561_);
v_i_556_ = v___x_562_;
goto _start;
}
else
{
lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_564_ = lean_array_uget_borrowed(v_vals_553_, v_i_556_);
lean_inc(v___x_564_);
v___x_565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_565_, 0, v___x_564_);
return v___x_565_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_keys_566_, lean_object* v_vals_567_, lean_object* v_k_568_, lean_object* v_miss_569_, lean_object* v_i_570_){
_start:
{
size_t v_i_boxed_571_; lean_object* v_res_572_; 
v_i_boxed_571_ = lean_unbox_usize(v_i_570_);
lean_dec(v_i_570_);
v_res_572_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(v_keys_566_, v_vals_567_, v_k_568_, v_miss_569_, v_i_boxed_571_);
lean_dec(v_miss_569_);
lean_dec(v_k_568_);
lean_dec_ref(v_vals_567_);
lean_dec_ref(v_keys_566_);
return v_res_572_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(lean_object* v_x_573_, size_t v_x_574_, lean_object* v_x_575_){
_start:
{
if (lean_ptr_tag(v_x_573_) == 0)
{
lean_object* v_es_576_; lean_object* v___x_577_; size_t v___x_578_; size_t v___x_579_; lean_object* v_j_580_; lean_object* v___x_581_; 
v_es_576_ = lean_ctor_get(v_x_573_, 0);
v___x_577_ = lean_box(2);
v___x_578_ = ((size_t)31ULL);
v___x_579_ = lean_usize_land(v_x_574_, v___x_578_);
v_j_580_ = lean_usize_to_nat(v___x_579_);
v___x_581_ = lean_array_get_borrowed(v___x_577_, v_es_576_, v_j_580_);
lean_dec(v_j_580_);
switch(lean_obj_tag(v___x_581_))
{
case 0:
{
lean_object* v_key_582_; lean_object* v_val_583_; uint8_t v___x_584_; 
v_key_582_ = lean_ctor_get(v___x_581_, 0);
v_val_583_ = lean_ctor_get(v___x_581_, 1);
v___x_584_ = lean_name_eq(v_x_575_, v_key_582_);
if (v___x_584_ == 0)
{
lean_object* v___x_585_; 
v___x_585_ = lean_box(0);
return v___x_585_;
}
else
{
lean_object* v___x_586_; 
lean_inc(v_val_583_);
v___x_586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_586_, 0, v_val_583_);
return v___x_586_;
}
}
case 1:
{
lean_object* v_node_587_; size_t v___x_588_; size_t v___x_589_; 
v_node_587_ = lean_ctor_get(v___x_581_, 0);
v___x_588_ = ((size_t)5ULL);
v___x_589_ = lean_usize_shift_right(v_x_574_, v___x_588_);
v_x_573_ = v_node_587_;
v_x_574_ = v___x_589_;
goto _start;
}
case 2:
{
lean_object* v___x_591_; 
v___x_591_ = lean_box(0);
return v___x_591_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_592_; lean_object* v_vs_593_; lean_object* v___x_594_; size_t v_i_595_; lean_object* v___x_596_; 
v_ks_592_ = lean_ctor_get(v_x_573_, 0);
v_vs_593_ = lean_ctor_get(v_x_573_, 1);
v___x_594_ = lean_box(0);
v_i_595_ = ((size_t)0ULL);
v___x_596_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(v_ks_592_, v_vs_593_, v_x_575_, v___x_594_, v_i_595_);
return v___x_596_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_597_, lean_object* v_x_598_, lean_object* v_x_599_){
_start:
{
size_t v_x_1015__boxed_600_; lean_object* v_res_601_; 
v_x_1015__boxed_600_ = lean_unbox_usize(v_x_598_);
lean_dec(v_x_598_);
v_res_601_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(v_x_597_, v_x_1015__boxed_600_, v_x_599_);
lean_dec(v_x_599_);
lean_dec_ref(v_x_597_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(lean_object* v_x_602_, lean_object* v_x_603_){
_start:
{
uint64_t v___y_605_; 
if (lean_obj_tag(v_x_603_) == 0)
{
uint64_t v___x_608_; 
v___x_608_ = 1723ULL;
v___y_605_ = v___x_608_;
goto v___jp_604_;
}
else
{
uint64_t v_hash_609_; 
v_hash_609_ = lean_ctor_get_uint64(v_x_603_, sizeof(void*)*2);
v___y_605_ = v_hash_609_;
goto v___jp_604_;
}
v___jp_604_:
{
size_t v___x_606_; lean_object* v___x_607_; 
v___x_606_ = lean_uint64_to_usize(v___y_605_);
v___x_607_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(v_x_602_, v___x_606_, v_x_603_);
return v___x_607_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg___boxed(lean_object* v_x_610_, lean_object* v_x_611_){
_start:
{
lean_object* v_res_612_; 
v_res_612_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(v_x_610_, v_x_611_);
lean_dec(v_x_611_);
lean_dec_ref(v_x_610_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(lean_object* v_x_613_, lean_object* v_x_614_){
_start:
{
uint8_t v_stage_u2081_615_; 
v_stage_u2081_615_ = lean_ctor_get_uint8(v_x_613_, sizeof(void*)*2);
if (v_stage_u2081_615_ == 0)
{
lean_object* v_map_u2081_616_; lean_object* v_map_u2082_617_; lean_object* v___x_618_; 
v_map_u2081_616_ = lean_ctor_get(v_x_613_, 0);
v_map_u2082_617_ = lean_ctor_get(v_x_613_, 1);
v___x_618_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(v_map_u2082_617_, v_x_614_);
if (!lean_is_scalar(v___x_618_))
{
return v___x_618_;
}
else
{
lean_object* v___x_619_; 
v___x_619_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_map_u2081_616_, v_x_614_);
return v___x_619_;
}
}
else
{
lean_object* v_map_u2081_620_; lean_object* v___x_621_; 
v_map_u2081_620_ = lean_ctor_get(v_x_613_, 0);
v___x_621_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_map_u2081_620_, v_x_614_);
return v___x_621_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg___boxed(lean_object* v_x_622_, lean_object* v_x_623_){
_start:
{
lean_object* v_res_624_; 
v_res_624_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_x_622_, v_x_623_);
lean_dec(v_x_623_);
lean_dec_ref(v_x_622_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(lean_object* v_a_625_, lean_object* v_b_626_, lean_object* v_x_627_){
_start:
{
if (!lean_is_scalar(v_x_627_))
{
lean_object* v_key_628_; lean_object* v_value_629_; lean_object* v_tail_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_642_; 
v_key_628_ = lean_ctor_get(v_x_627_, 0);
v_value_629_ = lean_ctor_get(v_x_627_, 1);
v_tail_630_ = lean_ctor_get(v_x_627_, 2);
v_isSharedCheck_642_ = !lean_is_exclusive(v_x_627_);
if (v_isSharedCheck_642_ == 0)
{
v___x_632_ = v_x_627_;
v_isShared_633_ = v_isSharedCheck_642_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_tail_630_);
lean_inc(v_value_629_);
lean_inc(v_key_628_);
lean_dec(v_x_627_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_642_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
uint8_t v___x_634_; 
v___x_634_ = lean_name_eq(v_key_628_, v_a_625_);
if (v___x_634_ == 0)
{
lean_object* v___x_635_; lean_object* v___x_637_; 
v___x_635_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(v_a_625_, v_b_626_, v_tail_630_);
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 2, v___x_635_);
v___x_637_ = v___x_632_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v_key_628_);
lean_ctor_set(v_reuseFailAlloc_638_, 1, v_value_629_);
lean_ctor_set(v_reuseFailAlloc_638_, 2, v___x_635_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
else
{
lean_object* v___x_640_; 
lean_dec(v_value_629_);
lean_dec(v_key_628_);
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 1, v_b_626_);
lean_ctor_set(v___x_632_, 0, v_a_625_);
v___x_640_ = v___x_632_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v_a_625_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v_b_626_);
lean_ctor_set(v_reuseFailAlloc_641_, 2, v_tail_630_);
v___x_640_ = v_reuseFailAlloc_641_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
return v___x_640_;
}
}
}
}
else
{
lean_dec(v_b_626_);
lean_dec(v_a_625_);
return v_x_627_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15___redArg(lean_object* v_x_643_, lean_object* v_x_644_){
_start:
{
if (!lean_is_scalar(v_x_644_))
{
lean_object* v_key_645_; lean_object* v_value_646_; lean_object* v_tail_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_673_; 
v_key_645_ = lean_ctor_get(v_x_644_, 0);
v_value_646_ = lean_ctor_get(v_x_644_, 1);
v_tail_647_ = lean_ctor_get(v_x_644_, 2);
v_isSharedCheck_673_ = !lean_is_exclusive(v_x_644_);
if (v_isSharedCheck_673_ == 0)
{
v___x_649_ = v_x_644_;
v_isShared_650_ = v_isSharedCheck_673_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_tail_647_);
lean_inc(v_value_646_);
lean_inc(v_key_645_);
lean_dec(v_x_644_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_673_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v___x_651_; uint64_t v___y_653_; 
v___x_651_ = lean_array_get_size(v_x_643_);
if (lean_obj_tag(v_key_645_) == 0)
{
uint64_t v___x_671_; 
v___x_671_ = 1723ULL;
v___y_653_ = v___x_671_;
goto v___jp_652_;
}
else
{
uint64_t v_hash_672_; 
v_hash_672_ = lean_ctor_get_uint64(v_key_645_, sizeof(void*)*2);
v___y_653_ = v_hash_672_;
goto v___jp_652_;
}
v___jp_652_:
{
uint64_t v___x_654_; uint64_t v___x_655_; uint64_t v_fold_656_; uint64_t v___x_657_; uint64_t v___x_658_; uint64_t v___x_659_; size_t v___x_660_; size_t v___x_661_; size_t v___x_662_; size_t v___x_663_; size_t v___x_664_; lean_object* v___x_665_; lean_object* v___x_667_; 
v___x_654_ = 32ULL;
v___x_655_ = lean_uint64_shift_right(v___y_653_, v___x_654_);
v_fold_656_ = lean_uint64_xor(v___y_653_, v___x_655_);
v___x_657_ = 16ULL;
v___x_658_ = lean_uint64_shift_right(v_fold_656_, v___x_657_);
v___x_659_ = lean_uint64_xor(v_fold_656_, v___x_658_);
v___x_660_ = lean_uint64_to_usize(v___x_659_);
v___x_661_ = lean_usize_of_nat(v___x_651_);
v___x_662_ = ((size_t)1ULL);
v___x_663_ = lean_usize_sub(v___x_661_, v___x_662_);
v___x_664_ = lean_usize_land(v___x_660_, v___x_663_);
v___x_665_ = lean_array_uget_borrowed(v_x_643_, v___x_664_);
lean_inc(v___x_665_);
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 2, v___x_665_);
v___x_667_ = v___x_649_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v_key_645_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v_value_646_);
lean_ctor_set(v_reuseFailAlloc_670_, 2, v___x_665_);
v___x_667_ = v_reuseFailAlloc_670_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
lean_object* v___x_668_; 
v___x_668_ = lean_array_uset(v_x_643_, v___x_664_, v___x_667_);
v_x_643_ = v___x_668_;
v_x_644_ = v_tail_647_;
goto _start;
}
}
}
}
else
{
return v_x_643_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13___redArg(lean_object* v_i_674_, lean_object* v_source_675_, lean_object* v_target_676_){
_start:
{
lean_object* v___x_677_; uint8_t v___x_678_; 
v___x_677_ = lean_array_get_size(v_source_675_);
v___x_678_ = lean_nat_dec_lt(v_i_674_, v___x_677_);
if (v___x_678_ == 0)
{
lean_dec_ref(v_source_675_);
lean_dec(v_i_674_);
return v_target_676_;
}
else
{
lean_object* v_xs_679_; lean_object* v_es_680_; lean_object* v___x_681_; lean_object* v_source_682_; lean_object* v_target_683_; lean_object* v___x_684_; lean_object* v___x_685_; 
v_xs_679_ = lean_ensure_exclusive_array(v_source_675_);
v_es_680_ = lean_array_fget_borrowed(v_xs_679_, v_i_674_);
v___x_681_ = lean_box(0);
v_source_682_ = lean_array_fset_exclusive_no_dec(v_xs_679_, v_i_674_, v___x_681_);
v_target_683_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15___redArg(v_target_676_, v_es_680_);
v___x_684_ = lean_unsigned_to_nat(1u);
v___x_685_ = lean_nat_add(v_i_674_, v___x_684_);
lean_dec(v_i_674_);
v_i_674_ = v___x_685_;
v_source_675_ = v_source_682_;
v_target_676_ = v_target_683_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9___redArg(lean_object* v_data_687_){
_start:
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v_nbuckets_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
v___x_688_ = lean_array_get_size(v_data_687_);
v___x_689_ = lean_unsigned_to_nat(2u);
v_nbuckets_690_ = lean_nat_mul(v___x_688_, v___x_689_);
v___x_691_ = lean_unsigned_to_nat(0u);
v___x_692_ = lean_box(0);
v___x_693_ = lean_mk_array(v_nbuckets_690_, v___x_692_);
v___x_694_ = lean_array_propagate_mark(v_data_687_, v___x_693_);
v___x_695_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13___redArg(v___x_691_, v_data_687_, v___x_694_);
return v___x_695_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(lean_object* v_a_696_, lean_object* v_x_697_){
_start:
{
if (!lean_is_scalar(v_x_697_))
{
lean_object* v_key_699_; lean_object* v_tail_700_; uint8_t v___x_701_; 
v_key_699_ = lean_ctor_get(v_x_697_, 0);
v_tail_700_ = lean_ctor_get(v_x_697_, 2);
v___x_701_ = lean_name_eq(v_key_699_, v_a_696_);
if (v___x_701_ == 0)
{
v_x_697_ = v_tail_700_;
goto _start;
}
else
{
return v___x_701_;
}
}
else
{
uint8_t v___x_698_; 
v___x_698_ = 0;
return v___x_698_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg___boxed(lean_object* v_a_703_, lean_object* v_x_704_){
_start:
{
uint8_t v_res_705_; lean_object* v_r_706_; 
v_res_705_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(v_a_703_, v_x_704_);
lean_dec(v_x_704_);
lean_dec(v_a_703_);
v_r_706_ = lean_box(v_res_705_);
return v_r_706_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4___redArg(lean_object* v_m_707_, lean_object* v_a_708_, lean_object* v_b_709_){
_start:
{
lean_object* v_size_710_; lean_object* v_buckets_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_757_; 
v_size_710_ = lean_ctor_get(v_m_707_, 0);
v_buckets_711_ = lean_ctor_get(v_m_707_, 1);
v_isSharedCheck_757_ = !lean_is_exclusive(v_m_707_);
if (v_isSharedCheck_757_ == 0)
{
v___x_713_ = v_m_707_;
v_isShared_714_ = v_isSharedCheck_757_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_buckets_711_);
lean_inc(v_size_710_);
lean_dec(v_m_707_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_757_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v___x_715_; uint64_t v___y_717_; 
v___x_715_ = lean_array_get_size(v_buckets_711_);
if (lean_obj_tag(v_a_708_) == 0)
{
uint64_t v___x_755_; 
v___x_755_ = 1723ULL;
v___y_717_ = v___x_755_;
goto v___jp_716_;
}
else
{
uint64_t v_hash_756_; 
v_hash_756_ = lean_ctor_get_uint64(v_a_708_, sizeof(void*)*2);
v___y_717_ = v_hash_756_;
goto v___jp_716_;
}
v___jp_716_:
{
uint64_t v___x_718_; uint64_t v___x_719_; uint64_t v_fold_720_; uint64_t v___x_721_; uint64_t v___x_722_; uint64_t v___x_723_; size_t v___x_724_; size_t v___x_725_; size_t v___x_726_; size_t v___x_727_; size_t v___x_728_; lean_object* v_bkt_729_; uint8_t v___x_730_; 
v___x_718_ = 32ULL;
v___x_719_ = lean_uint64_shift_right(v___y_717_, v___x_718_);
v_fold_720_ = lean_uint64_xor(v___y_717_, v___x_719_);
v___x_721_ = 16ULL;
v___x_722_ = lean_uint64_shift_right(v_fold_720_, v___x_721_);
v___x_723_ = lean_uint64_xor(v_fold_720_, v___x_722_);
v___x_724_ = lean_uint64_to_usize(v___x_723_);
v___x_725_ = lean_usize_of_nat(v___x_715_);
v___x_726_ = ((size_t)1ULL);
v___x_727_ = lean_usize_sub(v___x_725_, v___x_726_);
v___x_728_ = lean_usize_land(v___x_724_, v___x_727_);
v_bkt_729_ = lean_array_uget_borrowed(v_buckets_711_, v___x_728_);
v___x_730_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(v_a_708_, v_bkt_729_);
if (v___x_730_ == 0)
{
lean_object* v___x_731_; lean_object* v_size_x27_732_; lean_object* v___x_733_; lean_object* v_buckets_x27_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; uint8_t v___x_740_; 
v___x_731_ = lean_unsigned_to_nat(1u);
v_size_x27_732_ = lean_nat_add(v_size_710_, v___x_731_);
lean_dec(v_size_710_);
lean_inc(v_bkt_729_);
v___x_733_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_733_, 0, v_a_708_);
lean_ctor_set(v___x_733_, 1, v_b_709_);
lean_ctor_set(v___x_733_, 2, v_bkt_729_);
v_buckets_x27_734_ = lean_array_uset(v_buckets_711_, v___x_728_, v___x_733_);
v___x_735_ = lean_unsigned_to_nat(4u);
v___x_736_ = lean_nat_mul(v_size_x27_732_, v___x_735_);
v___x_737_ = lean_unsigned_to_nat(3u);
v___x_738_ = lean_nat_div(v___x_736_, v___x_737_);
lean_dec(v___x_736_);
v___x_739_ = lean_array_get_size(v_buckets_x27_734_);
v___x_740_ = lean_nat_dec_le(v___x_738_, v___x_739_);
lean_dec(v___x_738_);
if (v___x_740_ == 0)
{
lean_object* v_val_741_; lean_object* v___x_743_; 
v_val_741_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9___redArg(v_buckets_x27_734_);
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 1, v_val_741_);
lean_ctor_set(v___x_713_, 0, v_size_x27_732_);
v___x_743_ = v___x_713_;
goto v_reusejp_742_;
}
else
{
lean_object* v_reuseFailAlloc_744_; 
v_reuseFailAlloc_744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_744_, 0, v_size_x27_732_);
lean_ctor_set(v_reuseFailAlloc_744_, 1, v_val_741_);
v___x_743_ = v_reuseFailAlloc_744_;
goto v_reusejp_742_;
}
v_reusejp_742_:
{
return v___x_743_;
}
}
else
{
lean_object* v___x_746_; 
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 1, v_buckets_x27_734_);
lean_ctor_set(v___x_713_, 0, v_size_x27_732_);
v___x_746_ = v___x_713_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v_size_x27_732_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v_buckets_x27_734_);
v___x_746_ = v_reuseFailAlloc_747_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
return v___x_746_;
}
}
}
else
{
lean_object* v___x_748_; lean_object* v_buckets_x27_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_753_; 
lean_inc(v_bkt_729_);
v___x_748_ = lean_box(0);
v_buckets_x27_749_ = lean_array_uset(v_buckets_711_, v___x_728_, v___x_748_);
v___x_750_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(v_a_708_, v_b_709_, v_bkt_729_);
v___x_751_ = lean_array_uset(v_buckets_x27_749_, v___x_728_, v___x_750_);
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 1, v___x_751_);
v___x_753_ = v___x_713_;
goto v_reusejp_752_;
}
else
{
lean_object* v_reuseFailAlloc_754_; 
v_reuseFailAlloc_754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_754_, 0, v_size_710_);
lean_ctor_set(v_reuseFailAlloc_754_, 1, v___x_751_);
v___x_753_ = v_reuseFailAlloc_754_;
goto v_reusejp_752_;
}
v_reusejp_752_:
{
return v___x_753_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10___redArg(lean_object* v_x_758_, lean_object* v_x_759_, lean_object* v_x_760_, lean_object* v_x_761_){
_start:
{
lean_object* v_ks_762_; lean_object* v_vs_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_787_; 
v_ks_762_ = lean_ctor_get(v_x_758_, 0);
v_vs_763_ = lean_ctor_get(v_x_758_, 1);
v_isSharedCheck_787_ = !lean_is_exclusive(v_x_758_);
if (v_isSharedCheck_787_ == 0)
{
v___x_765_ = v_x_758_;
v_isShared_766_ = v_isSharedCheck_787_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_vs_763_);
lean_inc(v_ks_762_);
lean_dec(v_x_758_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_787_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_767_; uint8_t v___x_768_; 
v___x_767_ = lean_array_get_size(v_ks_762_);
v___x_768_ = lean_nat_dec_lt(v_x_759_, v___x_767_);
if (v___x_768_ == 0)
{
lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_772_; 
lean_dec(v_x_759_);
v___x_769_ = lean_array_push(v_ks_762_, v_x_760_);
v___x_770_ = lean_array_push(v_vs_763_, v_x_761_);
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 1, v___x_770_);
lean_ctor_set(v___x_765_, 0, v___x_769_);
v___x_772_ = v___x_765_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v___x_769_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v___x_770_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
else
{
lean_object* v_k_x27_774_; uint8_t v___x_775_; 
v_k_x27_774_ = lean_array_fget_borrowed(v_ks_762_, v_x_759_);
v___x_775_ = lean_name_eq(v_x_760_, v_k_x27_774_);
if (v___x_775_ == 0)
{
lean_object* v___x_777_; 
if (v_isShared_766_ == 0)
{
v___x_777_ = v___x_765_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v_ks_762_);
lean_ctor_set(v_reuseFailAlloc_781_, 1, v_vs_763_);
v___x_777_ = v_reuseFailAlloc_781_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_778_ = lean_unsigned_to_nat(1u);
v___x_779_ = lean_nat_add(v_x_759_, v___x_778_);
lean_dec(v_x_759_);
v_x_758_ = v___x_777_;
v_x_759_ = v___x_779_;
goto _start;
}
}
else
{
lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_785_; 
v___x_782_ = lean_array_fset(v_ks_762_, v_x_759_, v_x_760_);
v___x_783_ = lean_array_fset(v_vs_763_, v_x_759_, v_x_761_);
lean_dec(v_x_759_);
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 1, v___x_783_);
lean_ctor_set(v___x_765_, 0, v___x_782_);
v___x_785_ = v___x_765_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_786_; 
v_reuseFailAlloc_786_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_786_, 0, v___x_782_);
lean_ctor_set(v_reuseFailAlloc_786_, 1, v___x_783_);
v___x_785_ = v_reuseFailAlloc_786_;
goto v_reusejp_784_;
}
v_reusejp_784_:
{
return v___x_785_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8___redArg(lean_object* v_n_788_, lean_object* v_k_789_, lean_object* v_v_790_){
_start:
{
lean_object* v___x_791_; lean_object* v___x_792_; 
v___x_791_ = lean_unsigned_to_nat(0u);
v___x_792_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10___redArg(v_n_788_, v___x_791_, v_k_789_, v_v_790_);
return v___x_792_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_793_; 
v___x_793_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_793_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(lean_object* v_x_794_, size_t v_x_795_, size_t v_x_796_, lean_object* v_x_797_, lean_object* v_x_798_){
_start:
{
if (lean_ptr_tag(v_x_794_) == 0)
{
lean_object* v_es_799_; size_t v___x_800_; size_t v___x_801_; lean_object* v_j_802_; lean_object* v___x_803_; uint8_t v___x_804_; 
v_es_799_ = lean_ctor_get(v_x_794_, 0);
v___x_800_ = ((size_t)31ULL);
v___x_801_ = lean_usize_land(v_x_795_, v___x_800_);
v_j_802_ = lean_usize_to_nat(v___x_801_);
v___x_803_ = lean_array_get_size(v_es_799_);
v___x_804_ = lean_nat_dec_lt(v_j_802_, v___x_803_);
if (v___x_804_ == 0)
{
lean_dec(v_j_802_);
lean_dec(v_x_798_);
lean_dec(v_x_797_);
return v_x_794_;
}
else
{
lean_object* v___x_806_; uint8_t v_isShared_807_; uint8_t v_isSharedCheck_844_; 
lean_inc_ref(v_es_799_);
v_isSharedCheck_844_ = !lean_is_exclusive(v_x_794_);
if (v_isSharedCheck_844_ == 0)
{
lean_object* v_unused_845_; 
v_unused_845_ = lean_ctor_get(v_x_794_, 0);
lean_dec(v_unused_845_);
v___x_806_ = v_x_794_;
v_isShared_807_ = v_isSharedCheck_844_;
goto v_resetjp_805_;
}
else
{
lean_dec(v_x_794_);
v___x_806_ = lean_box(0);
v_isShared_807_ = v_isSharedCheck_844_;
goto v_resetjp_805_;
}
v_resetjp_805_:
{
lean_object* v_xs_808_; lean_object* v_v_809_; lean_object* v___x_810_; lean_object* v_xs_x27_811_; lean_object* v___y_813_; 
v_xs_808_ = lean_ensure_exclusive_array(v_es_799_);
v_v_809_ = lean_array_fget_borrowed(v_xs_808_, v_j_802_);
v___x_810_ = lean_box(0);
v_xs_x27_811_ = lean_array_fset_exclusive_no_dec(v_xs_808_, v_j_802_, v___x_810_);
switch(lean_obj_tag(v_v_809_))
{
case 0:
{
lean_object* v_key_818_; lean_object* v_val_819_; lean_object* v___x_821_; uint8_t v_isShared_822_; uint8_t v_isSharedCheck_829_; 
v_key_818_ = lean_ctor_get(v_v_809_, 0);
v_val_819_ = lean_ctor_get(v_v_809_, 1);
v_isSharedCheck_829_ = !lean_is_exclusive(v_v_809_);
if (v_isSharedCheck_829_ == 0)
{
v___x_821_ = v_v_809_;
v_isShared_822_ = v_isSharedCheck_829_;
goto v_resetjp_820_;
}
else
{
lean_inc(v_val_819_);
lean_inc(v_key_818_);
lean_dec(v_v_809_);
v___x_821_ = lean_box(0);
v_isShared_822_ = v_isSharedCheck_829_;
goto v_resetjp_820_;
}
v_resetjp_820_:
{
uint8_t v___x_823_; 
v___x_823_ = lean_name_eq(v_x_797_, v_key_818_);
if (v___x_823_ == 0)
{
lean_object* v___x_824_; lean_object* v___x_825_; 
lean_del_object(v___x_821_);
v___x_824_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_818_, v_val_819_, v_x_797_, v_x_798_);
v___x_825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_825_, 0, v___x_824_);
v___y_813_ = v___x_825_;
goto v___jp_812_;
}
else
{
lean_object* v___x_827_; 
lean_dec(v_val_819_);
lean_dec(v_key_818_);
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 1, v_x_798_);
lean_ctor_set(v___x_821_, 0, v_x_797_);
v___x_827_ = v___x_821_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v_x_797_);
lean_ctor_set(v_reuseFailAlloc_828_, 1, v_x_798_);
v___x_827_ = v_reuseFailAlloc_828_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
v___y_813_ = v___x_827_;
goto v___jp_812_;
}
}
}
}
case 1:
{
lean_object* v_node_830_; lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_842_; 
v_node_830_ = lean_ctor_get(v_v_809_, 0);
v_isSharedCheck_842_ = !lean_is_exclusive(v_v_809_);
if (v_isSharedCheck_842_ == 0)
{
v___x_832_ = v_v_809_;
v_isShared_833_ = v_isSharedCheck_842_;
goto v_resetjp_831_;
}
else
{
lean_inc(v_node_830_);
lean_dec(v_v_809_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_842_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
size_t v___x_834_; size_t v___x_835_; size_t v___x_836_; size_t v___x_837_; lean_object* v___x_838_; lean_object* v___x_840_; 
v___x_834_ = ((size_t)5ULL);
v___x_835_ = lean_usize_shift_right(v_x_795_, v___x_834_);
v___x_836_ = ((size_t)1ULL);
v___x_837_ = lean_usize_add(v_x_796_, v___x_836_);
v___x_838_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_node_830_, v___x_835_, v___x_837_, v_x_797_, v_x_798_);
if (v_isShared_833_ == 0)
{
lean_ctor_set(v___x_832_, 0, v___x_838_);
v___x_840_ = v___x_832_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_841_; 
v_reuseFailAlloc_841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_841_, 0, v___x_838_);
v___x_840_ = v_reuseFailAlloc_841_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
v___y_813_ = v___x_840_;
goto v___jp_812_;
}
}
}
case 2:
{
lean_object* v___x_843_; 
v___x_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_843_, 0, v_x_797_);
lean_ctor_set(v___x_843_, 1, v_x_798_);
v___y_813_ = v___x_843_;
goto v___jp_812_;
}
default: LEAN_UNREACHABLE();
}
v___jp_812_:
{
lean_object* v___x_814_; lean_object* v___x_816_; 
v___x_814_ = lean_array_fset(v_xs_x27_811_, v_j_802_, v___y_813_);
lean_dec(v_j_802_);
if (v_isShared_807_ == 0)
{
lean_ctor_set(v___x_806_, 0, v___x_814_);
v___x_816_ = v___x_806_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v___x_814_);
v___x_816_ = v_reuseFailAlloc_817_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
return v___x_816_;
}
}
}
}
}
else
{
lean_object* v_ks_846_; lean_object* v_vs_847_; lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_865_; 
v_ks_846_ = lean_ctor_get(v_x_794_, 0);
v_vs_847_ = lean_ctor_get(v_x_794_, 1);
v_isSharedCheck_865_ = !lean_is_exclusive(v_x_794_);
if (v_isSharedCheck_865_ == 0)
{
v___x_849_ = v_x_794_;
v_isShared_850_ = v_isSharedCheck_865_;
goto v_resetjp_848_;
}
else
{
lean_inc(v_vs_847_);
lean_inc(v_ks_846_);
lean_dec(v_x_794_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_865_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v___x_852_; 
if (v_isShared_850_ == 0)
{
v___x_852_ = v___x_849_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v_ks_846_);
lean_ctor_set(v_reuseFailAlloc_864_, 1, v_vs_847_);
v___x_852_ = v_reuseFailAlloc_864_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
lean_object* v_newNode_853_; size_t v___x_854_; uint8_t v___x_855_; 
v_newNode_853_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8___redArg(v___x_852_, v_x_797_, v_x_798_);
v___x_854_ = ((size_t)7ULL);
v___x_855_ = lean_usize_dec_le(v___x_854_, v_x_796_);
if (v___x_855_ == 0)
{
lean_object* v___x_856_; lean_object* v___x_857_; uint8_t v___x_858_; 
v___x_856_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_853_);
v___x_857_ = lean_unsigned_to_nat(4u);
v___x_858_ = lean_nat_dec_lt(v___x_856_, v___x_857_);
lean_dec(v___x_856_);
if (v___x_858_ == 0)
{
lean_object* v_ks_859_; lean_object* v_vs_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; 
v_ks_859_ = lean_ctor_get(v_newNode_853_, 0);
lean_inc_ref(v_ks_859_);
v_vs_860_ = lean_ctor_get(v_newNode_853_, 1);
lean_inc_ref(v_vs_860_);
lean_dec_ref(v_newNode_853_);
v___x_861_ = lean_unsigned_to_nat(0u);
v___x_862_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0);
v___x_863_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(v_x_796_, v_ks_859_, v_vs_860_, v___x_861_, v___x_862_);
lean_dec_ref(v_vs_860_);
lean_dec_ref(v_ks_859_);
return v___x_863_;
}
else
{
return v_newNode_853_;
}
}
else
{
return v_newNode_853_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(size_t v_depth_866_, lean_object* v_keys_867_, lean_object* v_vals_868_, lean_object* v_i_869_, lean_object* v_entries_870_){
_start:
{
lean_object* v___x_871_; uint8_t v___x_872_; 
v___x_871_ = lean_array_get_size(v_keys_867_);
v___x_872_ = lean_nat_dec_lt(v_i_869_, v___x_871_);
if (v___x_872_ == 0)
{
lean_dec(v_i_869_);
return v_entries_870_;
}
else
{
lean_object* v_k_873_; lean_object* v_v_874_; uint64_t v___y_876_; 
v_k_873_ = lean_array_fget_borrowed(v_keys_867_, v_i_869_);
v_v_874_ = lean_array_fget_borrowed(v_vals_868_, v_i_869_);
if (lean_obj_tag(v_k_873_) == 0)
{
uint64_t v___x_887_; 
v___x_887_ = 1723ULL;
v___y_876_ = v___x_887_;
goto v___jp_875_;
}
else
{
uint64_t v_hash_888_; 
v_hash_888_ = lean_ctor_get_uint64(v_k_873_, sizeof(void*)*2);
v___y_876_ = v_hash_888_;
goto v___jp_875_;
}
v___jp_875_:
{
size_t v_h_877_; size_t v___x_878_; lean_object* v___x_879_; size_t v___x_880_; size_t v___x_881_; size_t v___x_882_; size_t v_h_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
v_h_877_ = lean_uint64_to_usize(v___y_876_);
v___x_878_ = ((size_t)5ULL);
v___x_879_ = lean_unsigned_to_nat(1u);
v___x_880_ = ((size_t)1ULL);
v___x_881_ = lean_usize_sub(v_depth_866_, v___x_880_);
v___x_882_ = lean_usize_mul(v___x_878_, v___x_881_);
v_h_883_ = lean_usize_shift_right(v_h_877_, v___x_882_);
v___x_884_ = lean_nat_add(v_i_869_, v___x_879_);
lean_dec(v_i_869_);
lean_inc(v_v_874_);
lean_inc(v_k_873_);
v___x_885_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_entries_870_, v_h_883_, v_depth_866_, v_k_873_, v_v_874_);
v_i_869_ = v___x_884_;
v_entries_870_ = v___x_885_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg___boxed(lean_object* v_depth_889_, lean_object* v_keys_890_, lean_object* v_vals_891_, lean_object* v_i_892_, lean_object* v_entries_893_){
_start:
{
size_t v_depth_boxed_894_; lean_object* v_res_895_; 
v_depth_boxed_894_ = lean_unbox_usize(v_depth_889_);
lean_dec(v_depth_889_);
v_res_895_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(v_depth_boxed_894_, v_keys_890_, v_vals_891_, v_i_892_, v_entries_893_);
lean_dec_ref(v_vals_891_);
lean_dec_ref(v_keys_890_);
return v_res_895_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_x_896_, lean_object* v_x_897_, lean_object* v_x_898_, lean_object* v_x_899_, lean_object* v_x_900_){
_start:
{
size_t v_x_1393__boxed_901_; size_t v_x_1394__boxed_902_; lean_object* v_res_903_; 
v_x_1393__boxed_901_ = lean_unbox_usize(v_x_897_);
lean_dec(v_x_897_);
v_x_1394__boxed_902_ = lean_unbox_usize(v_x_898_);
lean_dec(v_x_898_);
v_res_903_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_x_896_, v_x_1393__boxed_901_, v_x_1394__boxed_902_, v_x_899_, v_x_900_);
return v_res_903_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3___redArg(lean_object* v_x_904_, lean_object* v_x_905_, lean_object* v_x_906_){
_start:
{
uint64_t v___y_908_; 
if (lean_obj_tag(v_x_905_) == 0)
{
uint64_t v___x_912_; 
v___x_912_ = 1723ULL;
v___y_908_ = v___x_912_;
goto v___jp_907_;
}
else
{
uint64_t v_hash_913_; 
v_hash_913_ = lean_ctor_get_uint64(v_x_905_, sizeof(void*)*2);
v___y_908_ = v_hash_913_;
goto v___jp_907_;
}
v___jp_907_:
{
size_t v___x_909_; size_t v___x_910_; lean_object* v___x_911_; 
v___x_909_ = lean_uint64_to_usize(v___y_908_);
v___x_910_ = ((size_t)1ULL);
v___x_911_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_x_904_, v___x_909_, v___x_910_, v_x_905_, v_x_906_);
return v___x_911_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(lean_object* v_x_914_, lean_object* v_x_915_, lean_object* v_x_916_){
_start:
{
uint8_t v_stage_u2081_917_; 
v_stage_u2081_917_ = lean_ctor_get_uint8(v_x_914_, sizeof(void*)*2);
if (v_stage_u2081_917_ == 0)
{
lean_object* v_map_u2081_918_; lean_object* v_map_u2082_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_927_; 
v_map_u2081_918_ = lean_ctor_get(v_x_914_, 0);
v_map_u2082_919_ = lean_ctor_get(v_x_914_, 1);
v_isSharedCheck_927_ = !lean_is_exclusive(v_x_914_);
if (v_isSharedCheck_927_ == 0)
{
v___x_921_ = v_x_914_;
v_isShared_922_ = v_isSharedCheck_927_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_map_u2082_919_);
lean_inc(v_map_u2081_918_);
lean_dec(v_x_914_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_927_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
lean_object* v___x_923_; lean_object* v___x_925_; 
v___x_923_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3___redArg(v_map_u2082_919_, v_x_915_, v_x_916_);
if (v_isShared_922_ == 0)
{
lean_ctor_set(v___x_921_, 1, v___x_923_);
v___x_925_ = v___x_921_;
goto v_reusejp_924_;
}
else
{
lean_object* v_reuseFailAlloc_926_; 
v_reuseFailAlloc_926_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_926_, 0, v_map_u2081_918_);
lean_ctor_set(v_reuseFailAlloc_926_, 1, v___x_923_);
lean_ctor_set_uint8(v_reuseFailAlloc_926_, sizeof(void*)*2, v_stage_u2081_917_);
v___x_925_ = v_reuseFailAlloc_926_;
goto v_reusejp_924_;
}
v_reusejp_924_:
{
return v___x_925_;
}
}
}
else
{
lean_object* v_map_u2081_928_; lean_object* v_map_u2082_929_; lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_937_; 
v_map_u2081_928_ = lean_ctor_get(v_x_914_, 0);
v_map_u2082_929_ = lean_ctor_get(v_x_914_, 1);
v_isSharedCheck_937_ = !lean_is_exclusive(v_x_914_);
if (v_isSharedCheck_937_ == 0)
{
v___x_931_ = v_x_914_;
v_isShared_932_ = v_isSharedCheck_937_;
goto v_resetjp_930_;
}
else
{
lean_inc(v_map_u2082_929_);
lean_inc(v_map_u2081_928_);
lean_dec(v_x_914_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_937_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
lean_object* v___x_933_; lean_object* v___x_935_; 
v___x_933_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4___redArg(v_map_u2081_928_, v_x_915_, v_x_916_);
if (v_isShared_932_ == 0)
{
lean_ctor_set(v___x_931_, 0, v___x_933_);
v___x_935_ = v___x_931_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_936_; 
v_reuseFailAlloc_936_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_936_, 0, v___x_933_);
lean_ctor_set(v_reuseFailAlloc_936_, 1, v_map_u2082_929_);
lean_ctor_set_uint8(v_reuseFailAlloc_936_, sizeof(void*)*2, v_stage_u2081_917_);
v___x_935_ = v_reuseFailAlloc_936_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
return v___x_935_;
}
}
}
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0(void){
_start:
{
lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_938_ = lean_unsigned_to_nat(32u);
v___x_939_ = lean_mk_empty_array_with_capacity(v___x_938_);
v___x_940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_940_, 0, v___x_939_);
return v___x_940_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1(void){
_start:
{
size_t v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_941_ = ((size_t)5ULL);
v___x_942_ = lean_unsigned_to_nat(0u);
v___x_943_ = lean_unsigned_to_nat(32u);
v___x_944_ = lean_mk_empty_array_with_capacity(v___x_943_);
v___x_945_ = lean_obj_once(&l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0, &l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0);
v___x_946_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_946_, 0, v___x_945_);
lean_ctor_set(v___x_946_, 1, v___x_944_);
lean_ctor_set(v___x_946_, 2, v___x_942_);
lean_ctor_set(v___x_946_, 3, v___x_942_);
lean_ctor_set_usize(v___x_946_, 4, v___x_941_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(lean_object* v_scopedEntries_947_, lean_object* v_ns_948_, lean_object* v_b_949_){
_start:
{
lean_object* v___x_950_; 
v___x_950_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_scopedEntries_947_, v_ns_948_);
if (!lean_is_scalar(v___x_950_))
{
lean_object* v_val_954_; lean_object* v___x_955_; lean_object* v___x_956_; 
v_val_954_ = lean_ctor_get(v___x_950_, 0);
lean_inc(v_val_954_);
lean_dec_ref_known(v___x_950_, 1);
v___x_955_ = l_Lean_PersistentArray_push___redArg(v_val_954_, v_b_949_);
v___x_956_ = l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(v_scopedEntries_947_, v_ns_948_, v___x_955_);
return v___x_956_;
}
else
{
lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; 
v___x_951_ = lean_obj_once(&l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1, &l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1);
v___x_952_ = l_Lean_PersistentArray_push___redArg(v___x_951_, v_b_949_);
v___x_953_ = l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(v_scopedEntries_947_, v_ns_948_, v___x_952_);
return v___x_953_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_ScopedEntries_insert(lean_object* v_00_u03b2_957_, lean_object* v_scopedEntries_958_, lean_object* v_ns_959_, lean_object* v_b_960_){
_start:
{
lean_object* v___x_961_; 
v___x_961_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_scopedEntries_958_, v_ns_959_, v_b_960_);
return v___x_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0(lean_object* v_00_u03b2_962_, lean_object* v_x_963_, lean_object* v_x_964_){
_start:
{
lean_object* v___x_965_; 
v___x_965_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_x_963_, v_x_964_);
return v___x_965_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___boxed(lean_object* v_00_u03b2_966_, lean_object* v_x_967_, lean_object* v_x_968_){
_start:
{
lean_object* v_res_969_; 
v_res_969_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0(v_00_u03b2_966_, v_x_967_, v_x_968_);
lean_dec(v_x_968_);
lean_dec_ref(v_x_967_);
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1(lean_object* v_00_u03b2_970_, lean_object* v_x_971_, lean_object* v_x_972_, lean_object* v_x_973_){
_start:
{
lean_object* v___x_974_; 
v___x_974_ = l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(v_x_971_, v_x_972_, v_x_973_);
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0(lean_object* v_00_u03b2_975_, lean_object* v_x_976_, lean_object* v_x_977_){
_start:
{
lean_object* v___x_978_; 
v___x_978_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(v_x_976_, v_x_977_);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_979_, lean_object* v_x_980_, lean_object* v_x_981_){
_start:
{
lean_object* v_res_982_; 
v_res_982_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0(v_00_u03b2_979_, v_x_980_, v_x_981_);
lean_dec(v_x_981_);
lean_dec_ref(v_x_980_);
return v_res_982_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1(lean_object* v_00_u03b2_983_, lean_object* v_m_984_, lean_object* v_a_985_){
_start:
{
lean_object* v___x_986_; 
v___x_986_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_m_984_, v_a_985_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___boxed(lean_object* v_00_u03b2_987_, lean_object* v_m_988_, lean_object* v_a_989_){
_start:
{
lean_object* v_res_990_; 
v_res_990_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1(v_00_u03b2_987_, v_m_988_, v_a_989_);
lean_dec(v_a_989_);
lean_dec_ref(v_m_988_);
return v_res_990_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3(lean_object* v_00_u03b2_991_, lean_object* v_x_992_, lean_object* v_x_993_, lean_object* v_x_994_){
_start:
{
lean_object* v___x_995_; 
v___x_995_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3___redArg(v_x_992_, v_x_993_, v_x_994_);
return v___x_995_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4(lean_object* v_00_u03b2_996_, lean_object* v_m_997_, lean_object* v_a_998_, lean_object* v_b_999_){
_start:
{
lean_object* v___x_1000_; 
v___x_1000_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4___redArg(v_m_997_, v_a_998_, v_b_999_);
return v___x_1000_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1001_, lean_object* v_x_1002_, size_t v_x_1003_, lean_object* v_x_1004_){
_start:
{
lean_object* v___x_1005_; 
v___x_1005_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(v_x_1002_, v_x_1003_, v_x_1004_);
return v___x_1005_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1006_, lean_object* v_x_1007_, lean_object* v_x_1008_, lean_object* v_x_1009_){
_start:
{
size_t v_x_1696__boxed_1010_; lean_object* v_res_1011_; 
v_x_1696__boxed_1010_ = lean_unbox_usize(v_x_1008_);
lean_dec(v_x_1008_);
v_res_1011_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1(v_00_u03b2_1006_, v_x_1007_, v_x_1696__boxed_1010_, v_x_1009_);
lean_dec(v_x_1009_);
lean_dec_ref(v_x_1007_);
return v_res_1011_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1012_, lean_object* v_a_1013_, lean_object* v_x_1014_){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(v_a_1013_, v_x_1014_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1016_, lean_object* v_a_1017_, lean_object* v_x_1018_){
_start:
{
lean_object* v_res_1019_; 
v_res_1019_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3(v_00_u03b2_1016_, v_a_1017_, v_x_1018_);
lean_dec(v_x_1018_);
lean_dec(v_a_1017_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_1020_, lean_object* v_x_1021_, size_t v_x_1022_, size_t v_x_1023_, lean_object* v_x_1024_, lean_object* v_x_1025_){
_start:
{
lean_object* v___x_1026_; 
v___x_1026_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_x_1021_, v_x_1022_, v_x_1023_, v_x_1024_, v_x_1025_);
return v___x_1026_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b2_1027_, lean_object* v_x_1028_, lean_object* v_x_1029_, lean_object* v_x_1030_, lean_object* v_x_1031_, lean_object* v_x_1032_){
_start:
{
size_t v_x_1712__boxed_1033_; size_t v_x_1713__boxed_1034_; lean_object* v_res_1035_; 
v_x_1712__boxed_1033_ = lean_unbox_usize(v_x_1029_);
lean_dec(v_x_1029_);
v_x_1713__boxed_1034_ = lean_unbox_usize(v_x_1030_);
lean_dec(v_x_1030_);
v_res_1035_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6(v_00_u03b2_1027_, v_x_1028_, v_x_1712__boxed_1033_, v_x_1713__boxed_1034_, v_x_1031_, v_x_1032_);
return v_res_1035_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8(lean_object* v_00_u03b2_1036_, lean_object* v_a_1037_, lean_object* v_x_1038_){
_start:
{
uint8_t v___x_1039_; 
v___x_1039_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(v_a_1037_, v_x_1038_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___boxed(lean_object* v_00_u03b2_1040_, lean_object* v_a_1041_, lean_object* v_x_1042_){
_start:
{
uint8_t v_res_1043_; lean_object* v_r_1044_; 
v_res_1043_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8(v_00_u03b2_1040_, v_a_1041_, v_x_1042_);
lean_dec(v_x_1042_);
lean_dec(v_a_1041_);
v_r_1044_ = lean_box(v_res_1043_);
return v_r_1044_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9(lean_object* v_00_u03b2_1045_, lean_object* v_data_1046_){
_start:
{
lean_object* v___x_1047_; 
v___x_1047_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9___redArg(v_data_1046_);
return v___x_1047_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10(lean_object* v_00_u03b2_1048_, lean_object* v_a_1049_, lean_object* v_b_1050_, lean_object* v_x_1051_){
_start:
{
lean_object* v___x_1052_; 
v___x_1052_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(v_a_1049_, v_b_1050_, v_x_1051_);
return v___x_1052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1053_, lean_object* v_keys_1054_, lean_object* v_vals_1055_, lean_object* v_heq_1056_, lean_object* v_k_1057_, lean_object* v_miss_1058_, size_t v_i_1059_){
_start:
{
lean_object* v___x_1060_; 
v___x_1060_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(v_keys_1054_, v_vals_1055_, v_k_1057_, v_miss_1058_, v_i_1059_);
return v___x_1060_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1061_, lean_object* v_keys_1062_, lean_object* v_vals_1063_, lean_object* v_heq_1064_, lean_object* v_k_1065_, lean_object* v_miss_1066_, lean_object* v_i_1067_){
_start:
{
size_t v_i_boxed_1068_; lean_object* v_res_1069_; 
v_i_boxed_1068_ = lean_unbox_usize(v_i_1067_);
lean_dec(v_i_1067_);
v_res_1069_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_1061_, v_keys_1062_, v_vals_1063_, v_heq_1064_, v_k_1065_, v_miss_1066_, v_i_boxed_1068_);
lean_dec(v_miss_1066_);
lean_dec(v_k_1065_);
lean_dec_ref(v_vals_1063_);
lean_dec_ref(v_keys_1062_);
return v_res_1069_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8(lean_object* v_00_u03b2_1070_, lean_object* v_n_1071_, lean_object* v_k_1072_, lean_object* v_v_1073_){
_start:
{
lean_object* v___x_1074_; 
v___x_1074_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8___redArg(v_n_1071_, v_k_1072_, v_v_1073_);
return v___x_1074_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9(lean_object* v_00_u03b2_1075_, size_t v_depth_1076_, lean_object* v_keys_1077_, lean_object* v_vals_1078_, lean_object* v_heq_1079_, lean_object* v_i_1080_, lean_object* v_entries_1081_){
_start:
{
lean_object* v___x_1082_; 
v___x_1082_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(v_depth_1076_, v_keys_1077_, v_vals_1078_, v_i_1080_, v_entries_1081_);
return v___x_1082_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___boxed(lean_object* v_00_u03b2_1083_, lean_object* v_depth_1084_, lean_object* v_keys_1085_, lean_object* v_vals_1086_, lean_object* v_heq_1087_, lean_object* v_i_1088_, lean_object* v_entries_1089_){
_start:
{
size_t v_depth_boxed_1090_; lean_object* v_res_1091_; 
v_depth_boxed_1090_ = lean_unbox_usize(v_depth_1084_);
lean_dec(v_depth_1084_);
v_res_1091_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9(v_00_u03b2_1083_, v_depth_boxed_1090_, v_keys_1085_, v_vals_1086_, v_heq_1087_, v_i_1088_, v_entries_1089_);
lean_dec_ref(v_vals_1086_);
lean_dec_ref(v_keys_1085_);
return v_res_1091_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13(lean_object* v_00_u03b2_1092_, lean_object* v_i_1093_, lean_object* v_source_1094_, lean_object* v_target_1095_){
_start:
{
lean_object* v___x_1096_; 
v___x_1096_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13___redArg(v_i_1093_, v_source_1094_, v_target_1095_);
return v___x_1096_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10(lean_object* v_00_u03b2_1097_, lean_object* v_x_1098_, lean_object* v_x_1099_, lean_object* v_x_1100_, lean_object* v_x_1101_){
_start:
{
lean_object* v___x_1102_; 
v___x_1102_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10___redArg(v_x_1098_, v_x_1099_, v_x_1100_, v_x_1101_);
return v___x_1102_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15(lean_object* v_00_u03b2_1103_, lean_object* v_x_1104_, lean_object* v_x_1105_){
_start:
{
lean_object* v___x_1106_; 
v___x_1106_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15___redArg(v_x_1104_, v_x_1105_);
return v___x_1106_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(lean_object* v_descr_1107_, lean_object* v_a_1108_, lean_object* v_as_1109_, size_t v_sz_1110_, size_t v_i_1111_, lean_object* v_b_1112_, lean_object* v___y_1113_){
_start:
{
lean_object* v_a_1116_; uint8_t v___x_1120_; 
v___x_1120_ = lean_usize_dec_lt(v_i_1111_, v_sz_1110_);
if (v___x_1120_ == 0)
{
lean_object* v___x_1121_; 
lean_dec(v_a_1108_);
lean_dec_ref(v_descr_1107_);
v___x_1121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1121_, 0, v_b_1112_);
return v___x_1121_;
}
else
{
lean_object* v_a_1122_; 
v_a_1122_ = lean_array_uget_borrowed(v_as_1109_, v_i_1111_);
if (lean_obj_tag(v_a_1122_) == 1)
{
lean_object* v_a_1123_; lean_object* v_a_1124_; lean_object* v_ofOLeanEntry_1125_; lean_object* v___x_1126_; 
v_a_1123_ = lean_ctor_get(v_a_1122_, 0);
v_a_1124_ = lean_ctor_get(v_a_1122_, 1);
v_ofOLeanEntry_1125_ = lean_ctor_get(v_descr_1107_, 2);
lean_inc_ref(v_ofOLeanEntry_1125_);
lean_inc_ref(v___y_1113_);
lean_inc(v_a_1124_);
lean_inc(v_a_1108_);
v___x_1126_ = lean_apply_4(v_ofOLeanEntry_1125_, v_a_1108_, v_a_1124_, v___y_1113_, lean_box(0));
if (lean_ptr_tag(v___x_1126_) == 0)
{
lean_object* v_a_1127_; lean_object* v___x_1128_; 
v_a_1127_ = lean_ctor_get(v___x_1126_, 0);
lean_inc(v_a_1127_);
lean_dec_ref_known(v___x_1126_, 1);
lean_inc(v_a_1123_);
v___x_1128_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_b_1112_, v_a_1123_, v_a_1127_);
v_a_1116_ = v___x_1128_;
goto v___jp_1115_;
}
else
{
lean_object* v_a_1129_; lean_object* v___x_1131_; uint8_t v_isShared_1132_; uint8_t v_isSharedCheck_1136_; 
lean_dec_ref(v_b_1112_);
lean_dec(v_a_1108_);
lean_dec_ref(v_descr_1107_);
v_a_1129_ = lean_ctor_get(v___x_1126_, 0);
v_isSharedCheck_1136_ = !lean_is_exclusive(v___x_1126_);
if (v_isSharedCheck_1136_ == 0)
{
v___x_1131_ = v___x_1126_;
v_isShared_1132_ = v_isSharedCheck_1136_;
goto v_resetjp_1130_;
}
else
{
lean_inc(v_a_1129_);
lean_dec(v___x_1126_);
v___x_1131_ = lean_box(0);
v_isShared_1132_ = v_isSharedCheck_1136_;
goto v_resetjp_1130_;
}
v_resetjp_1130_:
{
lean_object* v___x_1134_; 
if (v_isShared_1132_ == 0)
{
v___x_1134_ = v___x_1131_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v_a_1129_);
v___x_1134_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
return v___x_1134_;
}
}
}
}
else
{
v_a_1116_ = v_b_1112_;
goto v___jp_1115_;
}
}
v___jp_1115_:
{
size_t v___x_1117_; size_t v___x_1118_; 
v___x_1117_ = ((size_t)1ULL);
v___x_1118_ = lean_usize_add(v_i_1111_, v___x_1117_);
v_i_1111_ = v___x_1118_;
v_b_1112_ = v_a_1116_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg___boxed(lean_object* v_descr_1137_, lean_object* v_a_1138_, lean_object* v_as_1139_, lean_object* v_sz_1140_, lean_object* v_i_1141_, lean_object* v_b_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_){
_start:
{
size_t v_sz_boxed_1145_; size_t v_i_boxed_1146_; lean_object* v_res_1147_; 
v_sz_boxed_1145_ = lean_unbox_usize(v_sz_1140_);
lean_dec(v_sz_1140_);
v_i_boxed_1146_ = lean_unbox_usize(v_i_1141_);
lean_dec(v_i_1141_);
v_res_1147_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(v_descr_1137_, v_a_1138_, v_as_1139_, v_sz_boxed_1145_, v_i_boxed_1146_, v_b_1142_, v___y_1143_);
lean_dec_ref(v___y_1143_);
lean_dec_ref(v_as_1139_);
return v_res_1147_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(lean_object* v_descr_1148_, lean_object* v_a_1149_, lean_object* v_as_1150_, size_t v_sz_1151_, size_t v_i_1152_, lean_object* v_b_1153_, lean_object* v___y_1154_){
_start:
{
lean_object* v_a_1157_; uint8_t v___x_1161_; 
v___x_1161_ = lean_usize_dec_lt(v_i_1152_, v_sz_1151_);
if (v___x_1161_ == 0)
{
lean_object* v___x_1162_; 
lean_dec(v_a_1149_);
lean_dec_ref(v_descr_1148_);
v___x_1162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1162_, 0, v_b_1153_);
return v___x_1162_;
}
else
{
lean_object* v_a_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; uint8_t v___x_1166_; 
v_a_1163_ = lean_array_uget_borrowed(v_as_1150_, v_i_1152_);
v___x_1164_ = lean_array_get_size(v_a_1163_);
v___x_1165_ = lean_unsigned_to_nat(0u);
v___x_1166_ = lean_nat_dec_eq(v___x_1164_, v___x_1165_);
if (v___x_1166_ == 0)
{
size_t v_sz_1167_; size_t v___x_1168_; lean_object* v___x_1169_; 
v_sz_1167_ = lean_array_size(v_a_1163_);
v___x_1168_ = ((size_t)0ULL);
lean_inc(v_a_1149_);
lean_inc_ref(v_descr_1148_);
v___x_1169_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(v_descr_1148_, v_a_1149_, v_a_1163_, v_sz_1167_, v___x_1168_, v_b_1153_, v___y_1154_);
if (lean_ptr_tag(v___x_1169_) == 0)
{
lean_object* v_a_1170_; 
v_a_1170_ = lean_ctor_get(v___x_1169_, 0);
lean_inc(v_a_1170_);
lean_dec_ref_known(v___x_1169_, 1);
v_a_1157_ = v_a_1170_;
goto v___jp_1156_;
}
else
{
lean_dec(v_a_1149_);
lean_dec_ref(v_descr_1148_);
return v___x_1169_;
}
}
else
{
v_a_1157_ = v_b_1153_;
goto v___jp_1156_;
}
}
v___jp_1156_:
{
size_t v___x_1158_; size_t v___x_1159_; 
v___x_1158_ = ((size_t)1ULL);
v___x_1159_ = lean_usize_add(v_i_1152_, v___x_1158_);
v_i_1152_ = v___x_1159_;
v_b_1153_ = v_a_1157_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg___boxed(lean_object* v_descr_1171_, lean_object* v_a_1172_, lean_object* v_as_1173_, lean_object* v_sz_1174_, lean_object* v_i_1175_, lean_object* v_b_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_){
_start:
{
size_t v_sz_boxed_1179_; size_t v_i_boxed_1180_; lean_object* v_res_1181_; 
v_sz_boxed_1179_ = lean_unbox_usize(v_sz_1174_);
lean_dec(v_sz_1174_);
v_i_boxed_1180_ = lean_unbox_usize(v_i_1175_);
lean_dec(v_i_1175_);
v_res_1181_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(v_descr_1171_, v_a_1172_, v_as_1173_, v_sz_boxed_1179_, v_i_boxed_1180_, v_b_1176_, v___y_1177_);
lean_dec_ref(v___y_1177_);
lean_dec_ref(v_as_1173_);
return v_res_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___redArg(lean_object* v_descr_1182_, lean_object* v_as_1183_, lean_object* v_a_1184_){
_start:
{
lean_object* v_finalizeImport_1186_; lean_object* v_importGlobals_1187_; lean_object* v___x_1188_; 
v_finalizeImport_1186_ = lean_ctor_get(v_descr_1182_, 6);
lean_inc(v_finalizeImport_1186_);
v_importGlobals_1187_ = lean_ctor_get(v_descr_1182_, 9);
lean_inc_ref(v_importGlobals_1187_);
lean_inc_ref(v_a_1184_);
lean_inc_ref(v_as_1183_);
v___x_1188_ = lean_apply_3(v_importGlobals_1187_, v_as_1183_, v_a_1184_, lean_box(0));
if (lean_ptr_tag(v___x_1188_) == 0)
{
lean_object* v_a_1189_; uint8_t v___x_1190_; lean_object* v___x_1191_; size_t v_sz_1192_; size_t v___x_1193_; lean_object* v___x_1194_; 
v_a_1189_ = lean_ctor_get(v___x_1188_, 0);
lean_inc_n(v_a_1189_, 2);
lean_dec_ref_known(v___x_1188_, 1);
v___x_1190_ = 1;
v___x_1191_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4);
v_sz_1192_ = lean_array_size(v_as_1183_);
v___x_1193_ = ((size_t)0ULL);
v___x_1194_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(v_descr_1182_, v_a_1189_, v_as_1183_, v_sz_1192_, v___x_1193_, v___x_1191_, v_a_1184_);
lean_dec_ref(v_as_1183_);
if (lean_ptr_tag(v___x_1194_) == 0)
{
lean_object* v_a_1195_; lean_object* v___x_1197_; uint8_t v_isShared_1198_; uint8_t v_isSharedCheck_1211_; 
v_a_1195_ = lean_ctor_get(v___x_1194_, 0);
v_isSharedCheck_1211_ = !lean_is_exclusive(v___x_1194_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1197_ = v___x_1194_;
v_isShared_1198_ = v_isSharedCheck_1211_;
goto v_resetjp_1196_;
}
else
{
lean_inc(v_a_1195_);
lean_dec(v___x_1194_);
v___x_1197_ = lean_box(0);
v_isShared_1198_ = v_isSharedCheck_1211_;
goto v_resetjp_1196_;
}
v_resetjp_1196_:
{
lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; uint8_t v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1209_; 
v___x_1199_ = lean_apply_1(v_finalizeImport_1186_, v_a_1189_);
v___x_1200_ = lean_thunk_pure(v___x_1199_);
v___x_1201_ = l_Lean_NameSet_empty;
v___x_1202_ = 0;
v___x_1203_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_1204_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_1204_, 0, v___x_1200_);
lean_ctor_set(v___x_1204_, 1, v___x_1201_);
lean_ctor_set(v___x_1204_, 2, v___x_1203_);
lean_ctor_set_uint8(v___x_1204_, sizeof(void*)*3, v___x_1190_);
lean_ctor_set_uint8(v___x_1204_, sizeof(void*)*3 + 1, v___x_1202_);
v___x_1205_ = lean_box(0);
v___x_1206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1206_, 0, v___x_1204_);
lean_ctor_set(v___x_1206_, 1, v___x_1205_);
v___x_1207_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1206_);
lean_ctor_set(v___x_1207_, 1, v_a_1195_);
lean_ctor_set(v___x_1207_, 2, v___x_1205_);
if (v_isShared_1198_ == 0)
{
lean_ctor_set(v___x_1197_, 0, v___x_1207_);
v___x_1209_ = v___x_1197_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v___x_1207_);
v___x_1209_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
return v___x_1209_;
}
}
}
else
{
lean_object* v_a_1212_; lean_object* v___x_1214_; uint8_t v_isShared_1215_; uint8_t v_isSharedCheck_1219_; 
lean_dec(v_a_1189_);
lean_dec(v_finalizeImport_1186_);
v_a_1212_ = lean_ctor_get(v___x_1194_, 0);
v_isSharedCheck_1219_ = !lean_is_exclusive(v___x_1194_);
if (v_isSharedCheck_1219_ == 0)
{
v___x_1214_ = v___x_1194_;
v_isShared_1215_ = v_isSharedCheck_1219_;
goto v_resetjp_1213_;
}
else
{
lean_inc(v_a_1212_);
lean_dec(v___x_1194_);
v___x_1214_ = lean_box(0);
v_isShared_1215_ = v_isSharedCheck_1219_;
goto v_resetjp_1213_;
}
v_resetjp_1213_:
{
lean_object* v___x_1217_; 
if (v_isShared_1215_ == 0)
{
v___x_1217_ = v___x_1214_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v_a_1212_);
v___x_1217_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
return v___x_1217_;
}
}
}
}
else
{
lean_object* v_a_1220_; lean_object* v___x_1222_; uint8_t v_isShared_1223_; uint8_t v_isSharedCheck_1227_; 
lean_dec(v_finalizeImport_1186_);
lean_dec_ref(v_as_1183_);
lean_dec_ref(v_descr_1182_);
v_a_1220_ = lean_ctor_get(v___x_1188_, 0);
v_isSharedCheck_1227_ = !lean_is_exclusive(v___x_1188_);
if (v_isSharedCheck_1227_ == 0)
{
v___x_1222_ = v___x_1188_;
v_isShared_1223_ = v_isSharedCheck_1227_;
goto v_resetjp_1221_;
}
else
{
lean_inc(v_a_1220_);
lean_dec(v___x_1188_);
v___x_1222_ = lean_box(0);
v_isShared_1223_ = v_isSharedCheck_1227_;
goto v_resetjp_1221_;
}
v_resetjp_1221_:
{
lean_object* v___x_1225_; 
if (v_isShared_1223_ == 0)
{
v___x_1225_ = v___x_1222_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1226_; 
v_reuseFailAlloc_1226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1226_, 0, v_a_1220_);
v___x_1225_ = v_reuseFailAlloc_1226_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
return v___x_1225_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___redArg___boxed(lean_object* v_descr_1228_, lean_object* v_as_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_){
_start:
{
lean_object* v_res_1232_; 
v_res_1232_ = l_Lean_ScopedEnvExtension_addImportedFn___redArg(v_descr_1228_, v_as_1229_, v_a_1230_);
lean_dec_ref(v_a_1230_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn(lean_object* v_00_u03b1_1233_, lean_object* v_00_u03b2_1234_, lean_object* v_00_u03c3_1235_, lean_object* v_descr_1236_, lean_object* v_as_1237_, lean_object* v_a_1238_){
_start:
{
lean_object* v___x_1240_; 
v___x_1240_ = l_Lean_ScopedEnvExtension_addImportedFn___redArg(v_descr_1236_, v_as_1237_, v_a_1238_);
return v___x_1240_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___boxed(lean_object* v_00_u03b1_1241_, lean_object* v_00_u03b2_1242_, lean_object* v_00_u03c3_1243_, lean_object* v_descr_1244_, lean_object* v_as_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_){
_start:
{
lean_object* v_res_1248_; 
v_res_1248_ = l_Lean_ScopedEnvExtension_addImportedFn(v_00_u03b1_1241_, v_00_u03b2_1242_, v_00_u03c3_1243_, v_descr_1244_, v_as_1245_, v_a_1246_);
lean_dec_ref(v_a_1246_);
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0(lean_object* v_00_u03b1_1249_, lean_object* v_00_u03b2_1250_, lean_object* v_00_u03c3_1251_, lean_object* v_descr_1252_, lean_object* v_a_1253_, lean_object* v_as_1254_, size_t v_sz_1255_, size_t v_i_1256_, lean_object* v_b_1257_, lean_object* v___y_1258_){
_start:
{
lean_object* v___x_1260_; 
v___x_1260_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(v_descr_1252_, v_a_1253_, v_as_1254_, v_sz_1255_, v_i_1256_, v_b_1257_, v___y_1258_);
return v___x_1260_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___boxed(lean_object* v_00_u03b1_1261_, lean_object* v_00_u03b2_1262_, lean_object* v_00_u03c3_1263_, lean_object* v_descr_1264_, lean_object* v_a_1265_, lean_object* v_as_1266_, lean_object* v_sz_1267_, lean_object* v_i_1268_, lean_object* v_b_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_){
_start:
{
size_t v_sz_boxed_1272_; size_t v_i_boxed_1273_; lean_object* v_res_1274_; 
v_sz_boxed_1272_ = lean_unbox_usize(v_sz_1267_);
lean_dec(v_sz_1267_);
v_i_boxed_1273_ = lean_unbox_usize(v_i_1268_);
lean_dec(v_i_1268_);
v_res_1274_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0(v_00_u03b1_1261_, v_00_u03b2_1262_, v_00_u03c3_1263_, v_descr_1264_, v_a_1265_, v_as_1266_, v_sz_boxed_1272_, v_i_boxed_1273_, v_b_1269_, v___y_1270_);
lean_dec_ref(v___y_1270_);
lean_dec_ref(v_as_1266_);
return v_res_1274_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1(lean_object* v_00_u03b1_1275_, lean_object* v_00_u03b2_1276_, lean_object* v_00_u03c3_1277_, lean_object* v_descr_1278_, lean_object* v_a_1279_, lean_object* v_as_1280_, size_t v_sz_1281_, size_t v_i_1282_, lean_object* v_b_1283_, lean_object* v___y_1284_){
_start:
{
lean_object* v___x_1286_; 
v___x_1286_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(v_descr_1278_, v_a_1279_, v_as_1280_, v_sz_1281_, v_i_1282_, v_b_1283_, v___y_1284_);
return v___x_1286_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___boxed(lean_object* v_00_u03b1_1287_, lean_object* v_00_u03b2_1288_, lean_object* v_00_u03c3_1289_, lean_object* v_descr_1290_, lean_object* v_a_1291_, lean_object* v_as_1292_, lean_object* v_sz_1293_, lean_object* v_i_1294_, lean_object* v_b_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_){
_start:
{
size_t v_sz_boxed_1298_; size_t v_i_boxed_1299_; lean_object* v_res_1300_; 
v_sz_boxed_1298_ = lean_unbox_usize(v_sz_1293_);
lean_dec(v_sz_1293_);
v_i_boxed_1299_ = lean_unbox_usize(v_i_1294_);
lean_dec(v_i_1294_);
v_res_1300_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1(v_00_u03b1_1287_, v_00_u03b2_1288_, v_00_u03c3_1289_, v_descr_1290_, v_a_1291_, v_as_1292_, v_sz_boxed_1298_, v_i_boxed_1299_, v_b_1295_, v___y_1296_);
lean_dec_ref(v___y_1296_);
lean_dec_ref(v_as_1292_);
return v_res_1300_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(lean_object* v_addImportedEntry_1301_, lean_object* v_as_1302_, size_t v_i_1303_, size_t v_stop_1304_, lean_object* v_b_1305_){
_start:
{
lean_object* v___y_1307_; uint8_t v___x_1311_; 
v___x_1311_ = lean_usize_dec_eq(v_i_1303_, v_stop_1304_);
if (v___x_1311_ == 0)
{
lean_object* v___x_1312_; 
v___x_1312_ = lean_array_uget_borrowed(v_as_1302_, v_i_1303_);
if (lean_obj_tag(v___x_1312_) == 0)
{
lean_object* v_a_1313_; lean_object* v___x_1314_; 
v_a_1313_ = lean_ctor_get(v___x_1312_, 0);
lean_inc(v_addImportedEntry_1301_);
lean_inc(v_a_1313_);
v___x_1314_ = lean_apply_2(v_addImportedEntry_1301_, v_b_1305_, v_a_1313_);
v___y_1307_ = v___x_1314_;
goto v___jp_1306_;
}
else
{
v___y_1307_ = v_b_1305_;
goto v___jp_1306_;
}
}
else
{
lean_dec(v_addImportedEntry_1301_);
return v_b_1305_;
}
v___jp_1306_:
{
size_t v___x_1308_; size_t v___x_1309_; 
v___x_1308_ = ((size_t)1ULL);
v___x_1309_ = lean_usize_add(v_i_1303_, v___x_1308_);
v_i_1303_ = v___x_1309_;
v_b_1305_ = v___y_1307_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg___boxed(lean_object* v_addImportedEntry_1315_, lean_object* v_as_1316_, lean_object* v_i_1317_, lean_object* v_stop_1318_, lean_object* v_b_1319_){
_start:
{
size_t v_i_boxed_1320_; size_t v_stop_boxed_1321_; lean_object* v_res_1322_; 
v_i_boxed_1320_ = lean_unbox_usize(v_i_1317_);
lean_dec(v_i_1317_);
v_stop_boxed_1321_ = lean_unbox_usize(v_stop_1318_);
lean_dec(v_stop_1318_);
v_res_1322_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(v_addImportedEntry_1315_, v_as_1316_, v_i_boxed_1320_, v_stop_boxed_1321_, v_b_1319_);
lean_dec_ref(v_as_1316_);
return v_res_1322_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(lean_object* v_addImportedEntry_1323_, lean_object* v_as_1324_, size_t v_i_1325_, size_t v_stop_1326_, lean_object* v_b_1327_){
_start:
{
lean_object* v___y_1329_; uint8_t v___x_1333_; 
v___x_1333_ = lean_usize_dec_eq(v_i_1325_, v_stop_1326_);
if (v___x_1333_ == 0)
{
lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; uint8_t v___x_1337_; 
v___x_1334_ = lean_array_uget_borrowed(v_as_1324_, v_i_1325_);
v___x_1335_ = lean_unsigned_to_nat(0u);
v___x_1336_ = lean_array_get_size(v___x_1334_);
v___x_1337_ = lean_nat_dec_lt(v___x_1335_, v___x_1336_);
if (v___x_1337_ == 0)
{
v___y_1329_ = v_b_1327_;
goto v___jp_1328_;
}
else
{
size_t v___x_1338_; size_t v___x_1339_; lean_object* v___x_1340_; 
v___x_1338_ = ((size_t)0ULL);
v___x_1339_ = lean_usize_of_nat(v___x_1336_);
lean_inc(v_addImportedEntry_1323_);
v___x_1340_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(v_addImportedEntry_1323_, v___x_1334_, v___x_1338_, v___x_1339_, v_b_1327_);
v___y_1329_ = v___x_1340_;
goto v___jp_1328_;
}
}
else
{
lean_dec(v_addImportedEntry_1323_);
return v_b_1327_;
}
v___jp_1328_:
{
size_t v___x_1330_; size_t v___x_1331_; 
v___x_1330_ = ((size_t)1ULL);
v___x_1331_ = lean_usize_add(v_i_1325_, v___x_1330_);
v_i_1325_ = v___x_1331_;
v_b_1327_ = v___y_1329_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg___boxed(lean_object* v_addImportedEntry_1341_, lean_object* v_as_1342_, lean_object* v_i_1343_, lean_object* v_stop_1344_, lean_object* v_b_1345_){
_start:
{
size_t v_i_boxed_1346_; size_t v_stop_boxed_1347_; lean_object* v_res_1348_; 
v_i_boxed_1346_ = lean_unbox_usize(v_i_1343_);
lean_dec(v_i_1343_);
v_stop_boxed_1347_ = lean_unbox_usize(v_stop_1344_);
lean_dec(v_stop_1344_);
v_res_1348_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(v_addImportedEntry_1341_, v_as_1342_, v_i_boxed_1346_, v_stop_boxed_1347_, v_b_1345_);
lean_dec_ref(v_as_1342_);
return v_res_1348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0(lean_object* v_as_1349_, lean_object* v_finalizeImport_1350_, lean_object* v_initial_1351_, lean_object* v_addImportedEntry_1352_, lean_object* v_x_1353_){
_start:
{
lean_object* v___x_1354_; lean_object* v___x_1355_; uint8_t v___x_1356_; 
v___x_1354_ = lean_unsigned_to_nat(0u);
v___x_1355_ = lean_array_get_size(v_as_1349_);
v___x_1356_ = lean_nat_dec_lt(v___x_1354_, v___x_1355_);
if (v___x_1356_ == 0)
{
lean_object* v___x_1357_; 
lean_dec(v_addImportedEntry_1352_);
v___x_1357_ = lean_apply_1(v_finalizeImport_1350_, v_initial_1351_);
return v___x_1357_;
}
else
{
size_t v___x_1358_; size_t v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; 
v___x_1358_ = ((size_t)0ULL);
v___x_1359_ = lean_usize_of_nat(v___x_1355_);
v___x_1360_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(v_addImportedEntry_1352_, v_as_1349_, v___x_1358_, v___x_1359_, v_initial_1351_);
v___x_1361_ = lean_apply_1(v_finalizeImport_1350_, v___x_1360_);
return v___x_1361_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0___boxed(lean_object* v_as_1362_, lean_object* v_finalizeImport_1363_, lean_object* v_initial_1364_, lean_object* v_addImportedEntry_1365_, lean_object* v_x_1366_){
_start:
{
lean_object* v_res_1367_; 
v_res_1367_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0(v_as_1362_, v_finalizeImport_1363_, v_initial_1364_, v_addImportedEntry_1365_, v_x_1366_);
lean_dec_ref(v_as_1362_);
return v_res_1367_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(lean_object* v_as_1368_, size_t v_sz_1369_, size_t v_i_1370_, lean_object* v_b_1371_){
_start:
{
lean_object* v_a_1374_; uint8_t v___x_1378_; 
v___x_1378_ = lean_usize_dec_lt(v_i_1370_, v_sz_1369_);
if (v___x_1378_ == 0)
{
lean_object* v___x_1379_; 
v___x_1379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1379_, 0, v_b_1371_);
return v___x_1379_;
}
else
{
lean_object* v_a_1380_; 
v_a_1380_ = lean_array_uget_borrowed(v_as_1368_, v_i_1370_);
if (lean_obj_tag(v_a_1380_) == 1)
{
lean_object* v_a_1381_; lean_object* v_a_1382_; lean_object* v___x_1383_; 
v_a_1381_ = lean_ctor_get(v_a_1380_, 0);
v_a_1382_ = lean_ctor_get(v_a_1380_, 1);
lean_inc(v_a_1382_);
lean_inc(v_a_1381_);
v___x_1383_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_b_1371_, v_a_1381_, v_a_1382_);
v_a_1374_ = v___x_1383_;
goto v___jp_1373_;
}
else
{
v_a_1374_ = v_b_1371_;
goto v___jp_1373_;
}
}
v___jp_1373_:
{
size_t v___x_1375_; size_t v___x_1376_; 
v___x_1375_ = ((size_t)1ULL);
v___x_1376_ = lean_usize_add(v_i_1370_, v___x_1375_);
v_i_1370_ = v___x_1376_;
v_b_1371_ = v_a_1374_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg___boxed(lean_object* v_as_1384_, lean_object* v_sz_1385_, lean_object* v_i_1386_, lean_object* v_b_1387_, lean_object* v___y_1388_){
_start:
{
size_t v_sz_boxed_1389_; size_t v_i_boxed_1390_; lean_object* v_res_1391_; 
v_sz_boxed_1389_ = lean_unbox_usize(v_sz_1385_);
lean_dec(v_sz_1385_);
v_i_boxed_1390_ = lean_unbox_usize(v_i_1386_);
lean_dec(v_i_1386_);
v_res_1391_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(v_as_1384_, v_sz_boxed_1389_, v_i_boxed_1390_, v_b_1387_);
lean_dec_ref(v_as_1384_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(lean_object* v_as_1392_, size_t v_sz_1393_, size_t v_i_1394_, lean_object* v_b_1395_, lean_object* v___y_1396_){
_start:
{
lean_object* v_a_1399_; uint8_t v___x_1403_; 
v___x_1403_ = lean_usize_dec_lt(v_i_1394_, v_sz_1393_);
if (v___x_1403_ == 0)
{
lean_object* v___x_1404_; 
v___x_1404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1404_, 0, v_b_1395_);
return v___x_1404_;
}
else
{
lean_object* v_a_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; uint8_t v___x_1408_; 
v_a_1405_ = lean_array_uget_borrowed(v_as_1392_, v_i_1394_);
v___x_1406_ = lean_array_get_size(v_a_1405_);
v___x_1407_ = lean_unsigned_to_nat(0u);
v___x_1408_ = lean_nat_dec_eq(v___x_1406_, v___x_1407_);
if (v___x_1408_ == 0)
{
size_t v_sz_1409_; size_t v___x_1410_; lean_object* v___x_1411_; 
v_sz_1409_ = lean_array_size(v_a_1405_);
v___x_1410_ = ((size_t)0ULL);
v___x_1411_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(v_a_1405_, v_sz_1409_, v___x_1410_, v_b_1395_);
if (lean_ptr_tag(v___x_1411_) == 0)
{
lean_object* v_a_1412_; 
v_a_1412_ = lean_ctor_get(v___x_1411_, 0);
lean_inc(v_a_1412_);
lean_dec_ref_known(v___x_1411_, 1);
v_a_1399_ = v_a_1412_;
goto v___jp_1398_;
}
else
{
return v___x_1411_;
}
}
else
{
v_a_1399_ = v_b_1395_;
goto v___jp_1398_;
}
}
v___jp_1398_:
{
size_t v___x_1400_; size_t v___x_1401_; 
v___x_1400_ = ((size_t)1ULL);
v___x_1401_ = lean_usize_add(v_i_1394_, v___x_1400_);
v_i_1394_ = v___x_1401_;
v_b_1395_ = v_a_1399_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg___boxed(lean_object* v_as_1413_, lean_object* v_sz_1414_, lean_object* v_i_1415_, lean_object* v_b_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
size_t v_sz_boxed_1419_; size_t v_i_boxed_1420_; lean_object* v_res_1421_; 
v_sz_boxed_1419_ = lean_unbox_usize(v_sz_1414_);
lean_dec(v_sz_1414_);
v_i_boxed_1420_ = lean_unbox_usize(v_i_1415_);
lean_dec(v_i_1415_);
v_res_1421_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(v_as_1413_, v_sz_boxed_1419_, v_i_boxed_1420_, v_b_1416_, v___y_1417_);
lean_dec_ref(v___y_1417_);
lean_dec_ref(v_as_1413_);
return v_res_1421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(lean_object* v_initial_1422_, lean_object* v_addImportedEntry_1423_, lean_object* v_finalizeImport_1424_, lean_object* v_as_1425_, lean_object* v_a_1426_){
_start:
{
lean_object* v___f_1428_; lean_object* v_state_1429_; uint8_t v___x_1430_; lean_object* v_scopedEntries_1431_; size_t v_sz_1432_; size_t v___x_1433_; lean_object* v___x_1434_; 
lean_inc_ref(v_as_1425_);
v___f_1428_ = lean_alloc_closure((void*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1428_, 0, v_as_1425_);
lean_closure_set(v___f_1428_, 1, v_finalizeImport_1424_);
lean_closure_set(v___f_1428_, 2, v_initial_1422_);
lean_closure_set(v___f_1428_, 3, v_addImportedEntry_1423_);
v_state_1429_ = lean_mk_thunk(v___f_1428_);
v___x_1430_ = 1;
v_scopedEntries_1431_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4);
v_sz_1432_ = lean_array_size(v_as_1425_);
v___x_1433_ = ((size_t)0ULL);
v___x_1434_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(v_as_1425_, v_sz_1432_, v___x_1433_, v_scopedEntries_1431_, v_a_1426_);
lean_dec_ref(v_as_1425_);
if (lean_ptr_tag(v___x_1434_) == 0)
{
lean_object* v_a_1435_; lean_object* v___x_1437_; uint8_t v_isShared_1438_; uint8_t v_isSharedCheck_1449_; 
v_a_1435_ = lean_ctor_get(v___x_1434_, 0);
v_isSharedCheck_1449_ = !lean_is_exclusive(v___x_1434_);
if (v_isSharedCheck_1449_ == 0)
{
v___x_1437_ = v___x_1434_;
v_isShared_1438_ = v_isSharedCheck_1449_;
goto v_resetjp_1436_;
}
else
{
lean_inc(v_a_1435_);
lean_dec(v___x_1434_);
v___x_1437_ = lean_box(0);
v_isShared_1438_ = v_isSharedCheck_1449_;
goto v_resetjp_1436_;
}
v_resetjp_1436_:
{
lean_object* v___x_1439_; uint8_t v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1447_; 
v___x_1439_ = l_Lean_NameSet_empty;
v___x_1440_ = 0;
v___x_1441_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_1442_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_1442_, 0, v_state_1429_);
lean_ctor_set(v___x_1442_, 1, v___x_1439_);
lean_ctor_set(v___x_1442_, 2, v___x_1441_);
lean_ctor_set_uint8(v___x_1442_, sizeof(void*)*3, v___x_1430_);
lean_ctor_set_uint8(v___x_1442_, sizeof(void*)*3 + 1, v___x_1440_);
v___x_1443_ = lean_box(0);
v___x_1444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1444_, 0, v___x_1442_);
lean_ctor_set(v___x_1444_, 1, v___x_1443_);
v___x_1445_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1444_);
lean_ctor_set(v___x_1445_, 1, v_a_1435_);
lean_ctor_set(v___x_1445_, 2, v___x_1443_);
if (v_isShared_1438_ == 0)
{
lean_ctor_set(v___x_1437_, 0, v___x_1445_);
v___x_1447_ = v___x_1437_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v___x_1445_);
v___x_1447_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
return v___x_1447_;
}
}
}
else
{
lean_object* v_a_1450_; lean_object* v___x_1452_; uint8_t v_isShared_1453_; uint8_t v_isSharedCheck_1457_; 
lean_dec_ref(v_state_1429_);
v_a_1450_ = lean_ctor_get(v___x_1434_, 0);
v_isSharedCheck_1457_ = !lean_is_exclusive(v___x_1434_);
if (v_isSharedCheck_1457_ == 0)
{
v___x_1452_ = v___x_1434_;
v_isShared_1453_ = v_isSharedCheck_1457_;
goto v_resetjp_1451_;
}
else
{
lean_inc(v_a_1450_);
lean_dec(v___x_1434_);
v___x_1452_ = lean_box(0);
v_isShared_1453_ = v_isSharedCheck_1457_;
goto v_resetjp_1451_;
}
v_resetjp_1451_:
{
lean_object* v___x_1455_; 
if (v_isShared_1453_ == 0)
{
v___x_1455_ = v___x_1452_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v_a_1450_);
v___x_1455_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
return v___x_1455_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___boxed(lean_object* v_initial_1458_, lean_object* v_addImportedEntry_1459_, lean_object* v_finalizeImport_1460_, lean_object* v_as_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_){
_start:
{
lean_object* v_res_1464_; 
v_res_1464_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(v_initial_1458_, v_addImportedEntry_1459_, v_finalizeImport_1460_, v_as_1461_, v_a_1462_);
lean_dec_ref(v_a_1462_);
return v_res_1464_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy(lean_object* v_00_u03c3_1465_, lean_object* v_00_u03b1_1466_, lean_object* v_initial_1467_, lean_object* v_addImportedEntry_1468_, lean_object* v_finalizeImport_1469_, lean_object* v_as_1470_, lean_object* v_a_1471_){
_start:
{
lean_object* v___x_1473_; 
v___x_1473_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(v_initial_1467_, v_addImportedEntry_1468_, v_finalizeImport_1469_, v_as_1470_, v_a_1471_);
return v___x_1473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___boxed(lean_object* v_00_u03c3_1474_, lean_object* v_00_u03b1_1475_, lean_object* v_initial_1476_, lean_object* v_addImportedEntry_1477_, lean_object* v_finalizeImport_1478_, lean_object* v_as_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_){
_start:
{
lean_object* v_res_1482_; 
v_res_1482_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy(v_00_u03c3_1474_, v_00_u03b1_1475_, v_initial_1476_, v_addImportedEntry_1477_, v_finalizeImport_1478_, v_as_1479_, v_a_1480_);
lean_dec_ref(v_a_1480_);
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0(lean_object* v_00_u03b1_1483_, lean_object* v_00_u03c3_1484_, lean_object* v_addImportedEntry_1485_, lean_object* v_as_1486_, size_t v_i_1487_, size_t v_stop_1488_, lean_object* v_b_1489_){
_start:
{
lean_object* v___x_1490_; 
v___x_1490_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(v_addImportedEntry_1485_, v_as_1486_, v_i_1487_, v_stop_1488_, v_b_1489_);
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___boxed(lean_object* v_00_u03b1_1491_, lean_object* v_00_u03c3_1492_, lean_object* v_addImportedEntry_1493_, lean_object* v_as_1494_, lean_object* v_i_1495_, lean_object* v_stop_1496_, lean_object* v_b_1497_){
_start:
{
size_t v_i_boxed_1498_; size_t v_stop_boxed_1499_; lean_object* v_res_1500_; 
v_i_boxed_1498_ = lean_unbox_usize(v_i_1495_);
lean_dec(v_i_1495_);
v_stop_boxed_1499_ = lean_unbox_usize(v_stop_1496_);
lean_dec(v_stop_1496_);
v_res_1500_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0(v_00_u03b1_1491_, v_00_u03c3_1492_, v_addImportedEntry_1493_, v_as_1494_, v_i_boxed_1498_, v_stop_boxed_1499_, v_b_1497_);
lean_dec_ref(v_as_1494_);
return v_res_1500_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1(lean_object* v_00_u03b1_1501_, lean_object* v_00_u03c3_1502_, lean_object* v_addImportedEntry_1503_, lean_object* v_as_1504_, size_t v_i_1505_, size_t v_stop_1506_, lean_object* v_b_1507_){
_start:
{
lean_object* v___x_1508_; 
v___x_1508_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(v_addImportedEntry_1503_, v_as_1504_, v_i_1505_, v_stop_1506_, v_b_1507_);
return v___x_1508_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___boxed(lean_object* v_00_u03b1_1509_, lean_object* v_00_u03c3_1510_, lean_object* v_addImportedEntry_1511_, lean_object* v_as_1512_, lean_object* v_i_1513_, lean_object* v_stop_1514_, lean_object* v_b_1515_){
_start:
{
size_t v_i_boxed_1516_; size_t v_stop_boxed_1517_; lean_object* v_res_1518_; 
v_i_boxed_1516_ = lean_unbox_usize(v_i_1513_);
lean_dec(v_i_1513_);
v_stop_boxed_1517_ = lean_unbox_usize(v_stop_1514_);
lean_dec(v_stop_1514_);
v_res_1518_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1(v_00_u03b1_1509_, v_00_u03c3_1510_, v_addImportedEntry_1511_, v_as_1512_, v_i_boxed_1516_, v_stop_boxed_1517_, v_b_1515_);
lean_dec_ref(v_as_1512_);
return v_res_1518_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2(lean_object* v_00_u03b1_1519_, lean_object* v_as_1520_, size_t v_sz_1521_, size_t v_i_1522_, lean_object* v_b_1523_, lean_object* v___y_1524_){
_start:
{
lean_object* v___x_1526_; 
v___x_1526_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(v_as_1520_, v_sz_1521_, v_i_1522_, v_b_1523_);
return v___x_1526_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___boxed(lean_object* v_00_u03b1_1527_, lean_object* v_as_1528_, lean_object* v_sz_1529_, lean_object* v_i_1530_, lean_object* v_b_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_){
_start:
{
size_t v_sz_boxed_1534_; size_t v_i_boxed_1535_; lean_object* v_res_1536_; 
v_sz_boxed_1534_ = lean_unbox_usize(v_sz_1529_);
lean_dec(v_sz_1529_);
v_i_boxed_1535_ = lean_unbox_usize(v_i_1530_);
lean_dec(v_i_1530_);
v_res_1536_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2(v_00_u03b1_1527_, v_as_1528_, v_sz_boxed_1534_, v_i_boxed_1535_, v_b_1531_, v___y_1532_);
lean_dec_ref(v___y_1532_);
lean_dec_ref(v_as_1528_);
return v_res_1536_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3(lean_object* v_00_u03b1_1537_, lean_object* v_as_1538_, size_t v_sz_1539_, size_t v_i_1540_, lean_object* v_b_1541_, lean_object* v___y_1542_){
_start:
{
lean_object* v___x_1544_; 
v___x_1544_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(v_as_1538_, v_sz_1539_, v_i_1540_, v_b_1541_, v___y_1542_);
return v___x_1544_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___boxed(lean_object* v_00_u03b1_1545_, lean_object* v_as_1546_, lean_object* v_sz_1547_, lean_object* v_i_1548_, lean_object* v_b_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_){
_start:
{
size_t v_sz_boxed_1552_; size_t v_i_boxed_1553_; lean_object* v_res_1554_; 
v_sz_boxed_1552_ = lean_unbox_usize(v_sz_1547_);
lean_dec(v_sz_1547_);
v_i_boxed_1553_ = lean_unbox_usize(v_i_1548_);
lean_dec(v_i_1548_);
v_res_1554_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3(v_00_u03b1_1545_, v_as_1546_, v_sz_boxed_1552_, v_i_boxed_1553_, v_b_1549_, v___y_1550_);
lean_dec_ref(v___y_1550_);
lean_dec_ref(v_as_1546_);
return v_res_1554_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg___lam__0(lean_object* v_descr_1555_, lean_object* v_a_1556_, lean_object* v_x_1557_){
_start:
{
lean_object* v_addEntry_1558_; lean_object* v___x_1559_; 
v_addEntry_1558_ = lean_ctor_get(v_descr_1555_, 4);
lean_inc(v_addEntry_1558_);
lean_dec_ref(v_descr_1555_);
v___x_1559_ = lean_apply_2(v_addEntry_1558_, v_x_1557_, v_a_1556_);
return v___x_1559_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(lean_object* v_a_1560_, lean_object* v_descr_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_){
_start:
{
if (!lean_is_scalar(v_a_1563_))
{
lean_object* v_head_1566_; lean_object* v_tail_1567_; lean_object* v___x_1569_; uint8_t v_isShared_1570_; uint8_t v_isSharedCheck_1582_; 
v_head_1566_ = lean_ctor_get(v_a_1563_, 0);
v_tail_1567_ = lean_ctor_get(v_a_1563_, 1);
v_isSharedCheck_1582_ = !lean_is_exclusive(v_a_1563_);
if (v_isSharedCheck_1582_ == 0)
{
v___x_1569_ = v_a_1563_;
v_isShared_1570_ = v_isSharedCheck_1582_;
goto v_resetjp_1568_;
}
else
{
lean_inc(v_tail_1567_);
lean_inc(v_head_1566_);
lean_dec(v_a_1563_);
v___x_1569_ = lean_box(0);
v_isShared_1570_ = v_isSharedCheck_1582_;
goto v_resetjp_1568_;
}
v_resetjp_1568_:
{
lean_object* v___y_1572_; lean_object* v_activeScopes_1577_; uint8_t v___x_1578_; 
v_activeScopes_1577_ = lean_ctor_get(v_head_1566_, 1);
v___x_1578_ = l_Lean_NameSet_contains(v_activeScopes_1577_, v_a_1560_);
if (v___x_1578_ == 0)
{
v___y_1572_ = v_head_1566_;
goto v___jp_1571_;
}
else
{
lean_object* v___f_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; 
lean_inc_n(v_a_1562_, 2);
lean_inc_ref_n(v_descr_1561_, 2);
v___f_1579_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1579_, 0, v_descr_1561_);
lean_closure_set(v___f_1579_, 1, v_a_1562_);
v___x_1580_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_1566_, v___f_1579_);
v___x_1581_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_1561_, v___x_1580_, v_a_1562_);
v___y_1572_ = v___x_1581_;
goto v___jp_1571_;
}
v___jp_1571_:
{
lean_object* v___x_1574_; 
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 1, v_a_1564_);
lean_ctor_set(v___x_1569_, 0, v___y_1572_);
v___x_1574_ = v___x_1569_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v___y_1572_);
lean_ctor_set(v_reuseFailAlloc_1576_, 1, v_a_1564_);
v___x_1574_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
v_a_1563_ = v_tail_1567_;
v_a_1564_ = v___x_1574_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1565_; 
lean_dec(v_a_1562_);
lean_dec_ref(v_descr_1561_);
v___x_1565_ = l_List_reverse___redArg(v_a_1564_);
return v___x_1565_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg___boxed(lean_object* v_a_1583_, lean_object* v_descr_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_){
_start:
{
lean_object* v_res_1588_; 
v_res_1588_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(v_a_1583_, v_descr_1584_, v_a_1585_, v_a_1586_, v_a_1587_);
lean_dec(v_a_1583_);
return v_res_1588_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg(lean_object* v_descr_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_){
_start:
{
if (!lean_is_scalar(v_a_1591_))
{
lean_object* v_head_1594_; lean_object* v_tail_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1605_; 
v_head_1594_ = lean_ctor_get(v_a_1591_, 0);
v_tail_1595_ = lean_ctor_get(v_a_1591_, 1);
v_isSharedCheck_1605_ = !lean_is_exclusive(v_a_1591_);
if (v_isSharedCheck_1605_ == 0)
{
v___x_1597_ = v_a_1591_;
v_isShared_1598_ = v_isSharedCheck_1605_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_tail_1595_);
lean_inc(v_head_1594_);
lean_dec(v_a_1591_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1605_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v___f_1599_; lean_object* v___x_1600_; lean_object* v___x_1602_; 
lean_inc(v_a_1590_);
lean_inc_ref(v_descr_1589_);
v___f_1599_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1599_, 0, v_descr_1589_);
lean_closure_set(v___f_1599_, 1, v_a_1590_);
v___x_1600_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_1594_, v___f_1599_);
if (v_isShared_1598_ == 0)
{
lean_ctor_set(v___x_1597_, 1, v_a_1592_);
lean_ctor_set(v___x_1597_, 0, v___x_1600_);
v___x_1602_ = v___x_1597_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1604_; 
v_reuseFailAlloc_1604_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1604_, 0, v___x_1600_);
lean_ctor_set(v_reuseFailAlloc_1604_, 1, v_a_1592_);
v___x_1602_ = v_reuseFailAlloc_1604_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
v_a_1591_ = v_tail_1595_;
v_a_1592_ = v___x_1602_;
goto _start;
}
}
}
else
{
lean_object* v___x_1593_; 
lean_dec(v_a_1590_);
lean_dec_ref(v_descr_1589_);
v___x_1593_ = l_List_reverse___redArg(v_a_1592_);
return v___x_1593_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntryFn___redArg(lean_object* v_descr_1606_, lean_object* v_s_1607_, lean_object* v_e_1608_){
_start:
{
if (lean_ptr_tag(v_e_1608_) == 0)
{
lean_object* v_stateStack_1609_; lean_object* v_scopedEntries_1610_; lean_object* v_newEntries_1611_; lean_object* v___x_1613_; uint8_t v_isShared_1614_; uint8_t v_isSharedCheck_1631_; 
v_stateStack_1609_ = lean_ctor_get(v_s_1607_, 0);
v_scopedEntries_1610_ = lean_ctor_get(v_s_1607_, 1);
v_newEntries_1611_ = lean_ctor_get(v_s_1607_, 2);
v_isSharedCheck_1631_ = !lean_is_exclusive(v_s_1607_);
if (v_isSharedCheck_1631_ == 0)
{
v___x_1613_ = v_s_1607_;
v_isShared_1614_ = v_isSharedCheck_1631_;
goto v_resetjp_1612_;
}
else
{
lean_inc(v_newEntries_1611_);
lean_inc(v_scopedEntries_1610_);
lean_inc(v_stateStack_1609_);
lean_dec(v_s_1607_);
v___x_1613_ = lean_box(0);
v_isShared_1614_ = v_isSharedCheck_1631_;
goto v_resetjp_1612_;
}
v_resetjp_1612_:
{
lean_object* v_a_1615_; lean_object* v___x_1617_; uint8_t v_isShared_1618_; uint8_t v_isSharedCheck_1630_; 
v_a_1615_ = lean_ctor_get(v_e_1608_, 0);
v_isSharedCheck_1630_ = !lean_is_exclusive(v_e_1608_);
if (v_isSharedCheck_1630_ == 0)
{
v___x_1617_ = v_e_1608_;
v_isShared_1618_ = v_isSharedCheck_1630_;
goto v_resetjp_1616_;
}
else
{
lean_inc(v_a_1615_);
lean_dec(v_e_1608_);
v___x_1617_ = lean_box(0);
v_isShared_1618_ = v_isSharedCheck_1630_;
goto v_resetjp_1616_;
}
v_resetjp_1616_:
{
lean_object* v_toOLeanEntry_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1624_; 
v_toOLeanEntry_1619_ = lean_ctor_get(v_descr_1606_, 3);
lean_inc(v_toOLeanEntry_1619_);
v___x_1620_ = lean_box(0);
lean_inc(v_a_1615_);
v___x_1621_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg(v_descr_1606_, v_a_1615_, v_stateStack_1609_, v___x_1620_);
v___x_1622_ = lean_apply_1(v_toOLeanEntry_1619_, v_a_1615_);
if (v_isShared_1618_ == 0)
{
lean_ctor_set(v___x_1617_, 0, v___x_1622_);
v___x_1624_ = v___x_1617_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___x_1622_);
v___x_1624_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
lean_object* v___x_1625_; lean_object* v___x_1627_; 
v___x_1625_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1625_, 0, v___x_1624_);
lean_ctor_set(v___x_1625_, 1, v_newEntries_1611_);
if (v_isShared_1614_ == 0)
{
lean_ctor_set(v___x_1613_, 2, v___x_1625_);
lean_ctor_set(v___x_1613_, 0, v___x_1621_);
v___x_1627_ = v___x_1613_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v___x_1621_);
lean_ctor_set(v_reuseFailAlloc_1628_, 1, v_scopedEntries_1610_);
lean_ctor_set(v_reuseFailAlloc_1628_, 2, v___x_1625_);
v___x_1627_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
return v___x_1627_;
}
}
}
}
}
else
{
lean_object* v_stateStack_1632_; lean_object* v_scopedEntries_1633_; lean_object* v_newEntries_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1656_; 
v_stateStack_1632_ = lean_ctor_get(v_s_1607_, 0);
v_scopedEntries_1633_ = lean_ctor_get(v_s_1607_, 1);
v_newEntries_1634_ = lean_ctor_get(v_s_1607_, 2);
v_isSharedCheck_1656_ = !lean_is_exclusive(v_s_1607_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1636_ = v_s_1607_;
v_isShared_1637_ = v_isSharedCheck_1656_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_newEntries_1634_);
lean_inc(v_scopedEntries_1633_);
lean_inc(v_stateStack_1632_);
lean_dec(v_s_1607_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1656_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
lean_object* v_a_1638_; lean_object* v_a_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1655_; 
v_a_1638_ = lean_ctor_get(v_e_1608_, 0);
v_a_1639_ = lean_ctor_get(v_e_1608_, 1);
v_isSharedCheck_1655_ = !lean_is_exclusive(v_e_1608_);
if (v_isSharedCheck_1655_ == 0)
{
v___x_1641_ = v_e_1608_;
v_isShared_1642_ = v_isSharedCheck_1655_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_a_1639_);
lean_inc(v_a_1638_);
lean_dec(v_e_1608_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1655_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
lean_object* v_toOLeanEntry_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1649_; 
v_toOLeanEntry_1643_ = lean_ctor_get(v_descr_1606_, 3);
lean_inc(v_toOLeanEntry_1643_);
v___x_1644_ = lean_box(0);
lean_inc_n(v_a_1639_, 2);
v___x_1645_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(v_a_1638_, v_descr_1606_, v_a_1639_, v_stateStack_1632_, v___x_1644_);
lean_inc(v_a_1638_);
v___x_1646_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_scopedEntries_1633_, v_a_1638_, v_a_1639_);
v___x_1647_ = lean_apply_1(v_toOLeanEntry_1643_, v_a_1639_);
if (v_isShared_1642_ == 0)
{
lean_ctor_set(v___x_1641_, 1, v___x_1647_);
v___x_1649_ = v___x_1641_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v_a_1638_);
lean_ctor_set(v_reuseFailAlloc_1654_, 1, v___x_1647_);
v___x_1649_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
lean_object* v___x_1650_; lean_object* v___x_1652_; 
v___x_1650_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1650_, 0, v___x_1649_);
lean_ctor_set(v___x_1650_, 1, v_newEntries_1634_);
if (v_isShared_1637_ == 0)
{
lean_ctor_set(v___x_1636_, 2, v___x_1650_);
lean_ctor_set(v___x_1636_, 1, v___x_1646_);
lean_ctor_set(v___x_1636_, 0, v___x_1645_);
v___x_1652_ = v___x_1636_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v___x_1645_);
lean_ctor_set(v_reuseFailAlloc_1653_, 1, v___x_1646_);
lean_ctor_set(v_reuseFailAlloc_1653_, 2, v___x_1650_);
v___x_1652_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
return v___x_1652_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntryFn(lean_object* v_00_u03b1_1657_, lean_object* v_00_u03b2_1658_, lean_object* v_00_u03c3_1659_, lean_object* v_descr_1660_, lean_object* v_s_1661_, lean_object* v_e_1662_){
_start:
{
lean_object* v___x_1663_; 
v___x_1663_ = l_Lean_ScopedEnvExtension_addEntryFn___redArg(v_descr_1660_, v_s_1661_, v_e_1662_);
return v___x_1663_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0(lean_object* v_00_u03c3_1664_, lean_object* v_00_u03b2_1665_, lean_object* v_00_u03b1_1666_, lean_object* v_descr_1667_, lean_object* v_a_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_){
_start:
{
lean_object* v___x_1671_; 
v___x_1671_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg(v_descr_1667_, v_a_1668_, v_a_1669_, v_a_1670_);
return v___x_1671_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1(lean_object* v_00_u03c3_1672_, lean_object* v_a_1673_, lean_object* v_00_u03b2_1674_, lean_object* v_00_u03b1_1675_, lean_object* v_descr_1676_, lean_object* v_a_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_){
_start:
{
lean_object* v___x_1680_; 
v___x_1680_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(v_a_1673_, v_descr_1676_, v_a_1677_, v_a_1678_, v_a_1679_);
return v___x_1680_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___boxed(lean_object* v_00_u03c3_1681_, lean_object* v_a_1682_, lean_object* v_00_u03b2_1683_, lean_object* v_00_u03b1_1684_, lean_object* v_descr_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_){
_start:
{
lean_object* v_res_1689_; 
v_res_1689_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1(v_00_u03c3_1681_, v_a_1682_, v_00_u03b2_1683_, v_00_u03b1_1684_, v_descr_1685_, v_a_1686_, v_a_1687_, v_a_1688_);
lean_dec(v_a_1682_);
return v_res_1689_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(lean_object* v_descr_1690_, lean_object* v_env_1691_, lean_object* v_as_1692_, size_t v_sz_1693_, size_t v_i_1694_, lean_object* v_b_1695_){
_start:
{
lean_object* v_a_1697_; uint8_t v___x_1701_; 
v___x_1701_ = lean_usize_dec_lt(v_i_1694_, v_sz_1693_);
if (v___x_1701_ == 0)
{
lean_dec_ref(v_env_1691_);
lean_dec_ref(v_descr_1690_);
return v_b_1695_;
}
else
{
lean_object* v_snd_1702_; lean_object* v_fst_1703_; lean_object* v___x_1705_; uint8_t v_isShared_1706_; uint8_t v_isSharedCheck_1803_; 
v_snd_1702_ = lean_ctor_get(v_b_1695_, 1);
v_fst_1703_ = lean_ctor_get(v_b_1695_, 0);
v_isSharedCheck_1803_ = !lean_is_exclusive(v_b_1695_);
if (v_isSharedCheck_1803_ == 0)
{
v___x_1705_ = v_b_1695_;
v_isShared_1706_ = v_isSharedCheck_1803_;
goto v_resetjp_1704_;
}
else
{
lean_inc(v_snd_1702_);
lean_inc(v_fst_1703_);
lean_dec(v_b_1695_);
v___x_1705_ = lean_box(0);
v_isShared_1706_ = v_isSharedCheck_1803_;
goto v_resetjp_1704_;
}
v_resetjp_1704_:
{
lean_object* v_fst_1707_; lean_object* v_snd_1708_; lean_object* v___x_1710_; uint8_t v_isShared_1711_; uint8_t v_isSharedCheck_1802_; 
v_fst_1707_ = lean_ctor_get(v_snd_1702_, 0);
v_snd_1708_ = lean_ctor_get(v_snd_1702_, 1);
v_isSharedCheck_1802_ = !lean_is_exclusive(v_snd_1702_);
if (v_isSharedCheck_1802_ == 0)
{
v___x_1710_ = v_snd_1702_;
v_isShared_1711_ = v_isSharedCheck_1802_;
goto v_resetjp_1709_;
}
else
{
lean_inc(v_snd_1708_);
lean_inc(v_fst_1707_);
lean_dec(v_snd_1702_);
v___x_1710_ = lean_box(0);
v_isShared_1711_ = v_isSharedCheck_1802_;
goto v_resetjp_1709_;
}
v_resetjp_1709_:
{
lean_object* v_a_1712_; 
v_a_1712_ = lean_array_uget(v_as_1692_, v_i_1694_);
if (lean_obj_tag(v_a_1712_) == 0)
{
lean_object* v_a_1713_; lean_object* v___x_1715_; uint8_t v_isShared_1716_; uint8_t v_isSharedCheck_1762_; 
v_a_1713_ = lean_ctor_get(v_a_1712_, 0);
v_isSharedCheck_1762_ = !lean_is_exclusive(v_a_1712_);
if (v_isSharedCheck_1762_ == 0)
{
v___x_1715_ = v_a_1712_;
v_isShared_1716_ = v_isSharedCheck_1762_;
goto v_resetjp_1714_;
}
else
{
lean_inc(v_a_1713_);
lean_dec(v_a_1712_);
v___x_1715_ = lean_box(0);
v_isShared_1716_ = v_isSharedCheck_1762_;
goto v_resetjp_1714_;
}
v_resetjp_1714_:
{
lean_object* v_exportEntry_x3f_1717_; lean_object* v___x_1718_; lean_object* v_exported_1719_; lean_object* v_server_1720_; lean_object* v_private_1721_; lean_object* v___y_1723_; lean_object* v_server_1724_; lean_object* v_exported_1743_; 
v_exportEntry_x3f_1717_ = lean_ctor_get(v_descr_1690_, 7);
lean_inc_ref(v_exportEntry_x3f_1717_);
lean_inc_ref(v_env_1691_);
v___x_1718_ = lean_apply_2(v_exportEntry_x3f_1717_, v_env_1691_, v_a_1713_);
v_exported_1719_ = lean_ctor_get(v___x_1718_, 0);
lean_inc(v_exported_1719_);
v_server_1720_ = lean_ctor_get(v___x_1718_, 1);
lean_inc(v_server_1720_);
v_private_1721_ = lean_ctor_get(v___x_1718_, 2);
lean_inc(v_private_1721_);
lean_dec_ref(v___x_1718_);
if (lean_obj_tag(v_exported_1719_) == 1)
{
lean_object* v_val_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1761_; 
v_val_1753_ = lean_ctor_get(v_exported_1719_, 0);
v_isSharedCheck_1761_ = !lean_is_exclusive(v_exported_1719_);
if (v_isSharedCheck_1761_ == 0)
{
v___x_1755_ = v_exported_1719_;
v_isShared_1756_ = v_isSharedCheck_1761_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_val_1753_);
lean_dec(v_exported_1719_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1761_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
lean_object* v___x_1758_; 
if (v_isShared_1756_ == 0)
{
lean_ctor_set_tag(v___x_1755_, 0);
v___x_1758_ = v___x_1755_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1760_; 
v_reuseFailAlloc_1760_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1760_, 0, v_val_1753_);
v___x_1758_ = v_reuseFailAlloc_1760_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
lean_object* v___x_1759_; 
v___x_1759_ = lean_array_push(v_fst_1703_, v___x_1758_);
v_exported_1743_ = v___x_1759_;
goto v___jp_1742_;
}
}
}
else
{
lean_dec(v_exported_1719_);
v_exported_1743_ = v_fst_1703_;
goto v___jp_1742_;
}
v___jp_1722_:
{
if (lean_obj_tag(v_private_1721_) == 1)
{
lean_object* v_val_1725_; lean_object* v___x_1727_; 
v_val_1725_ = lean_ctor_get(v_private_1721_, 0);
lean_inc(v_val_1725_);
lean_dec_ref_known(v_private_1721_, 1);
if (v_isShared_1716_ == 0)
{
lean_ctor_set(v___x_1715_, 0, v_val_1725_);
v___x_1727_ = v___x_1715_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1735_; 
v_reuseFailAlloc_1735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1735_, 0, v_val_1725_);
v___x_1727_ = v_reuseFailAlloc_1735_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
lean_object* v___x_1728_; lean_object* v___x_1730_; 
v___x_1728_ = lean_array_push(v_snd_1708_, v___x_1727_);
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 1, v___x_1728_);
lean_ctor_set(v___x_1710_, 0, v_server_1724_);
v___x_1730_ = v___x_1710_;
goto v_reusejp_1729_;
}
else
{
lean_object* v_reuseFailAlloc_1734_; 
v_reuseFailAlloc_1734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1734_, 0, v_server_1724_);
lean_ctor_set(v_reuseFailAlloc_1734_, 1, v___x_1728_);
v___x_1730_ = v_reuseFailAlloc_1734_;
goto v_reusejp_1729_;
}
v_reusejp_1729_:
{
lean_object* v___x_1732_; 
if (v_isShared_1706_ == 0)
{
lean_ctor_set(v___x_1705_, 1, v___x_1730_);
lean_ctor_set(v___x_1705_, 0, v___y_1723_);
v___x_1732_ = v___x_1705_;
goto v_reusejp_1731_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v___y_1723_);
lean_ctor_set(v_reuseFailAlloc_1733_, 1, v___x_1730_);
v___x_1732_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1731_;
}
v_reusejp_1731_:
{
v_a_1697_ = v___x_1732_;
goto v___jp_1696_;
}
}
}
}
else
{
lean_object* v___x_1737_; 
lean_dec(v_private_1721_);
lean_del_object(v___x_1715_);
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 0, v_server_1724_);
v___x_1737_ = v___x_1710_;
goto v_reusejp_1736_;
}
else
{
lean_object* v_reuseFailAlloc_1741_; 
v_reuseFailAlloc_1741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1741_, 0, v_server_1724_);
lean_ctor_set(v_reuseFailAlloc_1741_, 1, v_snd_1708_);
v___x_1737_ = v_reuseFailAlloc_1741_;
goto v_reusejp_1736_;
}
v_reusejp_1736_:
{
lean_object* v___x_1739_; 
if (v_isShared_1706_ == 0)
{
lean_ctor_set(v___x_1705_, 1, v___x_1737_);
lean_ctor_set(v___x_1705_, 0, v___y_1723_);
v___x_1739_ = v___x_1705_;
goto v_reusejp_1738_;
}
else
{
lean_object* v_reuseFailAlloc_1740_; 
v_reuseFailAlloc_1740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1740_, 0, v___y_1723_);
lean_ctor_set(v_reuseFailAlloc_1740_, 1, v___x_1737_);
v___x_1739_ = v_reuseFailAlloc_1740_;
goto v_reusejp_1738_;
}
v_reusejp_1738_:
{
v_a_1697_ = v___x_1739_;
goto v___jp_1696_;
}
}
}
}
v___jp_1742_:
{
if (lean_obj_tag(v_server_1720_) == 1)
{
lean_object* v_val_1744_; lean_object* v___x_1746_; uint8_t v_isShared_1747_; uint8_t v_isSharedCheck_1752_; 
v_val_1744_ = lean_ctor_get(v_server_1720_, 0);
v_isSharedCheck_1752_ = !lean_is_exclusive(v_server_1720_);
if (v_isSharedCheck_1752_ == 0)
{
v___x_1746_ = v_server_1720_;
v_isShared_1747_ = v_isSharedCheck_1752_;
goto v_resetjp_1745_;
}
else
{
lean_inc(v_val_1744_);
lean_dec(v_server_1720_);
v___x_1746_ = lean_box(0);
v_isShared_1747_ = v_isSharedCheck_1752_;
goto v_resetjp_1745_;
}
v_resetjp_1745_:
{
lean_object* v___x_1749_; 
if (v_isShared_1747_ == 0)
{
lean_ctor_set_tag(v___x_1746_, 0);
v___x_1749_ = v___x_1746_;
goto v_reusejp_1748_;
}
else
{
lean_object* v_reuseFailAlloc_1751_; 
v_reuseFailAlloc_1751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1751_, 0, v_val_1744_);
v___x_1749_ = v_reuseFailAlloc_1751_;
goto v_reusejp_1748_;
}
v_reusejp_1748_:
{
lean_object* v___x_1750_; 
v___x_1750_ = lean_array_push(v_fst_1707_, v___x_1749_);
v___y_1723_ = v_exported_1743_;
v_server_1724_ = v___x_1750_;
goto v___jp_1722_;
}
}
}
else
{
lean_dec(v_server_1720_);
v___y_1723_ = v_exported_1743_;
v_server_1724_ = v_fst_1707_;
goto v___jp_1722_;
}
}
}
}
else
{
lean_object* v_a_1763_; lean_object* v_a_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1801_; 
v_a_1763_ = lean_ctor_get(v_a_1712_, 0);
v_a_1764_ = lean_ctor_get(v_a_1712_, 1);
v_isSharedCheck_1801_ = !lean_is_exclusive(v_a_1712_);
if (v_isSharedCheck_1801_ == 0)
{
v___x_1766_ = v_a_1712_;
v_isShared_1767_ = v_isSharedCheck_1801_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_a_1764_);
lean_inc(v_a_1763_);
lean_dec(v_a_1712_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1801_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
lean_object* v_exportEntry_x3f_1768_; lean_object* v___x_1769_; lean_object* v_exported_1770_; lean_object* v_server_1771_; lean_object* v_private_1772_; lean_object* v___y_1774_; lean_object* v_server_1775_; lean_object* v_exported_1794_; 
v_exportEntry_x3f_1768_ = lean_ctor_get(v_descr_1690_, 7);
lean_inc_ref(v_exportEntry_x3f_1768_);
lean_inc_ref(v_env_1691_);
v___x_1769_ = lean_apply_2(v_exportEntry_x3f_1768_, v_env_1691_, v_a_1764_);
v_exported_1770_ = lean_ctor_get(v___x_1769_, 0);
lean_inc(v_exported_1770_);
v_server_1771_ = lean_ctor_get(v___x_1769_, 1);
lean_inc(v_server_1771_);
v_private_1772_ = lean_ctor_get(v___x_1769_, 2);
lean_inc(v_private_1772_);
lean_dec_ref(v___x_1769_);
if (lean_obj_tag(v_exported_1770_) == 1)
{
lean_object* v_val_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; 
v_val_1798_ = lean_ctor_get(v_exported_1770_, 0);
lean_inc(v_val_1798_);
lean_dec_ref_known(v_exported_1770_, 1);
lean_inc(v_a_1763_);
v___x_1799_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1799_, 0, v_a_1763_);
lean_ctor_set(v___x_1799_, 1, v_val_1798_);
v___x_1800_ = lean_array_push(v_fst_1703_, v___x_1799_);
v_exported_1794_ = v___x_1800_;
goto v___jp_1793_;
}
else
{
lean_dec(v_exported_1770_);
v_exported_1794_ = v_fst_1703_;
goto v___jp_1793_;
}
v___jp_1773_:
{
if (lean_obj_tag(v_private_1772_) == 1)
{
lean_object* v_val_1776_; lean_object* v___x_1778_; 
v_val_1776_ = lean_ctor_get(v_private_1772_, 0);
lean_inc(v_val_1776_);
lean_dec_ref_known(v_private_1772_, 1);
if (v_isShared_1767_ == 0)
{
lean_ctor_set(v___x_1766_, 1, v_val_1776_);
v___x_1778_ = v___x_1766_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v_a_1763_);
lean_ctor_set(v_reuseFailAlloc_1786_, 1, v_val_1776_);
v___x_1778_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
lean_object* v___x_1779_; lean_object* v___x_1781_; 
v___x_1779_ = lean_array_push(v_snd_1708_, v___x_1778_);
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 1, v___x_1779_);
lean_ctor_set(v___x_1710_, 0, v_server_1775_);
v___x_1781_ = v___x_1710_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v_server_1775_);
lean_ctor_set(v_reuseFailAlloc_1785_, 1, v___x_1779_);
v___x_1781_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
lean_object* v___x_1783_; 
if (v_isShared_1706_ == 0)
{
lean_ctor_set(v___x_1705_, 1, v___x_1781_);
lean_ctor_set(v___x_1705_, 0, v___y_1774_);
v___x_1783_ = v___x_1705_;
goto v_reusejp_1782_;
}
else
{
lean_object* v_reuseFailAlloc_1784_; 
v_reuseFailAlloc_1784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1784_, 0, v___y_1774_);
lean_ctor_set(v_reuseFailAlloc_1784_, 1, v___x_1781_);
v___x_1783_ = v_reuseFailAlloc_1784_;
goto v_reusejp_1782_;
}
v_reusejp_1782_:
{
v_a_1697_ = v___x_1783_;
goto v___jp_1696_;
}
}
}
}
else
{
lean_object* v___x_1788_; 
lean_dec(v_private_1772_);
lean_del_object(v___x_1766_);
lean_dec(v_a_1763_);
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 0, v_server_1775_);
v___x_1788_ = v___x_1710_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v_server_1775_);
lean_ctor_set(v_reuseFailAlloc_1792_, 1, v_snd_1708_);
v___x_1788_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1787_;
}
v_reusejp_1787_:
{
lean_object* v___x_1790_; 
if (v_isShared_1706_ == 0)
{
lean_ctor_set(v___x_1705_, 1, v___x_1788_);
lean_ctor_set(v___x_1705_, 0, v___y_1774_);
v___x_1790_ = v___x_1705_;
goto v_reusejp_1789_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v___y_1774_);
lean_ctor_set(v_reuseFailAlloc_1791_, 1, v___x_1788_);
v___x_1790_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1789_;
}
v_reusejp_1789_:
{
v_a_1697_ = v___x_1790_;
goto v___jp_1696_;
}
}
}
}
v___jp_1793_:
{
if (lean_obj_tag(v_server_1771_) == 1)
{
lean_object* v_val_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; 
v_val_1795_ = lean_ctor_get(v_server_1771_, 0);
lean_inc(v_val_1795_);
lean_dec_ref_known(v_server_1771_, 1);
lean_inc(v_a_1763_);
v___x_1796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1796_, 0, v_a_1763_);
lean_ctor_set(v___x_1796_, 1, v_val_1795_);
v___x_1797_ = lean_array_push(v_fst_1707_, v___x_1796_);
v___y_1774_ = v_exported_1794_;
v_server_1775_ = v___x_1797_;
goto v___jp_1773_;
}
else
{
lean_dec(v_server_1771_);
v___y_1774_ = v_exported_1794_;
v_server_1775_ = v_fst_1707_;
goto v___jp_1773_;
}
}
}
}
}
}
}
v___jp_1696_:
{
size_t v___x_1698_; size_t v___x_1699_; 
v___x_1698_ = ((size_t)1ULL);
v___x_1699_ = lean_usize_add(v_i_1694_, v___x_1698_);
v_i_1694_ = v___x_1699_;
v_b_1695_ = v_a_1697_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg___boxed(lean_object* v_descr_1804_, lean_object* v_env_1805_, lean_object* v_as_1806_, lean_object* v_sz_1807_, lean_object* v_i_1808_, lean_object* v_b_1809_){
_start:
{
size_t v_sz_boxed_1810_; size_t v_i_boxed_1811_; lean_object* v_res_1812_; 
v_sz_boxed_1810_ = lean_unbox_usize(v_sz_1807_);
lean_dec(v_sz_1807_);
v_i_boxed_1811_ = lean_unbox_usize(v_i_1808_);
lean_dec(v_i_1808_);
v_res_1812_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(v_descr_1804_, v_env_1805_, v_as_1806_, v_sz_boxed_1810_, v_i_boxed_1811_, v_b_1809_);
lean_dec_ref(v_as_1806_);
return v_res_1812_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(lean_object* v_descr_1820_, lean_object* v_env_1821_, lean_object* v_s_1822_){
_start:
{
lean_object* v_newEntries_1823_; lean_object* v___x_1825_; uint8_t v_isShared_1826_; uint8_t v_isSharedCheck_1840_; 
v_newEntries_1823_ = lean_ctor_get(v_s_1822_, 2);
v_isSharedCheck_1840_ = !lean_is_exclusive(v_s_1822_);
if (v_isSharedCheck_1840_ == 0)
{
lean_object* v_unused_1841_; lean_object* v_unused_1842_; 
v_unused_1841_ = lean_ctor_get(v_s_1822_, 1);
lean_dec(v_unused_1841_);
v_unused_1842_ = lean_ctor_get(v_s_1822_, 0);
lean_dec(v_unused_1842_);
v___x_1825_ = v_s_1822_;
v_isShared_1826_ = v_isSharedCheck_1840_;
goto v_resetjp_1824_;
}
else
{
lean_inc(v_newEntries_1823_);
lean_dec(v_s_1822_);
v___x_1825_ = lean_box(0);
v_isShared_1826_ = v_isSharedCheck_1840_;
goto v_resetjp_1824_;
}
v_resetjp_1824_:
{
lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; size_t v_sz_1830_; size_t v___x_1831_; lean_object* v___x_1832_; lean_object* v_snd_1833_; lean_object* v_fst_1834_; lean_object* v_fst_1835_; lean_object* v_snd_1836_; lean_object* v___x_1838_; 
v___x_1827_ = lean_array_mk(v_newEntries_1823_);
v___x_1828_ = l_Array_reverse___redArg(v___x_1827_);
v___x_1829_ = ((lean_object*)(l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__2));
v_sz_1830_ = lean_array_size(v___x_1828_);
v___x_1831_ = ((size_t)0ULL);
v___x_1832_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(v_descr_1820_, v_env_1821_, v___x_1828_, v_sz_1830_, v___x_1831_, v___x_1829_);
lean_dec_ref(v___x_1828_);
v_snd_1833_ = lean_ctor_get(v___x_1832_, 1);
lean_inc(v_snd_1833_);
v_fst_1834_ = lean_ctor_get(v___x_1832_, 0);
lean_inc(v_fst_1834_);
lean_dec_ref(v___x_1832_);
v_fst_1835_ = lean_ctor_get(v_snd_1833_, 0);
lean_inc(v_fst_1835_);
v_snd_1836_ = lean_ctor_get(v_snd_1833_, 1);
lean_inc(v_snd_1836_);
lean_dec(v_snd_1833_);
if (v_isShared_1826_ == 0)
{
lean_ctor_set(v___x_1825_, 2, v_snd_1836_);
lean_ctor_set(v___x_1825_, 1, v_fst_1835_);
lean_ctor_set(v___x_1825_, 0, v_fst_1834_);
v___x_1838_ = v___x_1825_;
goto v_reusejp_1837_;
}
else
{
lean_object* v_reuseFailAlloc_1839_; 
v_reuseFailAlloc_1839_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1839_, 0, v_fst_1834_);
lean_ctor_set(v_reuseFailAlloc_1839_, 1, v_fst_1835_);
lean_ctor_set(v_reuseFailAlloc_1839_, 2, v_snd_1836_);
v___x_1838_ = v_reuseFailAlloc_1839_;
goto v_reusejp_1837_;
}
v_reusejp_1837_:
{
return v___x_1838_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_exportEntriesFn(lean_object* v_00_u03b1_1843_, lean_object* v_00_u03b2_1844_, lean_object* v_00_u03c3_1845_, lean_object* v_descr_1846_, lean_object* v_env_1847_, lean_object* v_s_1848_){
_start:
{
lean_object* v___x_1849_; 
v___x_1849_ = l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(v_descr_1846_, v_env_1847_, v_s_1848_);
return v___x_1849_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0(lean_object* v_00_u03b1_1850_, lean_object* v_00_u03b2_1851_, lean_object* v_00_u03c3_1852_, lean_object* v_descr_1853_, lean_object* v_env_1854_, lean_object* v_as_1855_, size_t v_sz_1856_, size_t v_i_1857_, lean_object* v_b_1858_){
_start:
{
lean_object* v___x_1859_; 
v___x_1859_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(v_descr_1853_, v_env_1854_, v_as_1855_, v_sz_1856_, v_i_1857_, v_b_1858_);
return v___x_1859_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___boxed(lean_object* v_00_u03b1_1860_, lean_object* v_00_u03b2_1861_, lean_object* v_00_u03c3_1862_, lean_object* v_descr_1863_, lean_object* v_env_1864_, lean_object* v_as_1865_, lean_object* v_sz_1866_, lean_object* v_i_1867_, lean_object* v_b_1868_){
_start:
{
size_t v_sz_boxed_1869_; size_t v_i_boxed_1870_; lean_object* v_res_1871_; 
v_sz_boxed_1869_ = lean_unbox_usize(v_sz_1866_);
lean_dec(v_sz_1866_);
v_i_boxed_1870_ = lean_unbox_usize(v_i_1867_);
lean_dec(v_i_1867_);
v_res_1871_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0(v_00_u03b1_1860_, v_00_u03b2_1861_, v_00_u03c3_1862_, v_descr_1863_, v_env_1864_, v_as_1865_, v_sz_boxed_1869_, v_i_boxed_1870_, v_b_1868_);
lean_dec_ref(v_as_1865_);
return v_res_1871_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4(lean_object* v_x_1872_, lean_object* v___y_1873_){
_start:
{
lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1875_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__1));
v___x_1876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1875_);
return v___x_1876_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4___boxed(lean_object* v_x_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_){
_start:
{
lean_object* v_res_1880_; 
v_res_1880_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4(v_x_1877_, v___y_1878_);
lean_dec_ref(v___y_1878_);
lean_dec_ref(v_x_1877_);
return v_res_1880_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0(lean_object* v_s_1881_, lean_object* v_x_1882_){
_start:
{
lean_inc_ref(v_s_1881_);
return v_s_1881_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0___boxed(lean_object* v_s_1883_, lean_object* v_x_1884_){
_start:
{
lean_object* v_res_1885_; 
v_res_1885_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0(v_s_1883_, v_x_1884_);
lean_dec_ref(v_x_1884_);
lean_dec_ref(v_s_1883_);
return v_res_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1(lean_object* v_x_1888_, lean_object* v_x_1889_){
_start:
{
lean_object* v___x_1890_; 
v___x_1890_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___closed__0));
return v___x_1890_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___boxed(lean_object* v_x_1891_, lean_object* v_x_1892_){
_start:
{
lean_object* v_res_1893_; 
v_res_1893_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1(v_x_1891_, v_x_1892_);
lean_dec_ref(v_x_1892_);
lean_dec_ref(v_x_1891_);
return v_res_1893_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2(lean_object* v_x_1894_){
_start:
{
lean_object* v___x_1895_; 
v___x_1895_ = lean_box(0);
return v___x_1895_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2___boxed(lean_object* v_x_1896_){
_start:
{
lean_object* v_res_1897_; 
v_res_1897_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2(v_x_1896_);
lean_dec_ref(v_x_1896_);
return v_res_1897_;
}
}
static lean_object* _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_1902_; 
v___x_1902_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_1902_;
}
}
static lean_object* _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5(void){
_start:
{
lean_object* v___f_1903_; lean_object* v___f_1904_; lean_object* v___f_1905_; lean_object* v___f_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; 
v___f_1903_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__3));
v___f_1904_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__2));
v___f_1905_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__1));
v___f_1906_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__0));
v___x_1907_ = lean_box(0);
v___x_1908_ = lean_obj_once(&l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4, &l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4_once, _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4);
v___x_1909_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1909_, 0, v___x_1908_);
lean_ctor_set(v___x_1909_, 1, v___x_1907_);
lean_ctor_set(v___x_1909_, 2, v___f_1906_);
lean_ctor_set(v___x_1909_, 3, v___f_1905_);
lean_ctor_set(v___x_1909_, 4, v___f_1904_);
lean_ctor_set(v___x_1909_, 5, v___f_1903_);
return v___x_1909_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg(lean_object* v_inst_1910_){
_start:
{
lean_object* v___f_1911_; lean_object* v___f_1912_; lean_object* v___f_1913_; lean_object* v___f_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; uint8_t v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; 
v___f_1911_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__0));
v___f_1912_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1912_, 0, v_inst_1910_);
v___f_1913_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__1));
v___f_1914_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__2));
v___x_1915_ = lean_box(0);
v___x_1916_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3);
v___x_1917_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__4));
v___x_1918_ = 0;
v___x_1919_ = lean_box(0);
v___x_1920_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5);
v___x_1921_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1921_, 0, v___x_1915_);
lean_ctor_set(v___x_1921_, 1, v___x_1916_);
lean_ctor_set(v___x_1921_, 2, v___f_1911_);
lean_ctor_set(v___x_1921_, 3, v___f_1912_);
lean_ctor_set(v___x_1921_, 4, v___f_1913_);
lean_ctor_set(v___x_1921_, 5, v___f_1913_);
lean_ctor_set(v___x_1921_, 6, v___x_1917_);
lean_ctor_set(v___x_1921_, 7, v___f_1914_);
lean_ctor_set(v___x_1921_, 8, v___x_1919_);
lean_ctor_set(v___x_1921_, 9, v___x_1920_);
lean_ctor_set_uint8(v___x_1921_, sizeof(void*)*10, v___x_1918_);
lean_ctor_set_uint8(v___x_1921_, sizeof(void*)*10 + 1, v___x_1918_);
v___x_1922_ = lean_obj_once(&l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5, &l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5_once, _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5);
v___x_1923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1923_, 0, v___x_1921_);
lean_ctor_set(v___x_1923_, 1, v___x_1922_);
return v___x_1923_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default(lean_object* v_00_u03b1_1924_, lean_object* v_00_u03b2_1925_, lean_object* v_00_u03c3_1926_, lean_object* v_inst_1927_){
_start:
{
lean_object* v___x_1928_; 
v___x_1928_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg(v_inst_1927_);
return v___x_1928_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension___redArg(lean_object* v_inst_1929_){
_start:
{
lean_object* v___x_1930_; 
v___x_1930_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg(v_inst_1929_);
return v___x_1930_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension(lean_object* v_a_1931_, lean_object* v_inst_1932_, lean_object* v_a_1933_, lean_object* v_a_1934_){
_start:
{
lean_object* v___x_1935_; 
v___x_1935_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg(v_inst_1932_);
return v___x_1935_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; 
v___x_1939_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_initFn___closed__0_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_));
v___x_1940_ = lean_st_mk_ref(v___x_1939_);
v___x_1941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1941_, 0, v___x_1940_);
return v___x_1941_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2____boxed(lean_object* v_a_1942_){
_start:
{
lean_object* v_res_1943_; 
v_res_1943_ = l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_();
return v_res_1943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0(lean_object* v_x_1944_){
_start:
{
lean_object* v___x_1945_; 
v___x_1945_ = ((lean_object*)(l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0));
return v___x_1945_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0___boxed(lean_object* v_x_1946_){
_start:
{
lean_object* v_res_1947_; 
v_res_1947_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0(v_x_1946_);
lean_dec_ref(v_x_1946_);
return v_res_1947_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1(lean_object* v_s_1951_){
_start:
{
lean_object* v_newEntries_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; 
v_newEntries_1952_ = lean_ctor_get(v_s_1951_, 2);
v___x_1953_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___closed__1));
v___x_1954_ = l_List_lengthTR___redArg(v_newEntries_1952_);
v___x_1955_ = l_Nat_reprFast(v___x_1954_);
lean_dec(v___x_1954_);
v___x_1956_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1956_, 0, v___x_1955_);
v___x_1957_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1957_, 0, v___x_1953_);
lean_ctor_set(v___x_1957_, 1, v___x_1956_);
return v___x_1957_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___boxed(lean_object* v_s_1958_){
_start:
{
lean_object* v_res_1959_; 
v_res_1959_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1(v_s_1958_);
lean_dec_ref(v_s_1958_);
return v_res_1959_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(lean_object* v_descr_1964_, lean_object* v_addImported_1965_){
_start:
{
lean_object* v_name_1967_; uint8_t v_trackGen_1968_; uint8_t v_logWrites_1969_; lean_object* v_entryDecl_x3f_1970_; lean_object* v___f_1971_; lean_object* v___f_1972_; 
v_name_1967_ = lean_ctor_get(v_descr_1964_, 0);
v_trackGen_1968_ = lean_ctor_get_uint8(v_descr_1964_, sizeof(void*)*10);
v_logWrites_1969_ = lean_ctor_get_uint8(v_descr_1964_, sizeof(void*)*10 + 1);
v_entryDecl_x3f_1970_ = lean_ctor_get(v_descr_1964_, 8);
v___f_1971_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__0));
v___f_1972_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__1));
if (v_logWrites_1969_ == 0)
{
goto v___jp_1973_;
}
else
{
if (!lean_is_scalar(v_entryDecl_x3f_1970_))
{
goto v___jp_1973_;
}
else
{
lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; 
lean_inc(v_name_1967_);
lean_dec_ref(v_addImported_1965_);
lean_dec_ref(v_descr_1964_);
v___x_2003_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__2));
v___x_2004_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1967_, v_logWrites_1969_);
v___x_2005_ = lean_string_append(v___x_2003_, v___x_2004_);
lean_dec_ref(v___x_2004_);
v___x_2006_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__3));
v___x_2007_ = lean_string_append(v___x_2005_, v___x_2006_);
v___x_2008_ = lean_mk_io_user_error(v___x_2007_);
v___x_2009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2009_, 0, v___x_2008_);
return v___x_2009_;
}
}
v___jp_1973_:
{
lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; 
lean_inc_ref_n(v_descr_1964_, 3);
v___x_1974_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_mkInitial___boxed), 5, 4);
lean_closure_set(v___x_1974_, 0, lean_box(0));
lean_closure_set(v___x_1974_, 1, lean_box(0));
lean_closure_set(v___x_1974_, 2, lean_box(0));
lean_closure_set(v___x_1974_, 3, v_descr_1964_);
v___x_1975_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addEntryFn), 6, 4);
lean_closure_set(v___x_1975_, 0, lean_box(0));
lean_closure_set(v___x_1975_, 1, lean_box(0));
lean_closure_set(v___x_1975_, 2, lean_box(0));
lean_closure_set(v___x_1975_, 3, v_descr_1964_);
v___x_1976_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_exportEntriesFn), 6, 4);
lean_closure_set(v___x_1976_, 0, lean_box(0));
lean_closure_set(v___x_1976_, 1, lean_box(0));
lean_closure_set(v___x_1976_, 2, lean_box(0));
lean_closure_set(v___x_1976_, 3, v_descr_1964_);
v___x_1977_ = lean_box(2);
v___x_1978_ = lean_box(0);
lean_inc(v_name_1967_);
v___x_1979_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_1979_, 0, v_name_1967_);
lean_ctor_set(v___x_1979_, 1, v___x_1974_);
lean_ctor_set(v___x_1979_, 2, v_addImported_1965_);
lean_ctor_set(v___x_1979_, 3, v___x_1975_);
lean_ctor_set(v___x_1979_, 4, v___x_1976_);
lean_ctor_set(v___x_1979_, 5, v___f_1972_);
lean_ctor_set(v___x_1979_, 6, v___x_1977_);
lean_ctor_set(v___x_1979_, 7, v___x_1978_);
lean_ctor_set_uint8(v___x_1979_, sizeof(void*)*8, v_trackGen_1968_);
lean_ctor_set_uint8(v___x_1979_, sizeof(void*)*8 + 1, v_logWrites_1969_);
v___x_1980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1980_, 0, v___x_1979_);
lean_ctor_set(v___x_1980_, 1, v___f_1971_);
v___x_1981_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_1980_);
if (lean_ptr_tag(v___x_1981_) == 0)
{
lean_object* v_a_1982_; lean_object* v___x_1984_; uint8_t v_isShared_1985_; uint8_t v_isSharedCheck_1994_; 
v_a_1982_ = lean_ctor_get(v___x_1981_, 0);
v_isSharedCheck_1994_ = !lean_is_exclusive(v___x_1981_);
if (v_isSharedCheck_1994_ == 0)
{
v___x_1984_ = v___x_1981_;
v_isShared_1985_ = v_isSharedCheck_1994_;
goto v_resetjp_1983_;
}
else
{
lean_inc(v_a_1982_);
lean_dec(v___x_1981_);
v___x_1984_ = lean_box(0);
v_isShared_1985_ = v_isSharedCheck_1994_;
goto v_resetjp_1983_;
}
v_resetjp_1983_:
{
lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1992_; 
v___x_1986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1986_, 0, v_descr_1964_);
lean_ctor_set(v___x_1986_, 1, v_a_1982_);
v___x_1987_ = l_Lean_scopedEnvExtensionsRef;
v___x_1988_ = lean_st_ref_take(v___x_1987_);
lean_inc_ref(v___x_1986_);
v___x_1989_ = lean_array_push(v___x_1988_, v___x_1986_);
v___x_1990_ = lean_st_ref_put(v___x_1987_, v___x_1989_);
if (v_isShared_1985_ == 0)
{
lean_ctor_set(v___x_1984_, 0, v___x_1986_);
v___x_1992_ = v___x_1984_;
goto v_reusejp_1991_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v___x_1986_);
v___x_1992_ = v_reuseFailAlloc_1993_;
goto v_reusejp_1991_;
}
v_reusejp_1991_:
{
return v___x_1992_;
}
}
}
else
{
lean_object* v_a_1995_; lean_object* v___x_1997_; uint8_t v_isShared_1998_; uint8_t v_isSharedCheck_2002_; 
lean_dec_ref(v_descr_1964_);
v_a_1995_ = lean_ctor_get(v___x_1981_, 0);
v_isSharedCheck_2002_ = !lean_is_exclusive(v___x_1981_);
if (v_isSharedCheck_2002_ == 0)
{
v___x_1997_ = v___x_1981_;
v_isShared_1998_ = v_isSharedCheck_2002_;
goto v_resetjp_1996_;
}
else
{
lean_inc(v_a_1995_);
lean_dec(v___x_1981_);
v___x_1997_ = lean_box(0);
v_isShared_1998_ = v_isSharedCheck_2002_;
goto v_resetjp_1996_;
}
v_resetjp_1996_:
{
lean_object* v___x_2000_; 
if (v_isShared_1998_ == 0)
{
v___x_2000_ = v___x_1997_;
goto v_reusejp_1999_;
}
else
{
lean_object* v_reuseFailAlloc_2001_; 
v_reuseFailAlloc_2001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2001_, 0, v_a_1995_);
v___x_2000_ = v_reuseFailAlloc_2001_;
goto v_reusejp_1999_;
}
v_reusejp_1999_:
{
return v___x_2000_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___boxed(lean_object* v_descr_2010_, lean_object* v_addImported_2011_, lean_object* v_a_2012_){
_start:
{
lean_object* v_res_2013_; 
v_res_2013_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_descr_2010_, v_addImported_2011_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe(lean_object* v_00_u03b1_2014_, lean_object* v_00_u03b2_2015_, lean_object* v_00_u03c3_2016_, lean_object* v_descr_2017_, lean_object* v_addImported_2018_){
_start:
{
lean_object* v___x_2020_; 
v___x_2020_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_descr_2017_, v_addImported_2018_);
return v___x_2020_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___boxed(lean_object* v_00_u03b1_2021_, lean_object* v_00_u03b2_2022_, lean_object* v_00_u03c3_2023_, lean_object* v_descr_2024_, lean_object* v_addImported_2025_, lean_object* v_a_2026_){
_start:
{
lean_object* v_res_2027_; 
v_res_2027_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe(v_00_u03b1_2021_, v_00_u03b2_2022_, v_00_u03c3_2023_, v_descr_2024_, v_addImported_2025_);
return v_res_2027_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___redArg(lean_object* v_descr_2028_){
_start:
{
lean_object* v___x_2030_; lean_object* v___x_2031_; 
lean_inc_ref(v_descr_2028_);
v___x_2030_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addImportedFn___boxed), 7, 4);
lean_closure_set(v___x_2030_, 0, lean_box(0));
lean_closure_set(v___x_2030_, 1, lean_box(0));
lean_closure_set(v___x_2030_, 2, lean_box(0));
lean_closure_set(v___x_2030_, 3, v_descr_2028_);
v___x_2031_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_descr_2028_, v___x_2030_);
return v___x_2031_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___redArg___boxed(lean_object* v_descr_2032_, lean_object* v_a_2033_){
_start:
{
lean_object* v_res_2034_; 
v_res_2034_ = l_Lean_registerScopedEnvExtension___redArg(v_descr_2032_);
return v_res_2034_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension(lean_object* v_00_u03b1_2035_, lean_object* v_00_u03b2_2036_, lean_object* v_00_u03c3_2037_, lean_object* v_descr_2038_){
_start:
{
lean_object* v___x_2040_; 
v___x_2040_ = l_Lean_registerScopedEnvExtension___redArg(v_descr_2038_);
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___boxed(lean_object* v_00_u03b1_2041_, lean_object* v_00_u03b2_2042_, lean_object* v_00_u03c3_2043_, lean_object* v_descr_2044_, lean_object* v_a_2045_){
_start:
{
lean_object* v_res_2046_; 
v_res_2046_ = l_Lean_registerScopedEnvExtension(v_00_u03b1_2041_, v_00_u03b2_2042_, v_00_u03c3_2043_, v_descr_2044_);
return v_res_2046_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___lam__0(lean_object* v_f_2047_, lean_object* v_ps_2048_){
_start:
{
lean_object* v_importedEntries_2049_; lean_object* v_state_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2058_; 
v_importedEntries_2049_ = lean_ctor_get(v_ps_2048_, 0);
v_state_2050_ = lean_ctor_get(v_ps_2048_, 1);
v_isSharedCheck_2058_ = !lean_is_exclusive(v_ps_2048_);
if (v_isSharedCheck_2058_ == 0)
{
v___x_2052_ = v_ps_2048_;
v_isShared_2053_ = v_isSharedCheck_2058_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_state_2050_);
lean_inc(v_importedEntries_2049_);
lean_dec(v_ps_2048_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2058_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
lean_object* v___x_2054_; lean_object* v___x_2056_; 
v___x_2054_ = lean_apply_1(v_f_2047_, v_state_2050_);
if (v_isShared_2053_ == 0)
{
lean_ctor_set(v___x_2052_, 1, v___x_2054_);
v___x_2056_ = v___x_2052_;
goto v_reusejp_2055_;
}
else
{
lean_object* v_reuseFailAlloc_2057_; 
v_reuseFailAlloc_2057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2057_, 0, v_importedEntries_2049_);
lean_ctor_set(v_reuseFailAlloc_2057_, 1, v___x_2054_);
v___x_2056_ = v_reuseFailAlloc_2057_;
goto v_reusejp_2055_;
}
v_reusejp_2055_:
{
return v___x_2056_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0(lean_object* v_as_2059_, size_t v_i_2060_, size_t v_stop_2061_, lean_object* v_b_2062_){
_start:
{
uint8_t v___x_2063_; 
v___x_2063_ = lean_usize_dec_eq(v_i_2060_, v_stop_2061_);
if (v___x_2063_ == 0)
{
lean_object* v___x_2064_; lean_object* v___x_2065_; size_t v___x_2066_; size_t v___x_2067_; 
v___x_2064_ = lean_array_uget_borrowed(v_as_2059_, v_i_2060_);
lean_inc(v___x_2064_);
v___x_2065_ = l_Lean_Environment_logDeclChange(v_b_2062_, v___x_2064_);
v___x_2066_ = ((size_t)1ULL);
v___x_2067_ = lean_usize_add(v_i_2060_, v___x_2066_);
v_i_2060_ = v___x_2067_;
v_b_2062_ = v___x_2065_;
goto _start;
}
else
{
return v_b_2062_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0___boxed(lean_object* v_as_2069_, lean_object* v_i_2070_, lean_object* v_stop_2071_, lean_object* v_b_2072_){
_start:
{
size_t v_i_boxed_2073_; size_t v_stop_boxed_2074_; lean_object* v_res_2075_; 
v_i_boxed_2073_ = lean_unbox_usize(v_i_2070_);
lean_dec(v_i_2070_);
v_stop_boxed_2074_ = lean_unbox_usize(v_stop_2071_);
lean_dec(v_stop_2071_);
v_res_2075_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0(v_as_2069_, v_i_boxed_2073_, v_stop_boxed_2074_, v_b_2072_);
lean_dec_ref(v_as_2069_);
return v_res_2075_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(lean_object* v_ext_2076_, lean_object* v_env_2077_, uint8_t v_changed_2078_, lean_object* v_f_2079_, lean_object* v_changedDecls_2080_){
_start:
{
lean_object* v___f_2081_; uint8_t v___y_2083_; lean_object* v___y_2084_; 
v___f_2081_ = lean_alloc_closure((void*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2081_, 0, v_f_2079_);
if (v_changed_2078_ == 0)
{
v___y_2083_ = v_changed_2078_;
v___y_2084_ = v_env_2077_;
goto v___jp_2082_;
}
else
{
lean_object* v_descr_2090_; uint8_t v___x_2091_; 
v_descr_2090_ = lean_ctor_get(v_ext_2076_, 0);
v___x_2091_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_2090_);
if (v___x_2091_ == 0)
{
v___y_2083_ = v___x_2091_;
v___y_2084_ = v_env_2077_;
goto v___jp_2082_;
}
else
{
uint8_t v_logWrites_2092_; 
v_logWrites_2092_ = lean_ctor_get_uint8(v_descr_2090_, sizeof(void*)*10 + 1);
if (v_logWrites_2092_ == 0)
{
v___y_2083_ = v___x_2091_;
v___y_2084_ = v_env_2077_;
goto v___jp_2082_;
}
else
{
lean_object* v___x_2093_; lean_object* v___x_2094_; uint8_t v___x_2095_; 
v___x_2093_ = lean_unsigned_to_nat(0u);
v___x_2094_ = lean_array_get_size(v_changedDecls_2080_);
v___x_2095_ = lean_nat_dec_lt(v___x_2093_, v___x_2094_);
if (v___x_2095_ == 0)
{
v___y_2083_ = v___x_2091_;
v___y_2084_ = v_env_2077_;
goto v___jp_2082_;
}
else
{
size_t v___x_2096_; size_t v___x_2097_; lean_object* v___x_2098_; 
v___x_2096_ = ((size_t)0ULL);
v___x_2097_ = lean_usize_of_nat(v___x_2094_);
v___x_2098_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0(v_changedDecls_2080_, v___x_2096_, v___x_2097_, v_env_2077_);
v___y_2083_ = v___x_2091_;
v___y_2084_ = v___x_2098_;
goto v___jp_2082_;
}
}
}
}
v___jp_2082_:
{
lean_object* v_ext_2085_; lean_object* v_toEnvExtension_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; 
v_ext_2085_ = lean_ctor_get(v_ext_2076_, 1);
lean_inc_ref(v_ext_2085_);
lean_dec_ref(v_ext_2076_);
v_toEnvExtension_2086_ = lean_ctor_get(v_ext_2085_, 0);
lean_inc_ref(v_toEnvExtension_2086_);
lean_dec_ref(v_ext_2085_);
v___x_2087_ = lean_box(1);
v___x_2088_ = lean_box(0);
v___x_2089_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2086_, v___y_2084_, v___f_2081_, v___x_2087_, v___x_2088_, v___y_2083_);
return v___x_2089_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___boxed(lean_object* v_ext_2099_, lean_object* v_env_2100_, lean_object* v_changed_2101_, lean_object* v_f_2102_, lean_object* v_changedDecls_2103_){
_start:
{
uint8_t v_changed_boxed_2104_; lean_object* v_res_2105_; 
v_changed_boxed_2104_ = lean_unbox(v_changed_2101_);
v_res_2105_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2099_, v_env_2100_, v_changed_boxed_2104_, v_f_2102_, v_changedDecls_2103_);
lean_dec_ref(v_changedDecls_2103_);
return v_res_2105_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes(lean_object* v_00_u03b1_2106_, lean_object* v_00_u03b2_2107_, lean_object* v_00_u03c3_2108_, lean_object* v_ext_2109_, lean_object* v_env_2110_, uint8_t v_changed_2111_, lean_object* v_f_2112_, lean_object* v_changedDecls_2113_){
_start:
{
lean_object* v___x_2114_; 
v___x_2114_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2109_, v_env_2110_, v_changed_2111_, v_f_2112_, v_changedDecls_2113_);
return v___x_2114_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___boxed(lean_object* v_00_u03b1_2115_, lean_object* v_00_u03b2_2116_, lean_object* v_00_u03c3_2117_, lean_object* v_ext_2118_, lean_object* v_env_2119_, lean_object* v_changed_2120_, lean_object* v_f_2121_, lean_object* v_changedDecls_2122_){
_start:
{
uint8_t v_changed_boxed_2123_; lean_object* v_res_2124_; 
v_changed_boxed_2123_ = lean_unbox(v_changed_2120_);
v_res_2124_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes(v_00_u03b1_2115_, v_00_u03b2_2116_, v_00_u03c3_2117_, v_ext_2118_, v_env_2119_, v_changed_boxed_2123_, v_f_2121_, v_changedDecls_2122_);
lean_dec_ref(v_changedDecls_2122_);
return v_res_2124_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0(uint8_t v___x_2125_, lean_object* v_s_2126_){
_start:
{
lean_object* v_stateStack_2127_; 
v_stateStack_2127_ = lean_ctor_get(v_s_2126_, 0);
if (!lean_is_scalar(v_stateStack_2127_))
{
lean_object* v_head_2128_; lean_object* v_scopedEntries_2129_; lean_object* v_newEntries_2130_; lean_object* v___x_2132_; uint8_t v_isShared_2133_; uint8_t v_isSharedCheck_2150_; 
lean_inc_ref(v_stateStack_2127_);
v_head_2128_ = lean_ctor_get(v_stateStack_2127_, 0);
lean_inc(v_head_2128_);
v_scopedEntries_2129_ = lean_ctor_get(v_s_2126_, 1);
v_newEntries_2130_ = lean_ctor_get(v_s_2126_, 2);
v_isSharedCheck_2150_ = !lean_is_exclusive(v_s_2126_);
if (v_isSharedCheck_2150_ == 0)
{
lean_object* v_unused_2151_; 
v_unused_2151_ = lean_ctor_get(v_s_2126_, 0);
lean_dec(v_unused_2151_);
v___x_2132_ = v_s_2126_;
v_isShared_2133_ = v_isSharedCheck_2150_;
goto v_resetjp_2131_;
}
else
{
lean_inc(v_newEntries_2130_);
lean_inc(v_scopedEntries_2129_);
lean_dec(v_s_2126_);
v___x_2132_ = lean_box(0);
v_isShared_2133_ = v_isSharedCheck_2150_;
goto v_resetjp_2131_;
}
v_resetjp_2131_:
{
lean_object* v_state_2134_; lean_object* v_activeScopes_2135_; lean_object* v___x_2137_; uint8_t v_isShared_2138_; uint8_t v_isSharedCheck_2148_; 
v_state_2134_ = lean_ctor_get(v_head_2128_, 0);
v_activeScopes_2135_ = lean_ctor_get(v_head_2128_, 1);
v_isSharedCheck_2148_ = !lean_is_exclusive(v_head_2128_);
if (v_isSharedCheck_2148_ == 0)
{
lean_object* v_unused_2149_; 
v_unused_2149_ = lean_ctor_get(v_head_2128_, 2);
lean_dec(v_unused_2149_);
v___x_2137_ = v_head_2128_;
v_isShared_2138_ = v_isSharedCheck_2148_;
goto v_resetjp_2136_;
}
else
{
lean_inc(v_activeScopes_2135_);
lean_inc(v_state_2134_);
lean_dec(v_head_2128_);
v___x_2137_ = lean_box(0);
v_isShared_2138_ = v_isSharedCheck_2148_;
goto v_resetjp_2136_;
}
v_resetjp_2136_:
{
uint8_t v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2142_; 
v___x_2139_ = 1;
v___x_2140_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
if (v_isShared_2138_ == 0)
{
lean_ctor_set(v___x_2137_, 2, v___x_2140_);
v___x_2142_ = v___x_2137_;
goto v_reusejp_2141_;
}
else
{
lean_object* v_reuseFailAlloc_2147_; 
v_reuseFailAlloc_2147_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2147_, 0, v_state_2134_);
lean_ctor_set(v_reuseFailAlloc_2147_, 1, v_activeScopes_2135_);
lean_ctor_set(v_reuseFailAlloc_2147_, 2, v___x_2140_);
v___x_2142_ = v_reuseFailAlloc_2147_;
goto v_reusejp_2141_;
}
v_reusejp_2141_:
{
lean_object* v___x_2143_; lean_object* v___x_2145_; 
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*3, v___x_2139_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*3 + 1, v___x_2125_);
v___x_2143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2143_, 0, v___x_2142_);
lean_ctor_set(v___x_2143_, 1, v_stateStack_2127_);
if (v_isShared_2133_ == 0)
{
lean_ctor_set(v___x_2132_, 0, v___x_2143_);
v___x_2145_ = v___x_2132_;
goto v_reusejp_2144_;
}
else
{
lean_object* v_reuseFailAlloc_2146_; 
v_reuseFailAlloc_2146_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2146_, 0, v___x_2143_);
lean_ctor_set(v_reuseFailAlloc_2146_, 1, v_scopedEntries_2129_);
lean_ctor_set(v_reuseFailAlloc_2146_, 2, v_newEntries_2130_);
v___x_2145_ = v_reuseFailAlloc_2146_;
goto v_reusejp_2144_;
}
v_reusejp_2144_:
{
return v___x_2145_;
}
}
}
}
}
else
{
return v_s_2126_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0___boxed(lean_object* v___x_2152_, lean_object* v_s_2153_){
_start:
{
uint8_t v___x_59__boxed_2154_; lean_object* v_res_2155_; 
v___x_59__boxed_2154_ = lean_unbox(v___x_2152_);
v_res_2155_ = l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0(v___x_59__boxed_2154_, v_s_2153_);
return v_res_2155_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg(lean_object* v_ext_2159_, lean_object* v_env_2160_){
_start:
{
uint8_t v___x_2161_; lean_object* v___f_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; 
v___x_2161_ = 0;
v___f_2162_ = ((lean_object*)(l_Lean_ScopedEnvExtension_pushScope___redArg___closed__0));
v___x_2163_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_2164_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2159_, v_env_2160_, v___x_2161_, v___f_2162_, v___x_2163_);
return v___x_2164_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope(lean_object* v_00_u03b1_2165_, lean_object* v_00_u03b2_2166_, lean_object* v_00_u03c3_2167_, lean_object* v_ext_2168_, lean_object* v_env_2169_){
_start:
{
lean_object* v___x_2170_; 
v___x_2170_ = l_Lean_ScopedEnvExtension_pushScope___redArg(v_ext_2168_, v_env_2169_);
return v___x_2170_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope___redArg___lam__0(lean_object* v_tail_2171_, lean_object* v_s_2172_){
_start:
{
lean_object* v_scopedEntries_2173_; lean_object* v_newEntries_2174_; lean_object* v___x_2176_; uint8_t v_isShared_2177_; uint8_t v_isSharedCheck_2181_; 
v_scopedEntries_2173_ = lean_ctor_get(v_s_2172_, 1);
v_newEntries_2174_ = lean_ctor_get(v_s_2172_, 2);
v_isSharedCheck_2181_ = !lean_is_exclusive(v_s_2172_);
if (v_isSharedCheck_2181_ == 0)
{
lean_object* v_unused_2182_; 
v_unused_2182_ = lean_ctor_get(v_s_2172_, 0);
lean_dec(v_unused_2182_);
v___x_2176_ = v_s_2172_;
v_isShared_2177_ = v_isSharedCheck_2181_;
goto v_resetjp_2175_;
}
else
{
lean_inc(v_newEntries_2174_);
lean_inc(v_scopedEntries_2173_);
lean_dec(v_s_2172_);
v___x_2176_ = lean_box(0);
v_isShared_2177_ = v_isSharedCheck_2181_;
goto v_resetjp_2175_;
}
v_resetjp_2175_:
{
lean_object* v___x_2179_; 
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 0, v_tail_2171_);
v___x_2179_ = v___x_2176_;
goto v_reusejp_2178_;
}
else
{
lean_object* v_reuseFailAlloc_2180_; 
v_reuseFailAlloc_2180_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2180_, 0, v_tail_2171_);
lean_ctor_set(v_reuseFailAlloc_2180_, 1, v_scopedEntries_2173_);
lean_ctor_set(v_reuseFailAlloc_2180_, 2, v_newEntries_2174_);
v___x_2179_ = v_reuseFailAlloc_2180_;
goto v_reusejp_2178_;
}
v_reusejp_2178_:
{
return v___x_2179_;
}
}
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0(void){
_start:
{
lean_object* v___x_2183_; lean_object* v___x_2184_; 
v___x_2183_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0);
v___x_2184_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2183_);
return v___x_2184_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope___redArg(lean_object* v_ext_2185_, lean_object* v_env_2186_){
_start:
{
lean_object* v_ext_2187_; lean_object* v_toEnvExtension_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; uint8_t v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v_state_2194_; lean_object* v_stateStack_2195_; 
v_ext_2187_ = lean_ctor_get(v_ext_2185_, 1);
v_toEnvExtension_2188_ = lean_ctor_get(v_ext_2187_, 0);
v___x_2189_ = lean_box(1);
v___x_2190_ = lean_box(0);
v___x_2191_ = 0;
v___x_2192_ = lean_obj_once(&l_Lean_ScopedEnvExtension_popScope___redArg___closed__0, &l_Lean_ScopedEnvExtension_popScope___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0);
v___x_2193_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2192_, v_toEnvExtension_2188_, v_env_2186_, v___x_2189_, v___x_2190_, v___x_2191_);
v_state_2194_ = lean_ctor_get(v___x_2193_, 1);
lean_inc(v_state_2194_);
lean_dec(v___x_2193_);
v_stateStack_2195_ = lean_ctor_get(v_state_2194_, 0);
lean_inc(v_stateStack_2195_);
lean_dec(v_state_2194_);
if (lean_obj_tag(v_stateStack_2195_) == 1)
{
lean_object* v_tail_2196_; 
v_tail_2196_ = lean_ctor_get(v_stateStack_2195_, 1);
lean_inc(v_tail_2196_);
if (lean_obj_tag(v_tail_2196_) == 1)
{
lean_object* v_head_2197_; uint8_t v_scopeChanged_2198_; lean_object* v_scopeChangedDecls_2199_; lean_object* v___f_2200_; lean_object* v___x_2201_; 
v_head_2197_ = lean_ctor_get(v_stateStack_2195_, 0);
lean_inc(v_head_2197_);
lean_dec_ref_known(v_stateStack_2195_, 2);
v_scopeChanged_2198_ = lean_ctor_get_uint8(v_head_2197_, sizeof(void*)*3 + 1);
v_scopeChangedDecls_2199_ = lean_ctor_get(v_head_2197_, 2);
lean_inc_ref(v_scopeChangedDecls_2199_);
lean_dec(v_head_2197_);
v___f_2200_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_popScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2200_, 0, v_tail_2196_);
v___x_2201_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2185_, v_env_2186_, v_scopeChanged_2198_, v___f_2200_, v_scopeChangedDecls_2199_);
lean_dec_ref(v_scopeChangedDecls_2199_);
return v___x_2201_;
}
else
{
lean_dec_ref_known(v_stateStack_2195_, 2);
lean_dec(v_tail_2196_);
lean_dec_ref(v_ext_2185_);
return v_env_2186_;
}
}
else
{
lean_dec(v_stateStack_2195_);
lean_dec_ref(v_ext_2185_);
return v_env_2186_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope(lean_object* v_00_u03b1_2202_, lean_object* v_00_u03b2_2203_, lean_object* v_00_u03c3_2204_, lean_object* v_ext_2205_, lean_object* v_env_2206_){
_start:
{
lean_object* v___x_2207_; 
v___x_2207_ = l_Lean_ScopedEnvExtension_popScope___redArg(v_ext_2205_, v_env_2206_);
return v___x_2207_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(lean_object* v_a_2208_, lean_object* v_a_2209_){
_start:
{
lean_object* v_zero_2210_; uint8_t v_isZero_2211_; 
v_zero_2210_ = lean_unsigned_to_nat(0u);
v_isZero_2211_ = lean_nat_dec_eq(v_a_2208_, v_zero_2210_);
if (v_isZero_2211_ == 1)
{
return v_a_2209_;
}
else
{
if (!lean_is_scalar(v_a_2209_))
{
lean_object* v_head_2212_; lean_object* v_tail_2213_; lean_object* v___x_2215_; uint8_t v_isShared_2216_; uint8_t v_isSharedCheck_2234_; 
v_head_2212_ = lean_ctor_get(v_a_2209_, 0);
v_tail_2213_ = lean_ctor_get(v_a_2209_, 1);
v_isSharedCheck_2234_ = !lean_is_exclusive(v_a_2209_);
if (v_isSharedCheck_2234_ == 0)
{
v___x_2215_ = v_a_2209_;
v_isShared_2216_ = v_isSharedCheck_2234_;
goto v_resetjp_2214_;
}
else
{
lean_inc(v_tail_2213_);
lean_inc(v_head_2212_);
lean_dec(v_a_2209_);
v___x_2215_ = lean_box(0);
v_isShared_2216_ = v_isSharedCheck_2234_;
goto v_resetjp_2214_;
}
v_resetjp_2214_:
{
lean_object* v_state_2217_; lean_object* v_activeScopes_2218_; uint8_t v_scopeChanged_2219_; lean_object* v_scopeChangedDecls_2220_; lean_object* v___x_2222_; uint8_t v_isShared_2223_; uint8_t v_isSharedCheck_2233_; 
v_state_2217_ = lean_ctor_get(v_head_2212_, 0);
v_activeScopes_2218_ = lean_ctor_get(v_head_2212_, 1);
v_scopeChanged_2219_ = lean_ctor_get_uint8(v_head_2212_, sizeof(void*)*3 + 1);
v_scopeChangedDecls_2220_ = lean_ctor_get(v_head_2212_, 2);
v_isSharedCheck_2233_ = !lean_is_exclusive(v_head_2212_);
if (v_isSharedCheck_2233_ == 0)
{
v___x_2222_ = v_head_2212_;
v_isShared_2223_ = v_isSharedCheck_2233_;
goto v_resetjp_2221_;
}
else
{
lean_inc(v_scopeChangedDecls_2220_);
lean_inc(v_activeScopes_2218_);
lean_inc(v_state_2217_);
lean_dec(v_head_2212_);
v___x_2222_ = lean_box(0);
v_isShared_2223_ = v_isSharedCheck_2233_;
goto v_resetjp_2221_;
}
v_resetjp_2221_:
{
lean_object* v_one_2224_; lean_object* v_n_2225_; lean_object* v___x_2227_; 
v_one_2224_ = lean_unsigned_to_nat(1u);
v_n_2225_ = lean_nat_sub(v_a_2208_, v_one_2224_);
if (v_isShared_2223_ == 0)
{
v___x_2227_ = v___x_2222_;
goto v_reusejp_2226_;
}
else
{
lean_object* v_reuseFailAlloc_2232_; 
v_reuseFailAlloc_2232_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2232_, 0, v_state_2217_);
lean_ctor_set(v_reuseFailAlloc_2232_, 1, v_activeScopes_2218_);
lean_ctor_set(v_reuseFailAlloc_2232_, 2, v_scopeChangedDecls_2220_);
lean_ctor_set_uint8(v_reuseFailAlloc_2232_, sizeof(void*)*3 + 1, v_scopeChanged_2219_);
v___x_2227_ = v_reuseFailAlloc_2232_;
goto v_reusejp_2226_;
}
v_reusejp_2226_:
{
lean_object* v___x_2228_; lean_object* v___x_2230_; 
lean_ctor_set_uint8(v___x_2227_, sizeof(void*)*3, v_isZero_2211_);
v___x_2228_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_n_2225_, v_tail_2213_);
lean_dec(v_n_2225_);
if (v_isShared_2216_ == 0)
{
lean_ctor_set(v___x_2215_, 1, v___x_2228_);
lean_ctor_set(v___x_2215_, 0, v___x_2227_);
v___x_2230_ = v___x_2215_;
goto v_reusejp_2229_;
}
else
{
lean_object* v_reuseFailAlloc_2231_; 
v_reuseFailAlloc_2231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2231_, 0, v___x_2227_);
lean_ctor_set(v_reuseFailAlloc_2231_, 1, v___x_2228_);
v___x_2230_ = v_reuseFailAlloc_2231_;
goto v_reusejp_2229_;
}
v_reusejp_2229_:
{
return v___x_2230_;
}
}
}
}
}
else
{
return v_a_2209_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg___boxed(lean_object* v_a_2235_, lean_object* v_a_2236_){
_start:
{
lean_object* v_res_2237_; 
v_res_2237_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_a_2235_, v_a_2236_);
lean_dec(v_a_2235_);
return v_res_2237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go(lean_object* v_00_u03c3_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_){
_start:
{
lean_object* v___x_2241_; 
v___x_2241_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_a_2239_, v_a_2240_);
return v___x_2241_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___boxed(lean_object* v_00_u03c3_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_){
_start:
{
lean_object* v_res_2245_; 
v_res_2245_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go(v_00_u03c3_2242_, v_a_2243_, v_a_2244_);
lean_dec(v_a_2243_);
return v_res_2245_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0(lean_object* v_depth_2246_, lean_object* v_s_2247_){
_start:
{
lean_object* v_stateStack_2248_; lean_object* v_scopedEntries_2249_; lean_object* v_newEntries_2250_; lean_object* v___x_2252_; uint8_t v_isShared_2253_; uint8_t v_isSharedCheck_2258_; 
v_stateStack_2248_ = lean_ctor_get(v_s_2247_, 0);
v_scopedEntries_2249_ = lean_ctor_get(v_s_2247_, 1);
v_newEntries_2250_ = lean_ctor_get(v_s_2247_, 2);
v_isSharedCheck_2258_ = !lean_is_exclusive(v_s_2247_);
if (v_isSharedCheck_2258_ == 0)
{
v___x_2252_ = v_s_2247_;
v_isShared_2253_ = v_isSharedCheck_2258_;
goto v_resetjp_2251_;
}
else
{
lean_inc(v_newEntries_2250_);
lean_inc(v_scopedEntries_2249_);
lean_inc(v_stateStack_2248_);
lean_dec(v_s_2247_);
v___x_2252_ = lean_box(0);
v_isShared_2253_ = v_isSharedCheck_2258_;
goto v_resetjp_2251_;
}
v_resetjp_2251_:
{
lean_object* v___x_2254_; lean_object* v___x_2256_; 
v___x_2254_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_depth_2246_, v_stateStack_2248_);
if (v_isShared_2253_ == 0)
{
lean_ctor_set(v___x_2252_, 0, v___x_2254_);
v___x_2256_ = v___x_2252_;
goto v_reusejp_2255_;
}
else
{
lean_object* v_reuseFailAlloc_2257_; 
v_reuseFailAlloc_2257_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2257_, 0, v___x_2254_);
lean_ctor_set(v_reuseFailAlloc_2257_, 1, v_scopedEntries_2249_);
lean_ctor_set(v_reuseFailAlloc_2257_, 2, v_newEntries_2250_);
v___x_2256_ = v_reuseFailAlloc_2257_;
goto v_reusejp_2255_;
}
v_reusejp_2255_:
{
return v___x_2256_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0___boxed(lean_object* v_depth_2259_, lean_object* v_s_2260_){
_start:
{
lean_object* v_res_2261_; 
v_res_2261_ = l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0(v_depth_2259_, v_s_2260_);
lean_dec(v_depth_2259_);
return v_res_2261_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(lean_object* v_ext_2262_, lean_object* v_env_2263_, lean_object* v_depth_2264_){
_start:
{
lean_object* v___f_2265_; uint8_t v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; 
v___f_2265_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2265_, 0, v_depth_2264_);
v___x_2266_ = 0;
v___x_2267_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_2268_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2262_, v_env_2263_, v___x_2266_, v___f_2265_, v___x_2267_);
return v___x_2268_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal(lean_object* v_00_u03b1_2269_, lean_object* v_00_u03b2_2270_, lean_object* v_00_u03c3_2271_, lean_object* v_ext_2272_, lean_object* v_env_2273_, lean_object* v_depth_2274_){
_start:
{
lean_object* v___x_2275_; 
v___x_2275_ = l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(v_ext_2272_, v_env_2273_, v_depth_2274_);
return v___x_2275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg(lean_object* v_ext_2278_, lean_object* v_b_2279_){
_start:
{
lean_object* v_descr_2280_; lean_object* v_entryDecl_x3f_2281_; 
v_descr_2280_ = lean_ctor_get(v_ext_2278_, 0);
lean_inc_ref(v_descr_2280_);
lean_dec_ref(v_ext_2278_);
v_entryDecl_x3f_2281_ = lean_ctor_get(v_descr_2280_, 8);
lean_inc(v_entryDecl_x3f_2281_);
lean_dec_ref(v_descr_2280_);
if (lean_obj_tag(v_entryDecl_x3f_2281_) == 1)
{
lean_object* v_val_2282_; lean_object* v___x_2284_; uint8_t v_isShared_2285_; uint8_t v_isSharedCheck_2290_; 
v_val_2282_ = lean_ctor_get(v_entryDecl_x3f_2281_, 0);
v_isSharedCheck_2290_ = !lean_is_exclusive(v_entryDecl_x3f_2281_);
if (v_isSharedCheck_2290_ == 0)
{
v___x_2284_ = v_entryDecl_x3f_2281_;
v_isShared_2285_ = v_isSharedCheck_2290_;
goto v_resetjp_2283_;
}
else
{
lean_inc(v_val_2282_);
lean_dec(v_entryDecl_x3f_2281_);
v___x_2284_ = lean_box(0);
v_isShared_2285_ = v_isSharedCheck_2290_;
goto v_resetjp_2283_;
}
v_resetjp_2283_:
{
lean_object* v___x_2286_; lean_object* v___x_2288_; 
v___x_2286_ = lean_apply_1(v_val_2282_, v_b_2279_);
if (v_isShared_2285_ == 0)
{
lean_ctor_set(v___x_2284_, 0, v___x_2286_);
v___x_2288_ = v___x_2284_;
goto v_reusejp_2287_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v___x_2286_);
v___x_2288_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2287_;
}
v_reusejp_2287_:
{
return v___x_2288_;
}
}
}
else
{
lean_object* v___x_2291_; 
lean_dec(v_entryDecl_x3f_2281_);
lean_dec(v_b_2279_);
v___x_2291_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg___closed__0));
return v___x_2291_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog(lean_object* v_00_u03b1_2292_, lean_object* v_00_u03b2_2293_, lean_object* v_00_u03c3_2294_, lean_object* v_ext_2295_, lean_object* v_b_2296_){
_start:
{
lean_object* v_descr_2297_; lean_object* v_entryDecl_x3f_2298_; 
v_descr_2297_ = lean_ctor_get(v_ext_2295_, 0);
lean_inc_ref(v_descr_2297_);
lean_dec_ref(v_ext_2295_);
v_entryDecl_x3f_2298_ = lean_ctor_get(v_descr_2297_, 8);
lean_inc(v_entryDecl_x3f_2298_);
lean_dec_ref(v_descr_2297_);
if (lean_obj_tag(v_entryDecl_x3f_2298_) == 1)
{
lean_object* v_val_2299_; lean_object* v___x_2301_; uint8_t v_isShared_2302_; uint8_t v_isSharedCheck_2307_; 
v_val_2299_ = lean_ctor_get(v_entryDecl_x3f_2298_, 0);
v_isSharedCheck_2307_ = !lean_is_exclusive(v_entryDecl_x3f_2298_);
if (v_isSharedCheck_2307_ == 0)
{
v___x_2301_ = v_entryDecl_x3f_2298_;
v_isShared_2302_ = v_isSharedCheck_2307_;
goto v_resetjp_2300_;
}
else
{
lean_inc(v_val_2299_);
lean_dec(v_entryDecl_x3f_2298_);
v___x_2301_ = lean_box(0);
v_isShared_2302_ = v_isSharedCheck_2307_;
goto v_resetjp_2300_;
}
v_resetjp_2300_:
{
lean_object* v___x_2303_; lean_object* v___x_2305_; 
v___x_2303_ = lean_apply_1(v_val_2299_, v_b_2296_);
if (v_isShared_2302_ == 0)
{
lean_ctor_set(v___x_2301_, 0, v___x_2303_);
v___x_2305_ = v___x_2301_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v___x_2303_);
v___x_2305_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
return v___x_2305_;
}
}
}
else
{
lean_object* v___x_2308_; 
lean_dec(v_entryDecl_x3f_2298_);
lean_dec(v_b_2296_);
v___x_2308_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg___closed__0));
return v___x_2308_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry___redArg___lam__0(lean_object* v_addEntryFn_2309_, lean_object* v___x_2310_, lean_object* v_s_2311_){
_start:
{
lean_object* v_importedEntries_2312_; lean_object* v_state_2313_; lean_object* v___x_2315_; uint8_t v_isShared_2316_; uint8_t v_isSharedCheck_2321_; 
v_importedEntries_2312_ = lean_ctor_get(v_s_2311_, 0);
v_state_2313_ = lean_ctor_get(v_s_2311_, 1);
v_isSharedCheck_2321_ = !lean_is_exclusive(v_s_2311_);
if (v_isSharedCheck_2321_ == 0)
{
v___x_2315_ = v_s_2311_;
v_isShared_2316_ = v_isSharedCheck_2321_;
goto v_resetjp_2314_;
}
else
{
lean_inc(v_state_2313_);
lean_inc(v_importedEntries_2312_);
lean_dec(v_s_2311_);
v___x_2315_ = lean_box(0);
v_isShared_2316_ = v_isSharedCheck_2321_;
goto v_resetjp_2314_;
}
v_resetjp_2314_:
{
lean_object* v_state_2317_; lean_object* v___x_2319_; 
v_state_2317_ = lean_apply_2(v_addEntryFn_2309_, v_state_2313_, v___x_2310_);
if (v_isShared_2316_ == 0)
{
lean_ctor_set(v___x_2315_, 1, v_state_2317_);
v___x_2319_ = v___x_2315_;
goto v_reusejp_2318_;
}
else
{
lean_object* v_reuseFailAlloc_2320_; 
v_reuseFailAlloc_2320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2320_, 0, v_importedEntries_2312_);
lean_ctor_set(v_reuseFailAlloc_2320_, 1, v_state_2317_);
v___x_2319_ = v_reuseFailAlloc_2320_;
goto v_reusejp_2318_;
}
v_reusejp_2318_:
{
return v___x_2319_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry___redArg(lean_object* v_ext_2322_, lean_object* v_env_2323_, lean_object* v_b_2324_){
_start:
{
lean_object* v_ext_2325_; lean_object* v_toEnvExtension_2326_; lean_object* v_descr_2327_; lean_object* v_addEntryFn_2328_; lean_object* v_asyncMode_2329_; uint8_t v_logWrites_2330_; lean_object* v_entryDecl_x3f_2331_; lean_object* v___x_2332_; lean_object* v___f_2333_; lean_object* v___x_2334_; lean_object* v_declName_2336_; 
v_ext_2325_ = lean_ctor_get(v_ext_2322_, 1);
lean_inc_ref(v_ext_2325_);
v_toEnvExtension_2326_ = lean_ctor_get(v_ext_2325_, 0);
lean_inc_ref(v_toEnvExtension_2326_);
v_descr_2327_ = lean_ctor_get(v_ext_2322_, 0);
lean_inc_ref(v_descr_2327_);
lean_dec_ref(v_ext_2322_);
v_addEntryFn_2328_ = lean_ctor_get(v_ext_2325_, 3);
lean_inc(v_addEntryFn_2328_);
lean_dec_ref(v_ext_2325_);
v_asyncMode_2329_ = lean_ctor_get(v_toEnvExtension_2326_, 2);
lean_inc(v_asyncMode_2329_);
v_logWrites_2330_ = lean_ctor_get_uint8(v_toEnvExtension_2326_, sizeof(void*)*6);
v_entryDecl_x3f_2331_ = lean_ctor_get(v_descr_2327_, 8);
lean_inc(v_entryDecl_x3f_2331_);
lean_dec_ref(v_descr_2327_);
lean_inc(v_b_2324_);
v___x_2332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2332_, 0, v_b_2324_);
v___f_2333_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addEntry___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2333_, 0, v_addEntryFn_2328_);
lean_closure_set(v___f_2333_, 1, v___x_2332_);
v___x_2334_ = lean_box(0);
if (lean_obj_tag(v_entryDecl_x3f_2331_) == 1)
{
lean_object* v_val_2341_; lean_object* v___x_2342_; 
v_val_2341_ = lean_ctor_get(v_entryDecl_x3f_2331_, 0);
lean_inc(v_val_2341_);
lean_dec_ref_known(v_entryDecl_x3f_2331_, 1);
v___x_2342_ = lean_apply_1(v_val_2341_, v_b_2324_);
v_declName_2336_ = v___x_2342_;
goto v___jp_2335_;
}
else
{
lean_dec(v_entryDecl_x3f_2331_);
lean_dec(v_b_2324_);
v_declName_2336_ = v___x_2334_;
goto v___jp_2335_;
}
v___jp_2335_:
{
uint8_t v___x_2337_; 
v___x_2337_ = 1;
if (v_logWrites_2330_ == 0)
{
lean_object* v___x_2338_; 
lean_dec(v_declName_2336_);
v___x_2338_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2326_, v_env_2323_, v___f_2333_, v_asyncMode_2329_, v___x_2334_, v___x_2337_);
lean_dec(v_asyncMode_2329_);
return v___x_2338_;
}
else
{
lean_object* v___x_2339_; lean_object* v___x_2340_; 
v___x_2339_ = l_Lean_Environment_logDeclChange(v_env_2323_, v_declName_2336_);
v___x_2340_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2326_, v___x_2339_, v___f_2333_, v_asyncMode_2329_, v___x_2334_, v___x_2337_);
lean_dec(v_asyncMode_2329_);
return v___x_2340_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry(lean_object* v_00_u03b1_2343_, lean_object* v_00_u03b2_2344_, lean_object* v_00_u03c3_2345_, lean_object* v_ext_2346_, lean_object* v_env_2347_, lean_object* v_b_2348_){
_start:
{
lean_object* v___x_2349_; 
v___x_2349_ = l_Lean_ScopedEnvExtension_addEntry___redArg(v_ext_2346_, v_env_2347_, v_b_2348_);
return v___x_2349_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addScopedEntry___redArg(lean_object* v_ext_2350_, lean_object* v_env_2351_, lean_object* v_namespaceName_2352_, lean_object* v_b_2353_){
_start:
{
lean_object* v_ext_2354_; lean_object* v_toEnvExtension_2355_; lean_object* v_descr_2356_; lean_object* v___x_2358_; uint8_t v_isShared_2359_; uint8_t v_isSharedCheck_2377_; 
v_ext_2354_ = lean_ctor_get(v_ext_2350_, 1);
lean_inc_ref(v_ext_2354_);
v_toEnvExtension_2355_ = lean_ctor_get(v_ext_2354_, 0);
lean_inc_ref(v_toEnvExtension_2355_);
v_descr_2356_ = lean_ctor_get(v_ext_2350_, 0);
v_isSharedCheck_2377_ = !lean_is_exclusive(v_ext_2350_);
if (v_isSharedCheck_2377_ == 0)
{
lean_object* v_unused_2378_; 
v_unused_2378_ = lean_ctor_get(v_ext_2350_, 1);
lean_dec(v_unused_2378_);
v___x_2358_ = v_ext_2350_;
v_isShared_2359_ = v_isSharedCheck_2377_;
goto v_resetjp_2357_;
}
else
{
lean_inc(v_descr_2356_);
lean_dec(v_ext_2350_);
v___x_2358_ = lean_box(0);
v_isShared_2359_ = v_isSharedCheck_2377_;
goto v_resetjp_2357_;
}
v_resetjp_2357_:
{
lean_object* v_addEntryFn_2360_; lean_object* v_asyncMode_2361_; uint8_t v_logWrites_2362_; lean_object* v_entryDecl_x3f_2363_; lean_object* v___x_2365_; 
v_addEntryFn_2360_ = lean_ctor_get(v_ext_2354_, 3);
lean_inc(v_addEntryFn_2360_);
lean_dec_ref(v_ext_2354_);
v_asyncMode_2361_ = lean_ctor_get(v_toEnvExtension_2355_, 2);
lean_inc(v_asyncMode_2361_);
v_logWrites_2362_ = lean_ctor_get_uint8(v_toEnvExtension_2355_, sizeof(void*)*6);
v_entryDecl_x3f_2363_ = lean_ctor_get(v_descr_2356_, 8);
lean_inc(v_entryDecl_x3f_2363_);
lean_dec_ref(v_descr_2356_);
lean_inc(v_b_2353_);
if (v_isShared_2359_ == 0)
{
lean_ctor_set_tag(v___x_2358_, 1);
lean_ctor_set(v___x_2358_, 1, v_b_2353_);
lean_ctor_set(v___x_2358_, 0, v_namespaceName_2352_);
v___x_2365_ = v___x_2358_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2376_; 
v_reuseFailAlloc_2376_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2376_, 0, v_namespaceName_2352_);
lean_ctor_set(v_reuseFailAlloc_2376_, 1, v_b_2353_);
v___x_2365_ = v_reuseFailAlloc_2376_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
lean_object* v___f_2366_; lean_object* v___x_2367_; lean_object* v_declName_2369_; 
v___f_2366_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addEntry___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2366_, 0, v_addEntryFn_2360_);
lean_closure_set(v___f_2366_, 1, v___x_2365_);
v___x_2367_ = lean_box(0);
if (lean_obj_tag(v_entryDecl_x3f_2363_) == 1)
{
lean_object* v_val_2374_; lean_object* v___x_2375_; 
v_val_2374_ = lean_ctor_get(v_entryDecl_x3f_2363_, 0);
lean_inc(v_val_2374_);
lean_dec_ref_known(v_entryDecl_x3f_2363_, 1);
v___x_2375_ = lean_apply_1(v_val_2374_, v_b_2353_);
v_declName_2369_ = v___x_2375_;
goto v___jp_2368_;
}
else
{
lean_dec(v_entryDecl_x3f_2363_);
lean_dec(v_b_2353_);
v_declName_2369_ = v___x_2367_;
goto v___jp_2368_;
}
v___jp_2368_:
{
uint8_t v___x_2370_; 
v___x_2370_ = 1;
if (v_logWrites_2362_ == 0)
{
lean_object* v___x_2371_; 
lean_dec(v_declName_2369_);
v___x_2371_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2355_, v_env_2351_, v___f_2366_, v_asyncMode_2361_, v___x_2367_, v___x_2370_);
lean_dec(v_asyncMode_2361_);
return v___x_2371_;
}
else
{
lean_object* v___x_2372_; lean_object* v___x_2373_; 
v___x_2372_ = l_Lean_Environment_logDeclChange(v_env_2351_, v_declName_2369_);
v___x_2373_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2355_, v___x_2372_, v___f_2366_, v_asyncMode_2361_, v___x_2367_, v___x_2370_);
lean_dec(v_asyncMode_2361_);
return v___x_2373_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addScopedEntry(lean_object* v_00_u03b1_2379_, lean_object* v_00_u03b2_2380_, lean_object* v_00_u03c3_2381_, lean_object* v_ext_2382_, lean_object* v_env_2383_, lean_object* v_namespaceName_2384_, lean_object* v_b_2385_){
_start:
{
lean_object* v___x_2386_; 
v___x_2386_ = l_Lean_ScopedEnvExtension_addScopedEntry___redArg(v_ext_2382_, v_env_2383_, v_namespaceName_2384_, v_b_2385_);
return v___x_2386_;
}
}
LEAN_EXPORT lean_object* l_Lean_stateStackModify___redArg___lam__0(lean_object* v_descr_2387_, lean_object* v_b_2388_, lean_object* v_x_2389_){
_start:
{
lean_object* v_addEntry_2390_; lean_object* v___x_2391_; 
v_addEntry_2390_ = lean_ctor_get(v_descr_2387_, 4);
lean_inc(v_addEntry_2390_);
lean_dec_ref(v_descr_2387_);
v___x_2391_ = lean_apply_2(v_addEntry_2390_, v_x_2389_, v_b_2388_);
return v___x_2391_;
}
}
LEAN_EXPORT lean_object* l_Lean_stateStackModify___redArg(lean_object* v_ext_2392_, lean_object* v_states_2393_, lean_object* v_b_2394_){
_start:
{
if (!lean_is_scalar(v_states_2393_))
{
lean_object* v_head_2395_; lean_object* v_tail_2396_; lean_object* v___x_2398_; uint8_t v_isShared_2399_; uint8_t v_isSharedCheck_2412_; 
v_head_2395_ = lean_ctor_get(v_states_2393_, 0);
v_tail_2396_ = lean_ctor_get(v_states_2393_, 1);
v_isSharedCheck_2412_ = !lean_is_exclusive(v_states_2393_);
if (v_isSharedCheck_2412_ == 0)
{
v___x_2398_ = v_states_2393_;
v_isShared_2399_ = v_isSharedCheck_2412_;
goto v_resetjp_2397_;
}
else
{
lean_inc(v_tail_2396_);
lean_inc(v_head_2395_);
lean_dec(v_states_2393_);
v___x_2398_ = lean_box(0);
v_isShared_2399_ = v_isSharedCheck_2412_;
goto v_resetjp_2397_;
}
v_resetjp_2397_:
{
lean_object* v_descr_2400_; lean_object* v___f_2401_; lean_object* v___x_2402_; lean_object* v_top_2403_; uint8_t v_delimitsLocal_2404_; 
v_descr_2400_ = lean_ctor_get(v_ext_2392_, 0);
lean_inc_n(v_b_2394_, 2);
lean_inc_ref_n(v_descr_2400_, 2);
v___f_2401_ = lean_alloc_closure((void*)(l_Lean_stateStackModify___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2401_, 0, v_descr_2400_);
lean_closure_set(v___f_2401_, 1, v_b_2394_);
v___x_2402_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_2395_, v___f_2401_);
v_top_2403_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_2400_, v___x_2402_, v_b_2394_);
v_delimitsLocal_2404_ = lean_ctor_get_uint8(v_top_2403_, sizeof(void*)*3);
if (v_delimitsLocal_2404_ == 0)
{
lean_object* v___x_2405_; lean_object* v___x_2407_; 
v___x_2405_ = l_Lean_stateStackModify___redArg(v_ext_2392_, v_tail_2396_, v_b_2394_);
if (v_isShared_2399_ == 0)
{
lean_ctor_set(v___x_2398_, 1, v___x_2405_);
lean_ctor_set(v___x_2398_, 0, v_top_2403_);
v___x_2407_ = v___x_2398_;
goto v_reusejp_2406_;
}
else
{
lean_object* v_reuseFailAlloc_2408_; 
v_reuseFailAlloc_2408_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2408_, 0, v_top_2403_);
lean_ctor_set(v_reuseFailAlloc_2408_, 1, v___x_2405_);
v___x_2407_ = v_reuseFailAlloc_2408_;
goto v_reusejp_2406_;
}
v_reusejp_2406_:
{
return v___x_2407_;
}
}
else
{
lean_object* v___x_2410_; 
lean_dec(v_b_2394_);
lean_dec_ref(v_ext_2392_);
if (v_isShared_2399_ == 0)
{
lean_ctor_set(v___x_2398_, 0, v_top_2403_);
v___x_2410_ = v___x_2398_;
goto v_reusejp_2409_;
}
else
{
lean_object* v_reuseFailAlloc_2411_; 
v_reuseFailAlloc_2411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2411_, 0, v_top_2403_);
lean_ctor_set(v_reuseFailAlloc_2411_, 1, v_tail_2396_);
v___x_2410_ = v_reuseFailAlloc_2411_;
goto v_reusejp_2409_;
}
v_reusejp_2409_:
{
return v___x_2410_;
}
}
}
}
else
{
lean_dec(v_b_2394_);
lean_dec_ref(v_ext_2392_);
return v_states_2393_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_stateStackModify(lean_object* v_00_u03b1_2413_, lean_object* v_00_u03b2_2414_, lean_object* v_00_u03c3_2415_, lean_object* v_ext_2416_, lean_object* v_states_2417_, lean_object* v_b_2418_){
_start:
{
lean_object* v___x_2419_; 
v___x_2419_ = l_Lean_stateStackModify___redArg(v_ext_2416_, v_states_2417_, v_b_2418_);
return v___x_2419_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry___redArg___lam__0(lean_object* v_ext_2420_, lean_object* v_b_2421_, lean_object* v_ps_2422_){
_start:
{
lean_object* v_state_2423_; lean_object* v_importedEntries_2424_; lean_object* v___x_2426_; uint8_t v_isShared_2427_; uint8_t v_isSharedCheck_2442_; 
v_state_2423_ = lean_ctor_get(v_ps_2422_, 1);
v_importedEntries_2424_ = lean_ctor_get(v_ps_2422_, 0);
v_isSharedCheck_2442_ = !lean_is_exclusive(v_ps_2422_);
if (v_isSharedCheck_2442_ == 0)
{
v___x_2426_ = v_ps_2422_;
v_isShared_2427_ = v_isSharedCheck_2442_;
goto v_resetjp_2425_;
}
else
{
lean_inc(v_state_2423_);
lean_inc(v_importedEntries_2424_);
lean_dec(v_ps_2422_);
v___x_2426_ = lean_box(0);
v_isShared_2427_ = v_isSharedCheck_2442_;
goto v_resetjp_2425_;
}
v_resetjp_2425_:
{
lean_object* v_stateStack_2428_; lean_object* v_scopedEntries_2429_; lean_object* v_newEntries_2430_; lean_object* v___x_2432_; uint8_t v_isShared_2433_; uint8_t v_isSharedCheck_2441_; 
v_stateStack_2428_ = lean_ctor_get(v_state_2423_, 0);
v_scopedEntries_2429_ = lean_ctor_get(v_state_2423_, 1);
v_newEntries_2430_ = lean_ctor_get(v_state_2423_, 2);
v_isSharedCheck_2441_ = !lean_is_exclusive(v_state_2423_);
if (v_isSharedCheck_2441_ == 0)
{
v___x_2432_ = v_state_2423_;
v_isShared_2433_ = v_isSharedCheck_2441_;
goto v_resetjp_2431_;
}
else
{
lean_inc(v_newEntries_2430_);
lean_inc(v_scopedEntries_2429_);
lean_inc(v_stateStack_2428_);
lean_dec(v_state_2423_);
v___x_2432_ = lean_box(0);
v_isShared_2433_ = v_isSharedCheck_2441_;
goto v_resetjp_2431_;
}
v_resetjp_2431_:
{
lean_object* v___x_2434_; lean_object* v___x_2436_; 
v___x_2434_ = l_Lean_stateStackModify___redArg(v_ext_2420_, v_stateStack_2428_, v_b_2421_);
if (v_isShared_2433_ == 0)
{
lean_ctor_set(v___x_2432_, 0, v___x_2434_);
v___x_2436_ = v___x_2432_;
goto v_reusejp_2435_;
}
else
{
lean_object* v_reuseFailAlloc_2440_; 
v_reuseFailAlloc_2440_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2440_, 0, v___x_2434_);
lean_ctor_set(v_reuseFailAlloc_2440_, 1, v_scopedEntries_2429_);
lean_ctor_set(v_reuseFailAlloc_2440_, 2, v_newEntries_2430_);
v___x_2436_ = v_reuseFailAlloc_2440_;
goto v_reusejp_2435_;
}
v_reusejp_2435_:
{
lean_object* v___x_2438_; 
if (v_isShared_2427_ == 0)
{
lean_ctor_set(v___x_2426_, 1, v___x_2436_);
v___x_2438_ = v___x_2426_;
goto v_reusejp_2437_;
}
else
{
lean_object* v_reuseFailAlloc_2439_; 
v_reuseFailAlloc_2439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2439_, 0, v_importedEntries_2424_);
lean_ctor_set(v_reuseFailAlloc_2439_, 1, v___x_2436_);
v___x_2438_ = v_reuseFailAlloc_2439_;
goto v_reusejp_2437_;
}
v_reusejp_2437_:
{
return v___x_2438_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry___redArg(lean_object* v_ext_2443_, lean_object* v_env_2444_, lean_object* v_b_2445_){
_start:
{
lean_object* v_descr_2446_; lean_object* v_ext_2447_; lean_object* v_entryDecl_x3f_2448_; lean_object* v___f_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; uint8_t v___x_2452_; lean_object* v_declName_2454_; 
v_descr_2446_ = lean_ctor_get(v_ext_2443_, 0);
v_ext_2447_ = lean_ctor_get(v_ext_2443_, 1);
lean_inc_ref(v_ext_2447_);
v_entryDecl_x3f_2448_ = lean_ctor_get(v_descr_2446_, 8);
lean_inc(v_entryDecl_x3f_2448_);
lean_inc(v_b_2445_);
v___f_2449_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addLocalEntry___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2449_, 0, v_ext_2443_);
lean_closure_set(v___f_2449_, 1, v_b_2445_);
v___x_2450_ = lean_box(1);
v___x_2451_ = lean_box(0);
v___x_2452_ = 1;
if (lean_obj_tag(v_entryDecl_x3f_2448_) == 1)
{
lean_object* v_val_2460_; lean_object* v___x_2461_; 
v_val_2460_ = lean_ctor_get(v_entryDecl_x3f_2448_, 0);
lean_inc(v_val_2460_);
lean_dec_ref_known(v_entryDecl_x3f_2448_, 1);
v___x_2461_ = lean_apply_1(v_val_2460_, v_b_2445_);
v_declName_2454_ = v___x_2461_;
goto v___jp_2453_;
}
else
{
lean_dec(v_entryDecl_x3f_2448_);
lean_dec(v_b_2445_);
v_declName_2454_ = v___x_2451_;
goto v___jp_2453_;
}
v___jp_2453_:
{
lean_object* v_toEnvExtension_2455_; uint8_t v_logWrites_2456_; 
v_toEnvExtension_2455_ = lean_ctor_get(v_ext_2447_, 0);
lean_inc_ref(v_toEnvExtension_2455_);
lean_dec_ref(v_ext_2447_);
v_logWrites_2456_ = lean_ctor_get_uint8(v_toEnvExtension_2455_, sizeof(void*)*6);
if (v_logWrites_2456_ == 0)
{
lean_object* v___x_2457_; 
lean_dec(v_declName_2454_);
v___x_2457_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2455_, v_env_2444_, v___f_2449_, v___x_2450_, v___x_2451_, v___x_2452_);
return v___x_2457_;
}
else
{
lean_object* v___x_2458_; lean_object* v___x_2459_; 
v___x_2458_ = l_Lean_Environment_logDeclChange(v_env_2444_, v_declName_2454_);
v___x_2459_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2455_, v___x_2458_, v___f_2449_, v___x_2450_, v___x_2451_, v___x_2452_);
return v___x_2459_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry(lean_object* v_00_u03b1_2462_, lean_object* v_00_u03b2_2463_, lean_object* v_00_u03c3_2464_, lean_object* v_ext_2465_, lean_object* v_env_2466_, lean_object* v_b_2467_){
_start:
{
lean_object* v___x_2468_; 
v___x_2468_ = l_Lean_ScopedEnvExtension_addLocalEntry___redArg(v_ext_2465_, v_env_2466_, v_b_2467_);
return v___x_2468_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___redArg(lean_object* v_env_2469_, lean_object* v_ext_2470_, lean_object* v_b_2471_, uint8_t v_kind_2472_, lean_object* v_namespaceName_2473_){
_start:
{
switch(v_kind_2472_)
{
case 0:
{
lean_object* v___x_2474_; 
lean_dec(v_namespaceName_2473_);
v___x_2474_ = l_Lean_ScopedEnvExtension_addEntry___redArg(v_ext_2470_, v_env_2469_, v_b_2471_);
return v___x_2474_;
}
case 1:
{
lean_object* v___x_2475_; 
lean_dec(v_namespaceName_2473_);
v___x_2475_ = l_Lean_ScopedEnvExtension_addLocalEntry___redArg(v_ext_2470_, v_env_2469_, v_b_2471_);
return v___x_2475_;
}
case 2:
{
lean_object* v___x_2476_; 
v___x_2476_ = l_Lean_ScopedEnvExtension_addScopedEntry___redArg(v_ext_2470_, v_env_2469_, v_namespaceName_2473_, v_b_2471_);
return v___x_2476_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___redArg___boxed(lean_object* v_env_2477_, lean_object* v_ext_2478_, lean_object* v_b_2479_, lean_object* v_kind_2480_, lean_object* v_namespaceName_2481_){
_start:
{
uint8_t v_kind_boxed_2482_; lean_object* v_res_2483_; 
v_kind_boxed_2482_ = lean_unbox(v_kind_2480_);
v_res_2483_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_2477_, v_ext_2478_, v_b_2479_, v_kind_boxed_2482_, v_namespaceName_2481_);
return v_res_2483_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore(lean_object* v_00_u03b1_2484_, lean_object* v_00_u03b2_2485_, lean_object* v_00_u03c3_2486_, lean_object* v_env_2487_, lean_object* v_ext_2488_, lean_object* v_b_2489_, uint8_t v_kind_2490_, lean_object* v_namespaceName_2491_){
_start:
{
lean_object* v___x_2492_; 
v___x_2492_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_2487_, v_ext_2488_, v_b_2489_, v_kind_2490_, v_namespaceName_2491_);
return v___x_2492_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___boxed(lean_object* v_00_u03b1_2493_, lean_object* v_00_u03b2_2494_, lean_object* v_00_u03c3_2495_, lean_object* v_env_2496_, lean_object* v_ext_2497_, lean_object* v_b_2498_, lean_object* v_kind_2499_, lean_object* v_namespaceName_2500_){
_start:
{
uint8_t v_kind_boxed_2501_; lean_object* v_res_2502_; 
v_kind_boxed_2501_ = lean_unbox(v_kind_2499_);
v_res_2502_ = l_Lean_ScopedEnvExtension_addCore(v_00_u03b1_2493_, v_00_u03b2_2494_, v_00_u03c3_2495_, v_env_2496_, v_ext_2497_, v_b_2498_, v_kind_boxed_2501_, v_namespaceName_2500_);
return v_res_2502_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__0(lean_object* v_ext_2503_, lean_object* v_b_2504_, uint8_t v_kind_2505_, lean_object* v_ns_2506_, lean_object* v_x_2507_){
_start:
{
lean_object* v___x_2508_; 
v___x_2508_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_x_2507_, v_ext_2503_, v_b_2504_, v_kind_2505_, v_ns_2506_);
return v___x_2508_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__0___boxed(lean_object* v_ext_2509_, lean_object* v_b_2510_, lean_object* v_kind_2511_, lean_object* v_ns_2512_, lean_object* v_x_2513_){
_start:
{
uint8_t v_kind_boxed_2514_; lean_object* v_res_2515_; 
v_kind_boxed_2514_ = lean_unbox(v_kind_2511_);
v_res_2515_ = l_Lean_ScopedEnvExtension_add___redArg___lam__0(v_ext_2509_, v_b_2510_, v_kind_boxed_2514_, v_ns_2512_, v_x_2513_);
return v_res_2515_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__1(lean_object* v_inst_2516_, lean_object* v_ext_2517_, lean_object* v_b_2518_, uint8_t v_kind_2519_, lean_object* v_ns_2520_){
_start:
{
lean_object* v_modifyEnv_2521_; lean_object* v___x_2522_; lean_object* v___f_2523_; lean_object* v___x_2524_; 
v_modifyEnv_2521_ = lean_ctor_get(v_inst_2516_, 1);
lean_inc(v_modifyEnv_2521_);
lean_dec_ref(v_inst_2516_);
v___x_2522_ = lean_box(v_kind_2519_);
v___f_2523_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_add___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2523_, 0, v_ext_2517_);
lean_closure_set(v___f_2523_, 1, v_b_2518_);
lean_closure_set(v___f_2523_, 2, v___x_2522_);
lean_closure_set(v___f_2523_, 3, v_ns_2520_);
v___x_2524_ = lean_apply_1(v_modifyEnv_2521_, v___f_2523_);
return v___x_2524_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__1___boxed(lean_object* v_inst_2525_, lean_object* v_ext_2526_, lean_object* v_b_2527_, lean_object* v_kind_2528_, lean_object* v_ns_2529_){
_start:
{
uint8_t v_kind_boxed_2530_; lean_object* v_res_2531_; 
v_kind_boxed_2530_ = lean_unbox(v_kind_2528_);
v_res_2531_ = l_Lean_ScopedEnvExtension_add___redArg___lam__1(v_inst_2525_, v_ext_2526_, v_b_2527_, v_kind_boxed_2530_, v_ns_2529_);
return v_res_2531_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg(lean_object* v_inst_2532_, lean_object* v_inst_2533_, lean_object* v_inst_2534_, lean_object* v_ext_2535_, lean_object* v_b_2536_, uint8_t v_kind_2537_){
_start:
{
lean_object* v_toBind_2538_; lean_object* v_getCurrNamespace_2539_; lean_object* v___x_2540_; lean_object* v___f_2541_; lean_object* v___x_2542_; 
v_toBind_2538_ = lean_ctor_get(v_inst_2532_, 1);
lean_inc(v_toBind_2538_);
lean_dec_ref(v_inst_2532_);
v_getCurrNamespace_2539_ = lean_ctor_get(v_inst_2533_, 0);
lean_inc(v_getCurrNamespace_2539_);
lean_dec_ref(v_inst_2533_);
v___x_2540_ = lean_box(v_kind_2537_);
v___f_2541_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_add___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_2541_, 0, v_inst_2534_);
lean_closure_set(v___f_2541_, 1, v_ext_2535_);
lean_closure_set(v___f_2541_, 2, v_b_2536_);
lean_closure_set(v___f_2541_, 3, v___x_2540_);
v___x_2542_ = lean_apply_4(v_toBind_2538_, lean_box(0), lean_box(0), v_getCurrNamespace_2539_, v___f_2541_);
return v___x_2542_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___boxed(lean_object* v_inst_2543_, lean_object* v_inst_2544_, lean_object* v_inst_2545_, lean_object* v_ext_2546_, lean_object* v_b_2547_, lean_object* v_kind_2548_){
_start:
{
uint8_t v_kind_boxed_2549_; lean_object* v_res_2550_; 
v_kind_boxed_2549_ = lean_unbox(v_kind_2548_);
v_res_2550_ = l_Lean_ScopedEnvExtension_add___redArg(v_inst_2543_, v_inst_2544_, v_inst_2545_, v_ext_2546_, v_b_2547_, v_kind_boxed_2549_);
return v_res_2550_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add(lean_object* v_m_2551_, lean_object* v_00_u03b1_2552_, lean_object* v_00_u03b2_2553_, lean_object* v_00_u03c3_2554_, lean_object* v_inst_2555_, lean_object* v_inst_2556_, lean_object* v_inst_2557_, lean_object* v_ext_2558_, lean_object* v_b_2559_, uint8_t v_kind_2560_){
_start:
{
lean_object* v___x_2561_; 
v___x_2561_ = l_Lean_ScopedEnvExtension_add___redArg(v_inst_2555_, v_inst_2556_, v_inst_2557_, v_ext_2558_, v_b_2559_, v_kind_2560_);
return v___x_2561_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___boxed(lean_object* v_m_2562_, lean_object* v_00_u03b1_2563_, lean_object* v_00_u03b2_2564_, lean_object* v_00_u03c3_2565_, lean_object* v_inst_2566_, lean_object* v_inst_2567_, lean_object* v_inst_2568_, lean_object* v_ext_2569_, lean_object* v_b_2570_, lean_object* v_kind_2571_){
_start:
{
uint8_t v_kind_boxed_2572_; lean_object* v_res_2573_; 
v_kind_boxed_2572_ = lean_unbox(v_kind_2571_);
v_res_2573_ = l_Lean_ScopedEnvExtension_add(v_m_2562_, v_00_u03b1_2563_, v_00_u03b2_2564_, v_00_u03c3_2565_, v_inst_2566_, v_inst_2567_, v_inst_2568_, v_ext_2569_, v_b_2570_, v_kind_boxed_2572_);
return v_res_2573_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_getState___redArg___closed__3(void){
_start:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; 
v___x_2577_ = ((lean_object*)(l_Lean_ScopedEnvExtension_getState___redArg___closed__2));
v___x_2578_ = lean_unsigned_to_nat(16u);
v___x_2579_ = lean_unsigned_to_nat(340u);
v___x_2580_ = ((lean_object*)(l_Lean_ScopedEnvExtension_getState___redArg___closed__1));
v___x_2581_ = ((lean_object*)(l_Lean_ScopedEnvExtension_getState___redArg___closed__0));
v___x_2582_ = l_mkPanicMessageWithDecl(v___x_2581_, v___x_2580_, v___x_2579_, v___x_2578_, v___x_2577_);
return v___x_2582_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___redArg(lean_object* v_inst_2583_, lean_object* v_ext_2584_, lean_object* v_env_2585_, lean_object* v_asyncMode_2586_, uint8_t v_genRecorded_2587_){
_start:
{
lean_object* v_ext_2588_; lean_object* v_toEnvExtension_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v_state_2593_; lean_object* v_stateStack_2594_; 
v_ext_2588_ = lean_ctor_get(v_ext_2584_, 1);
v_toEnvExtension_2589_ = lean_ctor_get(v_ext_2588_, 0);
v___x_2590_ = lean_box(0);
v___x_2591_ = lean_obj_once(&l_Lean_ScopedEnvExtension_popScope___redArg___closed__0, &l_Lean_ScopedEnvExtension_popScope___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0);
v___x_2592_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2591_, v_toEnvExtension_2589_, v_env_2585_, v_asyncMode_2586_, v___x_2590_, v_genRecorded_2587_);
v_state_2593_ = lean_ctor_get(v___x_2592_, 1);
lean_inc(v_state_2593_);
lean_dec(v___x_2592_);
v_stateStack_2594_ = lean_ctor_get(v_state_2593_, 0);
lean_inc(v_stateStack_2594_);
lean_dec(v_state_2593_);
if (lean_obj_tag(v_stateStack_2594_) == 1)
{
lean_object* v_head_2595_; lean_object* v_state_2596_; lean_object* v___x_2597_; 
v_head_2595_ = lean_ctor_get(v_stateStack_2594_, 0);
lean_inc(v_head_2595_);
lean_dec_ref_known(v_stateStack_2594_, 2);
v_state_2596_ = lean_ctor_get(v_head_2595_, 0);
lean_inc_ref(v_state_2596_);
lean_dec(v_head_2595_);
v___x_2597_ = lean_thunk_get_own(v_state_2596_);
lean_dec_ref(v_state_2596_);
return v___x_2597_;
}
else
{
lean_object* v___x_2598_; lean_object* v___x_2599_; 
lean_dec(v_stateStack_2594_);
v___x_2598_ = lean_obj_once(&l_Lean_ScopedEnvExtension_getState___redArg___closed__3, &l_Lean_ScopedEnvExtension_getState___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_getState___redArg___closed__3);
v___x_2599_ = l_panic___redArg(v_inst_2583_, v___x_2598_);
return v___x_2599_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___redArg___boxed(lean_object* v_inst_2600_, lean_object* v_ext_2601_, lean_object* v_env_2602_, lean_object* v_asyncMode_2603_, lean_object* v_genRecorded_2604_){
_start:
{
uint8_t v_genRecorded_boxed_2605_; lean_object* v_res_2606_; 
v_genRecorded_boxed_2605_ = lean_unbox(v_genRecorded_2604_);
v_res_2606_ = l_Lean_ScopedEnvExtension_getState___redArg(v_inst_2600_, v_ext_2601_, v_env_2602_, v_asyncMode_2603_, v_genRecorded_boxed_2605_);
lean_dec(v_asyncMode_2603_);
lean_dec_ref(v_env_2602_);
lean_dec_ref(v_ext_2601_);
lean_dec(v_inst_2600_);
return v_res_2606_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState(lean_object* v_00_u03c3_2607_, lean_object* v_00_u03b1_2608_, lean_object* v_00_u03b2_2609_, lean_object* v_inst_2610_, lean_object* v_ext_2611_, lean_object* v_env_2612_, lean_object* v_asyncMode_2613_, uint8_t v_genRecorded_2614_){
_start:
{
lean_object* v___x_2615_; 
v___x_2615_ = l_Lean_ScopedEnvExtension_getState___redArg(v_inst_2610_, v_ext_2611_, v_env_2612_, v_asyncMode_2613_, v_genRecorded_2614_);
return v___x_2615_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___boxed(lean_object* v_00_u03c3_2616_, lean_object* v_00_u03b1_2617_, lean_object* v_00_u03b2_2618_, lean_object* v_inst_2619_, lean_object* v_ext_2620_, lean_object* v_env_2621_, lean_object* v_asyncMode_2622_, lean_object* v_genRecorded_2623_){
_start:
{
uint8_t v_genRecorded_boxed_2624_; lean_object* v_res_2625_; 
v_genRecorded_boxed_2624_ = lean_unbox(v_genRecorded_2623_);
v_res_2625_ = l_Lean_ScopedEnvExtension_getState(v_00_u03c3_2616_, v_00_u03b1_2617_, v_00_u03b2_2618_, v_inst_2619_, v_ext_2620_, v_env_2621_, v_asyncMode_2622_, v_genRecorded_boxed_2624_);
lean_dec(v_asyncMode_2622_);
lean_dec_ref(v_env_2621_);
lean_dec_ref(v_ext_2620_);
lean_dec(v_inst_2619_);
return v_res_2625_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped___redArg___lam__0(lean_object* v___y_2626_, lean_object* v_tail_2627_, lean_object* v_s_2628_){
_start:
{
lean_object* v_scopedEntries_2629_; lean_object* v_newEntries_2630_; lean_object* v___x_2632_; uint8_t v_isShared_2633_; uint8_t v_isSharedCheck_2638_; 
v_scopedEntries_2629_ = lean_ctor_get(v_s_2628_, 1);
v_newEntries_2630_ = lean_ctor_get(v_s_2628_, 2);
v_isSharedCheck_2638_ = !lean_is_exclusive(v_s_2628_);
if (v_isSharedCheck_2638_ == 0)
{
lean_object* v_unused_2639_; 
v_unused_2639_ = lean_ctor_get(v_s_2628_, 0);
lean_dec(v_unused_2639_);
v___x_2632_ = v_s_2628_;
v_isShared_2633_ = v_isSharedCheck_2638_;
goto v_resetjp_2631_;
}
else
{
lean_inc(v_newEntries_2630_);
lean_inc(v_scopedEntries_2629_);
lean_dec(v_s_2628_);
v___x_2632_ = lean_box(0);
v_isShared_2633_ = v_isSharedCheck_2638_;
goto v_resetjp_2631_;
}
v_resetjp_2631_:
{
lean_object* v___x_2634_; lean_object* v___x_2636_; 
v___x_2634_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2634_, 0, v___y_2626_);
lean_ctor_set(v___x_2634_, 1, v_tail_2627_);
if (v_isShared_2633_ == 0)
{
lean_ctor_set(v___x_2632_, 0, v___x_2634_);
v___x_2636_ = v___x_2632_;
goto v_reusejp_2635_;
}
else
{
lean_object* v_reuseFailAlloc_2637_; 
v_reuseFailAlloc_2637_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2637_, 0, v___x_2634_);
lean_ctor_set(v_reuseFailAlloc_2637_, 1, v_scopedEntries_2629_);
lean_ctor_set(v_reuseFailAlloc_2637_, 2, v_newEntries_2630_);
v___x_2636_ = v_reuseFailAlloc_2637_;
goto v_reusejp_2635_;
}
v_reusejp_2635_:
{
return v___x_2636_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___lam__0(lean_object* v_descr_2640_, lean_object* v___x_2641_, lean_object* v_x_2642_){
_start:
{
lean_object* v_addEntry_2643_; lean_object* v___x_2644_; 
v_addEntry_2643_ = lean_ctor_get(v_descr_2640_, 4);
lean_inc(v_addEntry_2643_);
lean_dec_ref(v_descr_2640_);
v___x_2644_ = lean_apply_2(v_addEntry_2643_, v_x_2642_, v___x_2641_);
return v___x_2644_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(lean_object* v_ext_2645_, lean_object* v_as_2646_, size_t v_i_2647_, size_t v_stop_2648_, lean_object* v_b_2649_){
_start:
{
uint8_t v___x_2650_; 
v___x_2650_ = lean_usize_dec_eq(v_i_2647_, v_stop_2648_);
if (v___x_2650_ == 0)
{
lean_object* v_descr_2651_; lean_object* v___x_2652_; lean_object* v___f_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; size_t v___x_2656_; size_t v___x_2657_; 
v_descr_2651_ = lean_ctor_get(v_ext_2645_, 0);
v___x_2652_ = lean_array_uget_borrowed(v_as_2646_, v_i_2647_);
lean_inc_n(v___x_2652_, 2);
lean_inc_ref_n(v_descr_2651_, 2);
v___f_2653_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2653_, 0, v_descr_2651_);
lean_closure_set(v___f_2653_, 1, v___x_2652_);
v___x_2654_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_b_2649_, v___f_2653_);
v___x_2655_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_2651_, v___x_2654_, v___x_2652_);
v___x_2656_ = ((size_t)1ULL);
v___x_2657_ = lean_usize_add(v_i_2647_, v___x_2656_);
v_i_2647_ = v___x_2657_;
v_b_2649_ = v___x_2655_;
goto _start;
}
else
{
lean_dec_ref(v_ext_2645_);
return v_b_2649_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___boxed(lean_object* v_ext_2659_, lean_object* v_as_2660_, lean_object* v_i_2661_, lean_object* v_stop_2662_, lean_object* v_b_2663_){
_start:
{
size_t v_i_boxed_2664_; size_t v_stop_boxed_2665_; lean_object* v_res_2666_; 
v_i_boxed_2664_ = lean_unbox_usize(v_i_2661_);
lean_dec(v_i_2661_);
v_stop_boxed_2665_ = lean_unbox_usize(v_stop_2662_);
lean_dec(v_stop_2662_);
v_res_2666_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2659_, v_as_2660_, v_i_boxed_2664_, v_stop_boxed_2665_, v_b_2663_);
lean_dec_ref(v_as_2660_);
return v_res_2666_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(lean_object* v_ext_2667_, lean_object* v_x_2668_, lean_object* v_x_2669_){
_start:
{
if (lean_ptr_tag(v_x_2668_) == 0)
{
lean_object* v_cs_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; uint8_t v___x_2673_; 
v_cs_2670_ = lean_ctor_get(v_x_2668_, 0);
v___x_2671_ = lean_unsigned_to_nat(0u);
v___x_2672_ = lean_array_get_size(v_cs_2670_);
v___x_2673_ = lean_nat_dec_lt(v___x_2671_, v___x_2672_);
if (v___x_2673_ == 0)
{
lean_dec_ref(v_ext_2667_);
return v_x_2669_;
}
else
{
size_t v___x_2674_; size_t v___x_2675_; lean_object* v___x_2676_; 
v___x_2674_ = ((size_t)0ULL);
v___x_2675_ = lean_usize_of_nat(v___x_2672_);
v___x_2676_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_2667_, v_cs_2670_, v___x_2674_, v___x_2675_, v_x_2669_);
return v___x_2676_;
}
}
else
{
lean_object* v_vs_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; uint8_t v___x_2680_; 
v_vs_2677_ = lean_ctor_get(v_x_2668_, 0);
v___x_2678_ = lean_unsigned_to_nat(0u);
v___x_2679_ = lean_array_get_size(v_vs_2677_);
v___x_2680_ = lean_nat_dec_lt(v___x_2678_, v___x_2679_);
if (v___x_2680_ == 0)
{
lean_dec_ref(v_ext_2667_);
return v_x_2669_;
}
else
{
size_t v___x_2681_; size_t v___x_2682_; lean_object* v___x_2683_; 
v___x_2681_ = ((size_t)0ULL);
v___x_2682_ = lean_usize_of_nat(v___x_2679_);
v___x_2683_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2667_, v_vs_2677_, v___x_2681_, v___x_2682_, v_x_2669_);
return v___x_2683_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(lean_object* v_ext_2684_, lean_object* v_as_2685_, size_t v_i_2686_, size_t v_stop_2687_, lean_object* v_b_2688_){
_start:
{
uint8_t v___x_2689_; 
v___x_2689_ = lean_usize_dec_eq(v_i_2686_, v_stop_2687_);
if (v___x_2689_ == 0)
{
lean_object* v___x_2690_; lean_object* v___x_2691_; size_t v___x_2692_; size_t v___x_2693_; 
v___x_2690_ = lean_array_uget_borrowed(v_as_2685_, v_i_2686_);
lean_inc_ref(v_ext_2684_);
v___x_2691_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_2684_, v___x_2690_, v_b_2688_);
v___x_2692_ = ((size_t)1ULL);
v___x_2693_ = lean_usize_add(v_i_2686_, v___x_2692_);
v_i_2686_ = v___x_2693_;
v_b_2688_ = v___x_2691_;
goto _start;
}
else
{
lean_dec_ref(v_ext_2684_);
return v_b_2688_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg___boxed(lean_object* v_ext_2695_, lean_object* v_as_2696_, lean_object* v_i_2697_, lean_object* v_stop_2698_, lean_object* v_b_2699_){
_start:
{
size_t v_i_boxed_2700_; size_t v_stop_boxed_2701_; lean_object* v_res_2702_; 
v_i_boxed_2700_ = lean_unbox_usize(v_i_2697_);
lean_dec(v_i_2697_);
v_stop_boxed_2701_ = lean_unbox_usize(v_stop_2698_);
lean_dec(v_stop_2698_);
v_res_2702_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_2695_, v_as_2696_, v_i_boxed_2700_, v_stop_boxed_2701_, v_b_2699_);
lean_dec_ref(v_as_2696_);
return v_res_2702_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg___boxed(lean_object* v_ext_2703_, lean_object* v_x_2704_, lean_object* v_x_2705_){
_start:
{
lean_object* v_res_2706_; 
v_res_2706_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_2703_, v_x_2704_, v_x_2705_);
lean_dec_ref(v_x_2704_);
return v_res_2706_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_2707_; 
v___x_2707_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_2707_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(lean_object* v_ext_2708_, lean_object* v_x_2709_, size_t v_x_2710_, size_t v_x_2711_, lean_object* v_x_2712_){
_start:
{
if (lean_ptr_tag(v_x_2709_) == 0)
{
lean_object* v_cs_2713_; lean_object* v___x_2714_; size_t v___x_2715_; lean_object* v_j_2716_; lean_object* v___x_2717_; size_t v___x_2718_; size_t v___x_2719_; size_t v___x_2720_; size_t v___x_2721_; size_t v___x_2722_; size_t v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; uint8_t v___x_2728_; 
v_cs_2713_ = lean_ctor_get(v_x_2709_, 0);
v___x_2714_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0);
v___x_2715_ = lean_usize_shift_right(v_x_2710_, v_x_2711_);
v_j_2716_ = lean_usize_to_nat(v___x_2715_);
v___x_2717_ = lean_array_get_borrowed(v___x_2714_, v_cs_2713_, v_j_2716_);
v___x_2718_ = ((size_t)1ULL);
v___x_2719_ = lean_usize_shift_left(v___x_2718_, v_x_2711_);
v___x_2720_ = lean_usize_sub(v___x_2719_, v___x_2718_);
v___x_2721_ = lean_usize_land(v_x_2710_, v___x_2720_);
v___x_2722_ = ((size_t)5ULL);
v___x_2723_ = lean_usize_sub(v_x_2711_, v___x_2722_);
lean_inc_ref(v_ext_2708_);
v___x_2724_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_2708_, v___x_2717_, v___x_2721_, v___x_2723_, v_x_2712_);
v___x_2725_ = lean_unsigned_to_nat(1u);
v___x_2726_ = lean_nat_add(v_j_2716_, v___x_2725_);
lean_dec(v_j_2716_);
v___x_2727_ = lean_array_get_size(v_cs_2713_);
v___x_2728_ = lean_nat_dec_lt(v___x_2726_, v___x_2727_);
if (v___x_2728_ == 0)
{
lean_dec(v___x_2726_);
lean_dec_ref(v_ext_2708_);
return v___x_2724_;
}
else
{
size_t v___x_2729_; size_t v___x_2730_; lean_object* v___x_2731_; 
v___x_2729_ = lean_usize_of_nat(v___x_2726_);
lean_dec(v___x_2726_);
v___x_2730_ = lean_usize_of_nat(v___x_2727_);
v___x_2731_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_2708_, v_cs_2713_, v___x_2729_, v___x_2730_, v___x_2724_);
return v___x_2731_;
}
}
else
{
lean_object* v_vs_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; uint8_t v___x_2735_; 
v_vs_2732_ = lean_ctor_get(v_x_2709_, 0);
v___x_2733_ = lean_usize_to_nat(v_x_2710_);
v___x_2734_ = lean_array_get_size(v_vs_2732_);
v___x_2735_ = lean_nat_dec_lt(v___x_2733_, v___x_2734_);
if (v___x_2735_ == 0)
{
lean_dec(v___x_2733_);
lean_dec_ref(v_ext_2708_);
return v_x_2712_;
}
else
{
size_t v___x_2736_; size_t v___x_2737_; lean_object* v___x_2738_; 
v___x_2736_ = lean_usize_of_nat(v___x_2733_);
lean_dec(v___x_2733_);
v___x_2737_ = lean_usize_of_nat(v___x_2734_);
v___x_2738_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2708_, v_vs_2732_, v___x_2736_, v___x_2737_, v_x_2712_);
return v___x_2738_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___boxed(lean_object* v_ext_2739_, lean_object* v_x_2740_, lean_object* v_x_2741_, lean_object* v_x_2742_, lean_object* v_x_2743_){
_start:
{
size_t v_x_1659__boxed_2744_; size_t v_x_1660__boxed_2745_; lean_object* v_res_2746_; 
v_x_1659__boxed_2744_ = lean_unbox_usize(v_x_2741_);
lean_dec(v_x_2741_);
v_x_1660__boxed_2745_ = lean_unbox_usize(v_x_2742_);
lean_dec(v_x_2742_);
v_res_2746_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_2739_, v_x_2740_, v_x_1659__boxed_2744_, v_x_1660__boxed_2745_, v_x_2743_);
lean_dec_ref(v_x_2740_);
return v_res_2746_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(lean_object* v_ext_2747_, lean_object* v_t_2748_, lean_object* v_init_2749_, lean_object* v_start_2750_){
_start:
{
lean_object* v___x_2751_; uint8_t v___x_2752_; 
v___x_2751_ = lean_unsigned_to_nat(0u);
v___x_2752_ = lean_nat_dec_eq(v_start_2750_, v___x_2751_);
if (v___x_2752_ == 0)
{
lean_object* v_root_2753_; lean_object* v_tail_2754_; size_t v_shift_2755_; lean_object* v_tailOff_2756_; uint8_t v___x_2757_; 
v_root_2753_ = lean_ctor_get(v_t_2748_, 0);
v_tail_2754_ = lean_ctor_get(v_t_2748_, 1);
v_shift_2755_ = lean_ctor_get_usize(v_t_2748_, 4);
v_tailOff_2756_ = lean_ctor_get(v_t_2748_, 3);
v___x_2757_ = lean_nat_dec_le(v_tailOff_2756_, v_start_2750_);
if (v___x_2757_ == 0)
{
size_t v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; uint8_t v___x_2761_; 
v___x_2758_ = lean_usize_of_nat(v_start_2750_);
lean_inc_ref(v_ext_2747_);
v___x_2759_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_2747_, v_root_2753_, v___x_2758_, v_shift_2755_, v_init_2749_);
v___x_2760_ = lean_array_get_size(v_tail_2754_);
v___x_2761_ = lean_nat_dec_lt(v___x_2751_, v___x_2760_);
if (v___x_2761_ == 0)
{
lean_dec_ref(v_ext_2747_);
return v___x_2759_;
}
else
{
size_t v___x_2762_; size_t v___x_2763_; lean_object* v___x_2764_; 
v___x_2762_ = ((size_t)0ULL);
v___x_2763_ = lean_usize_of_nat(v___x_2760_);
v___x_2764_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2747_, v_tail_2754_, v___x_2762_, v___x_2763_, v___x_2759_);
return v___x_2764_;
}
}
else
{
lean_object* v___x_2765_; lean_object* v___x_2766_; uint8_t v___x_2767_; 
v___x_2765_ = lean_nat_sub(v_start_2750_, v_tailOff_2756_);
v___x_2766_ = lean_array_get_size(v_tail_2754_);
v___x_2767_ = lean_nat_dec_lt(v___x_2765_, v___x_2766_);
if (v___x_2767_ == 0)
{
lean_dec(v___x_2765_);
lean_dec_ref(v_ext_2747_);
return v_init_2749_;
}
else
{
size_t v___x_2768_; size_t v___x_2769_; lean_object* v___x_2770_; 
v___x_2768_ = lean_usize_of_nat(v___x_2765_);
lean_dec(v___x_2765_);
v___x_2769_ = lean_usize_of_nat(v___x_2766_);
v___x_2770_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2747_, v_tail_2754_, v___x_2768_, v___x_2769_, v_init_2749_);
return v___x_2770_;
}
}
}
else
{
lean_object* v_root_2771_; lean_object* v_tail_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; uint8_t v___x_2775_; 
v_root_2771_ = lean_ctor_get(v_t_2748_, 0);
v_tail_2772_ = lean_ctor_get(v_t_2748_, 1);
lean_inc_ref(v_ext_2747_);
v___x_2773_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_2747_, v_root_2771_, v_init_2749_);
v___x_2774_ = lean_array_get_size(v_tail_2772_);
v___x_2775_ = lean_nat_dec_lt(v___x_2751_, v___x_2774_);
if (v___x_2775_ == 0)
{
lean_dec_ref(v_ext_2747_);
return v___x_2773_;
}
else
{
size_t v___x_2776_; size_t v___x_2777_; lean_object* v___x_2778_; 
v___x_2776_ = ((size_t)0ULL);
v___x_2777_ = lean_usize_of_nat(v___x_2774_);
v___x_2778_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2747_, v_tail_2772_, v___x_2776_, v___x_2777_, v___x_2773_);
return v___x_2778_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg___boxed(lean_object* v_ext_2779_, lean_object* v_t_2780_, lean_object* v_init_2781_, lean_object* v_start_2782_){
_start:
{
lean_object* v_res_2783_; 
v_res_2783_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(v_ext_2779_, v_t_2780_, v_init_2781_, v_start_2782_);
lean_dec(v_start_2782_);
lean_dec_ref(v_t_2780_);
return v_res_2783_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(lean_object* v_val_2784_, lean_object* v_as_2785_, size_t v_i_2786_, size_t v_stop_2787_, lean_object* v_b_2788_){
_start:
{
uint8_t v___x_2789_; 
v___x_2789_ = lean_usize_dec_eq(v_i_2786_, v_stop_2787_);
if (v___x_2789_ == 0)
{
lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; size_t v___x_2793_; size_t v___x_2794_; 
v___x_2790_ = lean_array_uget_borrowed(v_as_2785_, v_i_2786_);
lean_inc_ref(v_val_2784_);
lean_inc(v___x_2790_);
v___x_2791_ = lean_apply_1(v_val_2784_, v___x_2790_);
v___x_2792_ = lean_array_push(v_b_2788_, v___x_2791_);
v___x_2793_ = ((size_t)1ULL);
v___x_2794_ = lean_usize_add(v_i_2786_, v___x_2793_);
v_i_2786_ = v___x_2794_;
v_b_2788_ = v___x_2792_;
goto _start;
}
else
{
lean_dec_ref(v_val_2784_);
return v_b_2788_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg___boxed(lean_object* v_val_2796_, lean_object* v_as_2797_, lean_object* v_i_2798_, lean_object* v_stop_2799_, lean_object* v_b_2800_){
_start:
{
size_t v_i_boxed_2801_; size_t v_stop_boxed_2802_; lean_object* v_res_2803_; 
v_i_boxed_2801_ = lean_unbox_usize(v_i_2798_);
lean_dec(v_i_2798_);
v_stop_boxed_2802_ = lean_unbox_usize(v_stop_2799_);
lean_dec(v_stop_2799_);
v_res_2803_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2796_, v_as_2797_, v_i_boxed_2801_, v_stop_boxed_2802_, v_b_2800_);
lean_dec_ref(v_as_2797_);
return v_res_2803_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(lean_object* v_val_2804_, lean_object* v_x_2805_, lean_object* v_x_2806_){
_start:
{
if (lean_ptr_tag(v_x_2805_) == 0)
{
lean_object* v_cs_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; uint8_t v___x_2810_; 
v_cs_2807_ = lean_ctor_get(v_x_2805_, 0);
v___x_2808_ = lean_unsigned_to_nat(0u);
v___x_2809_ = lean_array_get_size(v_cs_2807_);
v___x_2810_ = lean_nat_dec_lt(v___x_2808_, v___x_2809_);
if (v___x_2810_ == 0)
{
lean_dec_ref(v_val_2804_);
return v_x_2806_;
}
else
{
size_t v___x_2811_; size_t v___x_2812_; lean_object* v___x_2813_; 
v___x_2811_ = ((size_t)0ULL);
v___x_2812_ = lean_usize_of_nat(v___x_2809_);
v___x_2813_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_2804_, v_cs_2807_, v___x_2811_, v___x_2812_, v_x_2806_);
return v___x_2813_;
}
}
else
{
lean_object* v_vs_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; uint8_t v___x_2817_; 
v_vs_2814_ = lean_ctor_get(v_x_2805_, 0);
v___x_2815_ = lean_unsigned_to_nat(0u);
v___x_2816_ = lean_array_get_size(v_vs_2814_);
v___x_2817_ = lean_nat_dec_lt(v___x_2815_, v___x_2816_);
if (v___x_2817_ == 0)
{
lean_dec_ref(v_val_2804_);
return v_x_2806_;
}
else
{
size_t v___x_2818_; size_t v___x_2819_; lean_object* v___x_2820_; 
v___x_2818_ = ((size_t)0ULL);
v___x_2819_ = lean_usize_of_nat(v___x_2816_);
v___x_2820_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2804_, v_vs_2814_, v___x_2818_, v___x_2819_, v_x_2806_);
return v___x_2820_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(lean_object* v_val_2821_, lean_object* v_as_2822_, size_t v_i_2823_, size_t v_stop_2824_, lean_object* v_b_2825_){
_start:
{
uint8_t v___x_2826_; 
v___x_2826_ = lean_usize_dec_eq(v_i_2823_, v_stop_2824_);
if (v___x_2826_ == 0)
{
lean_object* v___x_2827_; lean_object* v___x_2828_; size_t v___x_2829_; size_t v___x_2830_; 
v___x_2827_ = lean_array_uget_borrowed(v_as_2822_, v_i_2823_);
lean_inc_ref(v_val_2821_);
v___x_2828_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_2821_, v___x_2827_, v_b_2825_);
v___x_2829_ = ((size_t)1ULL);
v___x_2830_ = lean_usize_add(v_i_2823_, v___x_2829_);
v_i_2823_ = v___x_2830_;
v_b_2825_ = v___x_2828_;
goto _start;
}
else
{
lean_dec_ref(v_val_2821_);
return v_b_2825_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_val_2832_, lean_object* v_as_2833_, lean_object* v_i_2834_, lean_object* v_stop_2835_, lean_object* v_b_2836_){
_start:
{
size_t v_i_boxed_2837_; size_t v_stop_boxed_2838_; lean_object* v_res_2839_; 
v_i_boxed_2837_ = lean_unbox_usize(v_i_2834_);
lean_dec(v_i_2834_);
v_stop_boxed_2838_ = lean_unbox_usize(v_stop_2835_);
lean_dec(v_stop_2835_);
v_res_2839_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_2832_, v_as_2833_, v_i_boxed_2837_, v_stop_boxed_2838_, v_b_2836_);
lean_dec_ref(v_as_2833_);
return v_res_2839_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg___boxed(lean_object* v_val_2840_, lean_object* v_x_2841_, lean_object* v_x_2842_){
_start:
{
lean_object* v_res_2843_; 
v_res_2843_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_2840_, v_x_2841_, v_x_2842_);
lean_dec_ref(v_x_2841_);
return v_res_2843_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(lean_object* v_val_2844_, lean_object* v_x_2845_, size_t v_x_2846_, size_t v_x_2847_, lean_object* v_x_2848_){
_start:
{
if (lean_ptr_tag(v_x_2845_) == 0)
{
lean_object* v_cs_2849_; lean_object* v___x_2850_; size_t v___x_2851_; lean_object* v_j_2852_; lean_object* v___x_2853_; size_t v___x_2854_; size_t v___x_2855_; size_t v___x_2856_; size_t v___x_2857_; size_t v___x_2858_; size_t v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; uint8_t v___x_2864_; 
v_cs_2849_ = lean_ctor_get(v_x_2845_, 0);
v___x_2850_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0);
v___x_2851_ = lean_usize_shift_right(v_x_2846_, v_x_2847_);
v_j_2852_ = lean_usize_to_nat(v___x_2851_);
v___x_2853_ = lean_array_get_borrowed(v___x_2850_, v_cs_2849_, v_j_2852_);
v___x_2854_ = ((size_t)1ULL);
v___x_2855_ = lean_usize_shift_left(v___x_2854_, v_x_2847_);
v___x_2856_ = lean_usize_sub(v___x_2855_, v___x_2854_);
v___x_2857_ = lean_usize_land(v_x_2846_, v___x_2856_);
v___x_2858_ = ((size_t)5ULL);
v___x_2859_ = lean_usize_sub(v_x_2847_, v___x_2858_);
lean_inc_ref(v_val_2844_);
v___x_2860_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2844_, v___x_2853_, v___x_2857_, v___x_2859_, v_x_2848_);
v___x_2861_ = lean_unsigned_to_nat(1u);
v___x_2862_ = lean_nat_add(v_j_2852_, v___x_2861_);
lean_dec(v_j_2852_);
v___x_2863_ = lean_array_get_size(v_cs_2849_);
v___x_2864_ = lean_nat_dec_lt(v___x_2862_, v___x_2863_);
if (v___x_2864_ == 0)
{
lean_dec(v___x_2862_);
lean_dec_ref(v_val_2844_);
return v___x_2860_;
}
else
{
size_t v___x_2865_; size_t v___x_2866_; lean_object* v___x_2867_; 
v___x_2865_ = lean_usize_of_nat(v___x_2862_);
lean_dec(v___x_2862_);
v___x_2866_ = lean_usize_of_nat(v___x_2863_);
v___x_2867_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_2844_, v_cs_2849_, v___x_2865_, v___x_2866_, v___x_2860_);
return v___x_2867_;
}
}
else
{
lean_object* v_vs_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; uint8_t v___x_2871_; 
v_vs_2868_ = lean_ctor_get(v_x_2845_, 0);
v___x_2869_ = lean_usize_to_nat(v_x_2846_);
v___x_2870_ = lean_array_get_size(v_vs_2868_);
v___x_2871_ = lean_nat_dec_lt(v___x_2869_, v___x_2870_);
if (v___x_2871_ == 0)
{
lean_dec(v___x_2869_);
lean_dec_ref(v_val_2844_);
return v_x_2848_;
}
else
{
size_t v___x_2872_; size_t v___x_2873_; lean_object* v___x_2874_; 
v___x_2872_ = lean_usize_of_nat(v___x_2869_);
lean_dec(v___x_2869_);
v___x_2873_ = lean_usize_of_nat(v___x_2870_);
v___x_2874_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2844_, v_vs_2868_, v___x_2872_, v___x_2873_, v_x_2848_);
return v___x_2874_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg___boxed(lean_object* v_val_2875_, lean_object* v_x_2876_, lean_object* v_x_2877_, lean_object* v_x_2878_, lean_object* v_x_2879_){
_start:
{
size_t v_x_1837__boxed_2880_; size_t v_x_1838__boxed_2881_; lean_object* v_res_2882_; 
v_x_1837__boxed_2880_ = lean_unbox_usize(v_x_2877_);
lean_dec(v_x_2877_);
v_x_1838__boxed_2881_ = lean_unbox_usize(v_x_2878_);
lean_dec(v_x_2878_);
v_res_2882_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2875_, v_x_2876_, v_x_1837__boxed_2880_, v_x_1838__boxed_2881_, v_x_2879_);
lean_dec_ref(v_x_2876_);
return v_res_2882_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(lean_object* v_val_2883_, lean_object* v_t_2884_, lean_object* v_init_2885_, lean_object* v_start_2886_){
_start:
{
lean_object* v___x_2887_; uint8_t v___x_2888_; 
v___x_2887_ = lean_unsigned_to_nat(0u);
v___x_2888_ = lean_nat_dec_eq(v_start_2886_, v___x_2887_);
if (v___x_2888_ == 0)
{
lean_object* v_root_2889_; lean_object* v_tail_2890_; size_t v_shift_2891_; lean_object* v_tailOff_2892_; uint8_t v___x_2893_; 
v_root_2889_ = lean_ctor_get(v_t_2884_, 0);
v_tail_2890_ = lean_ctor_get(v_t_2884_, 1);
v_shift_2891_ = lean_ctor_get_usize(v_t_2884_, 4);
v_tailOff_2892_ = lean_ctor_get(v_t_2884_, 3);
v___x_2893_ = lean_nat_dec_le(v_tailOff_2892_, v_start_2886_);
if (v___x_2893_ == 0)
{
size_t v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; uint8_t v___x_2897_; 
v___x_2894_ = lean_usize_of_nat(v_start_2886_);
lean_inc_ref(v_val_2883_);
v___x_2895_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2883_, v_root_2889_, v___x_2894_, v_shift_2891_, v_init_2885_);
v___x_2896_ = lean_array_get_size(v_tail_2890_);
v___x_2897_ = lean_nat_dec_lt(v___x_2887_, v___x_2896_);
if (v___x_2897_ == 0)
{
lean_dec_ref(v_val_2883_);
return v___x_2895_;
}
else
{
size_t v___x_2898_; size_t v___x_2899_; lean_object* v___x_2900_; 
v___x_2898_ = ((size_t)0ULL);
v___x_2899_ = lean_usize_of_nat(v___x_2896_);
v___x_2900_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2883_, v_tail_2890_, v___x_2898_, v___x_2899_, v___x_2895_);
return v___x_2900_;
}
}
else
{
lean_object* v___x_2901_; lean_object* v___x_2902_; uint8_t v___x_2903_; 
v___x_2901_ = lean_nat_sub(v_start_2886_, v_tailOff_2892_);
v___x_2902_ = lean_array_get_size(v_tail_2890_);
v___x_2903_ = lean_nat_dec_lt(v___x_2901_, v___x_2902_);
if (v___x_2903_ == 0)
{
lean_dec(v___x_2901_);
lean_dec_ref(v_val_2883_);
return v_init_2885_;
}
else
{
size_t v___x_2904_; size_t v___x_2905_; lean_object* v___x_2906_; 
v___x_2904_ = lean_usize_of_nat(v___x_2901_);
lean_dec(v___x_2901_);
v___x_2905_ = lean_usize_of_nat(v___x_2902_);
v___x_2906_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2883_, v_tail_2890_, v___x_2904_, v___x_2905_, v_init_2885_);
return v___x_2906_;
}
}
}
else
{
lean_object* v_root_2907_; lean_object* v_tail_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; uint8_t v___x_2911_; 
v_root_2907_ = lean_ctor_get(v_t_2884_, 0);
v_tail_2908_ = lean_ctor_get(v_t_2884_, 1);
lean_inc_ref(v_val_2883_);
v___x_2909_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_2883_, v_root_2907_, v_init_2885_);
v___x_2910_ = lean_array_get_size(v_tail_2908_);
v___x_2911_ = lean_nat_dec_lt(v___x_2887_, v___x_2910_);
if (v___x_2911_ == 0)
{
lean_dec_ref(v_val_2883_);
return v___x_2909_;
}
else
{
size_t v___x_2912_; size_t v___x_2913_; lean_object* v___x_2914_; 
v___x_2912_ = ((size_t)0ULL);
v___x_2913_ = lean_usize_of_nat(v___x_2910_);
v___x_2914_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2883_, v_tail_2908_, v___x_2912_, v___x_2913_, v___x_2909_);
return v___x_2914_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg___boxed(lean_object* v_val_2915_, lean_object* v_t_2916_, lean_object* v_init_2917_, lean_object* v_start_2918_){
_start:
{
lean_object* v_res_2919_; 
v_res_2919_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(v_val_2915_, v_t_2916_, v_init_2917_, v_start_2918_);
lean_dec(v_start_2918_);
lean_dec_ref(v_t_2916_);
return v_res_2919_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped___redArg(lean_object* v_ext_2920_, lean_object* v_env_2921_, lean_object* v_namespaceName_2922_){
_start:
{
lean_object* v_ext_2923_; lean_object* v_descr_2924_; lean_object* v_toEnvExtension_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; uint8_t v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v_state_2931_; lean_object* v_stateStack_2932_; 
v_ext_2923_ = lean_ctor_get(v_ext_2920_, 1);
v_descr_2924_ = lean_ctor_get(v_ext_2920_, 0);
v_toEnvExtension_2925_ = lean_ctor_get(v_ext_2923_, 0);
v___x_2926_ = lean_box(1);
v___x_2927_ = lean_box(0);
v___x_2928_ = 0;
v___x_2929_ = lean_obj_once(&l_Lean_ScopedEnvExtension_popScope___redArg___closed__0, &l_Lean_ScopedEnvExtension_popScope___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0);
v___x_2930_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2929_, v_toEnvExtension_2925_, v_env_2921_, v___x_2926_, v___x_2927_, v___x_2928_);
v_state_2931_ = lean_ctor_get(v___x_2930_, 1);
lean_inc(v_state_2931_);
lean_dec(v___x_2930_);
v_stateStack_2932_ = lean_ctor_get(v_state_2931_, 0);
lean_inc(v_stateStack_2932_);
if (lean_obj_tag(v_stateStack_2932_) == 1)
{
lean_object* v_head_2933_; lean_object* v_scopedEntries_2934_; lean_object* v_tail_2935_; lean_object* v_state_2936_; lean_object* v_activeScopes_2937_; uint8_t v_delimitsLocal_2938_; uint8_t v_scopeChanged_2939_; lean_object* v_scopeChangedDecls_2940_; lean_object* v___x_2942_; uint8_t v_isShared_2943_; uint8_t v_isSharedCheck_2975_; 
v_head_2933_ = lean_ctor_get(v_stateStack_2932_, 0);
lean_inc(v_head_2933_);
v_scopedEntries_2934_ = lean_ctor_get(v_state_2931_, 1);
lean_inc_ref(v_scopedEntries_2934_);
lean_dec(v_state_2931_);
v_tail_2935_ = lean_ctor_get(v_stateStack_2932_, 1);
lean_inc(v_tail_2935_);
lean_dec_ref_known(v_stateStack_2932_, 2);
v_state_2936_ = lean_ctor_get(v_head_2933_, 0);
v_activeScopes_2937_ = lean_ctor_get(v_head_2933_, 1);
v_delimitsLocal_2938_ = lean_ctor_get_uint8(v_head_2933_, sizeof(void*)*3);
v_scopeChanged_2939_ = lean_ctor_get_uint8(v_head_2933_, sizeof(void*)*3 + 1);
v_scopeChangedDecls_2940_ = lean_ctor_get(v_head_2933_, 2);
v_isSharedCheck_2975_ = !lean_is_exclusive(v_head_2933_);
if (v_isSharedCheck_2975_ == 0)
{
v___x_2942_ = v_head_2933_;
v_isShared_2943_ = v_isSharedCheck_2975_;
goto v_resetjp_2941_;
}
else
{
lean_inc(v_scopeChangedDecls_2940_);
lean_inc(v_activeScopes_2937_);
lean_inc(v_state_2936_);
lean_dec(v_head_2933_);
v___x_2942_ = lean_box(0);
v_isShared_2943_ = v_isSharedCheck_2975_;
goto v_resetjp_2941_;
}
v_resetjp_2941_:
{
uint8_t v___x_2944_; 
v___x_2944_ = l_Lean_NameSet_contains(v_activeScopes_2937_, v_namespaceName_2922_);
if (v___x_2944_ == 0)
{
lean_object* v_activeScopes_2945_; lean_object* v_bs_x3f_2946_; lean_object* v___y_2948_; lean_object* v___y_2949_; lean_object* v___y_2954_; lean_object* v___y_2957_; 
lean_inc(v_namespaceName_2922_);
v_activeScopes_2945_ = l_Lean_NameSet_insert(v_activeScopes_2937_, v_namespaceName_2922_);
v_bs_x3f_2946_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_scopedEntries_2934_, v_namespaceName_2922_);
lean_dec(v_namespaceName_2922_);
lean_dec_ref(v_scopedEntries_2934_);
if (lean_obj_tag(v_bs_x3f_2946_) == 1)
{
lean_object* v_val_2965_; uint8_t v___x_2966_; lean_object* v___x_2968_; 
v_val_2965_ = lean_ctor_get(v_bs_x3f_2946_, 0);
v___x_2966_ = 1;
if (v_isShared_2943_ == 0)
{
lean_ctor_set(v___x_2942_, 1, v_activeScopes_2945_);
v___x_2968_ = v___x_2942_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_2971_; 
v_reuseFailAlloc_2971_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2971_, 0, v_state_2936_);
lean_ctor_set(v_reuseFailAlloc_2971_, 1, v_activeScopes_2945_);
lean_ctor_set(v_reuseFailAlloc_2971_, 2, v_scopeChangedDecls_2940_);
lean_ctor_set_uint8(v_reuseFailAlloc_2971_, sizeof(void*)*3 + 1, v_scopeChanged_2939_);
v___x_2968_ = v_reuseFailAlloc_2971_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
lean_object* v___x_2969_; lean_object* v___x_2970_; 
lean_ctor_set_uint8(v___x_2968_, sizeof(void*)*3, v___x_2966_);
v___x_2969_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_ext_2920_);
v___x_2970_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(v_ext_2920_, v_val_2965_, v___x_2968_, v___x_2969_);
v___y_2957_ = v___x_2970_;
goto v___jp_2956_;
}
}
else
{
lean_object* v___x_2973_; 
if (v_isShared_2943_ == 0)
{
lean_ctor_set(v___x_2942_, 1, v_activeScopes_2945_);
v___x_2973_ = v___x_2942_;
goto v_reusejp_2972_;
}
else
{
lean_object* v_reuseFailAlloc_2974_; 
v_reuseFailAlloc_2974_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2974_, 0, v_state_2936_);
lean_ctor_set(v_reuseFailAlloc_2974_, 1, v_activeScopes_2945_);
lean_ctor_set(v_reuseFailAlloc_2974_, 2, v_scopeChangedDecls_2940_);
lean_ctor_set_uint8(v_reuseFailAlloc_2974_, sizeof(void*)*3, v_delimitsLocal_2938_);
lean_ctor_set_uint8(v_reuseFailAlloc_2974_, sizeof(void*)*3 + 1, v_scopeChanged_2939_);
v___x_2973_ = v_reuseFailAlloc_2974_;
goto v_reusejp_2972_;
}
v_reusejp_2972_:
{
v___y_2957_ = v___x_2973_;
goto v___jp_2956_;
}
}
v___jp_2947_:
{
if (!lean_is_scalar(v_bs_x3f_2946_))
{
uint8_t v___x_2951_; lean_object* v___x_2952_; 
lean_dec_ref_known(v_bs_x3f_2946_, 1);
v___x_2951_ = 1;
v___x_2952_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2920_, v_env_2921_, v___x_2951_, v___y_2948_, v___y_2949_);
lean_dec_ref(v___y_2949_);
return v___x_2952_;
}
else
{
lean_object* v___x_2950_; 
v___x_2950_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2920_, v_env_2921_, v___x_2944_, v___y_2948_, v___y_2949_);
lean_dec_ref(v___y_2949_);
return v___x_2950_;
}
}
v___jp_2953_:
{
lean_object* v___x_2955_; 
v___x_2955_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___y_2948_ = v___y_2954_;
v___y_2949_ = v___x_2955_;
goto v___jp_2947_;
}
v___jp_2956_:
{
lean_object* v___f_2958_; 
v___f_2958_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_activateScoped___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2958_, 0, v___y_2957_);
lean_closure_set(v___f_2958_, 1, v_tail_2935_);
if (lean_obj_tag(v_bs_x3f_2946_) == 1)
{
lean_object* v_entryDecl_x3f_2959_; 
v_entryDecl_x3f_2959_ = lean_ctor_get(v_descr_2924_, 8);
if (lean_obj_tag(v_entryDecl_x3f_2959_) == 1)
{
lean_object* v_val_2960_; lean_object* v_val_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; 
v_val_2960_ = lean_ctor_get(v_bs_x3f_2946_, 0);
v_val_2961_ = lean_ctor_get(v_entryDecl_x3f_2959_, 0);
v___x_2962_ = lean_unsigned_to_nat(0u);
v___x_2963_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
lean_inc(v_val_2961_);
v___x_2964_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(v_val_2961_, v_val_2960_, v___x_2963_, v___x_2962_);
v___y_2948_ = v___f_2958_;
v___y_2949_ = v___x_2964_;
goto v___jp_2947_;
}
else
{
v___y_2954_ = v___f_2958_;
goto v___jp_2953_;
}
}
else
{
v___y_2954_ = v___f_2958_;
goto v___jp_2953_;
}
}
}
else
{
lean_del_object(v___x_2942_);
lean_dec_ref(v_scopeChangedDecls_2940_);
lean_dec(v_activeScopes_2937_);
lean_dec_ref(v_state_2936_);
lean_dec(v_tail_2935_);
lean_dec_ref(v_scopedEntries_2934_);
lean_dec(v_namespaceName_2922_);
lean_dec_ref(v_ext_2920_);
return v_env_2921_;
}
}
}
else
{
lean_dec(v_stateStack_2932_);
lean_dec(v_state_2931_);
lean_dec(v_namespaceName_2922_);
lean_dec_ref(v_ext_2920_);
return v_env_2921_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped(lean_object* v_00_u03b1_2976_, lean_object* v_00_u03b2_2977_, lean_object* v_00_u03c3_2978_, lean_object* v_ext_2979_, lean_object* v_env_2980_, lean_object* v_namespaceName_2981_){
_start:
{
lean_object* v___x_2982_; 
v___x_2982_ = l_Lean_ScopedEnvExtension_activateScoped___redArg(v_ext_2979_, v_env_2980_, v_namespaceName_2981_);
return v___x_2982_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0(lean_object* v_00_u03b2_2983_, lean_object* v_val_2984_, lean_object* v_t_2985_, lean_object* v_init_2986_, lean_object* v_start_2987_){
_start:
{
lean_object* v___x_2988_; 
v___x_2988_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(v_val_2984_, v_t_2985_, v_init_2986_, v_start_2987_);
return v___x_2988_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___boxed(lean_object* v_00_u03b2_2989_, lean_object* v_val_2990_, lean_object* v_t_2991_, lean_object* v_init_2992_, lean_object* v_start_2993_){
_start:
{
lean_object* v_res_2994_; 
v_res_2994_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0(v_00_u03b2_2989_, v_val_2990_, v_t_2991_, v_init_2992_, v_start_2993_);
lean_dec(v_start_2993_);
lean_dec_ref(v_t_2991_);
return v_res_2994_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1(lean_object* v_00_u03b2_2995_, lean_object* v_00_u03c3_2996_, lean_object* v_00_u03b1_2997_, lean_object* v_ext_2998_, lean_object* v_t_2999_, lean_object* v_init_3000_, lean_object* v_start_3001_){
_start:
{
lean_object* v___x_3002_; 
v___x_3002_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(v_ext_2998_, v_t_2999_, v_init_3000_, v_start_3001_);
return v___x_3002_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___boxed(lean_object* v_00_u03b2_3003_, lean_object* v_00_u03c3_3004_, lean_object* v_00_u03b1_3005_, lean_object* v_ext_3006_, lean_object* v_t_3007_, lean_object* v_init_3008_, lean_object* v_start_3009_){
_start:
{
lean_object* v_res_3010_; 
v_res_3010_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1(v_00_u03b2_3003_, v_00_u03c3_3004_, v_00_u03b1_3005_, v_ext_3006_, v_t_3007_, v_init_3008_, v_start_3009_);
lean_dec(v_start_3009_);
lean_dec_ref(v_t_3007_);
return v_res_3010_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0(lean_object* v_00_u03b2_3011_, lean_object* v_val_3012_, lean_object* v_x_3013_, size_t v_x_3014_, size_t v_x_3015_, lean_object* v_x_3016_){
_start:
{
lean_object* v___x_3017_; 
v___x_3017_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_3012_, v_x_3013_, v_x_3014_, v_x_3015_, v_x_3016_);
return v___x_3017_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3018_, lean_object* v_val_3019_, lean_object* v_x_3020_, lean_object* v_x_3021_, lean_object* v_x_3022_, lean_object* v_x_3023_){
_start:
{
size_t v_x_2046__boxed_3024_; size_t v_x_2047__boxed_3025_; lean_object* v_res_3026_; 
v_x_2046__boxed_3024_ = lean_unbox_usize(v_x_3021_);
lean_dec(v_x_3021_);
v_x_2047__boxed_3025_ = lean_unbox_usize(v_x_3022_);
lean_dec(v_x_3022_);
v_res_3026_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0(v_00_u03b2_3018_, v_val_3019_, v_x_3020_, v_x_2046__boxed_3024_, v_x_2047__boxed_3025_, v_x_3023_);
lean_dec_ref(v_x_3020_);
return v_res_3026_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1(lean_object* v_00_u03b2_3027_, lean_object* v_val_3028_, lean_object* v_as_3029_, size_t v_i_3030_, size_t v_stop_3031_, lean_object* v_b_3032_){
_start:
{
lean_object* v___x_3033_; 
v___x_3033_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_3028_, v_as_3029_, v_i_3030_, v_stop_3031_, v_b_3032_);
return v___x_3033_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3034_, lean_object* v_val_3035_, lean_object* v_as_3036_, lean_object* v_i_3037_, lean_object* v_stop_3038_, lean_object* v_b_3039_){
_start:
{
size_t v_i_boxed_3040_; size_t v_stop_boxed_3041_; lean_object* v_res_3042_; 
v_i_boxed_3040_ = lean_unbox_usize(v_i_3037_);
lean_dec(v_i_3037_);
v_stop_boxed_3041_ = lean_unbox_usize(v_stop_3038_);
lean_dec(v_stop_3038_);
v_res_3042_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1(v_00_u03b2_3034_, v_val_3035_, v_as_3036_, v_i_boxed_3040_, v_stop_boxed_3041_, v_b_3039_);
lean_dec_ref(v_as_3036_);
return v_res_3042_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2(lean_object* v_00_u03b2_3043_, lean_object* v_val_3044_, lean_object* v_x_3045_, lean_object* v_x_3046_){
_start:
{
lean_object* v___x_3047_; 
v___x_3047_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_3044_, v_x_3045_, v_x_3046_);
return v___x_3047_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___boxed(lean_object* v_00_u03b2_3048_, lean_object* v_val_3049_, lean_object* v_x_3050_, lean_object* v_x_3051_){
_start:
{
lean_object* v_res_3052_; 
v_res_3052_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2(v_00_u03b2_3048_, v_val_3049_, v_x_3050_, v_x_3051_);
lean_dec_ref(v_x_3050_);
return v_res_3052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4(lean_object* v_00_u03b2_3053_, lean_object* v_00_u03c3_3054_, lean_object* v_00_u03b1_3055_, lean_object* v_ext_3056_, lean_object* v_x_3057_, size_t v_x_3058_, size_t v_x_3059_, lean_object* v_x_3060_){
_start:
{
lean_object* v___x_3061_; 
v___x_3061_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_3056_, v_x_3057_, v_x_3058_, v_x_3059_, v_x_3060_);
return v___x_3061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___boxed(lean_object* v_00_u03b2_3062_, lean_object* v_00_u03c3_3063_, lean_object* v_00_u03b1_3064_, lean_object* v_ext_3065_, lean_object* v_x_3066_, lean_object* v_x_3067_, lean_object* v_x_3068_, lean_object* v_x_3069_){
_start:
{
size_t v_x_2078__boxed_3070_; size_t v_x_2079__boxed_3071_; lean_object* v_res_3072_; 
v_x_2078__boxed_3070_ = lean_unbox_usize(v_x_3067_);
lean_dec(v_x_3067_);
v_x_2079__boxed_3071_ = lean_unbox_usize(v_x_3068_);
lean_dec(v_x_3068_);
v_res_3072_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4(v_00_u03b2_3062_, v_00_u03c3_3063_, v_00_u03b1_3064_, v_ext_3065_, v_x_3066_, v_x_2078__boxed_3070_, v_x_2079__boxed_3071_, v_x_3069_);
lean_dec_ref(v_x_3066_);
return v_res_3072_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5(lean_object* v_00_u03b2_3073_, lean_object* v_00_u03c3_3074_, lean_object* v_00_u03b1_3075_, lean_object* v_ext_3076_, lean_object* v_as_3077_, size_t v_i_3078_, size_t v_stop_3079_, lean_object* v_b_3080_){
_start:
{
lean_object* v___x_3081_; 
v___x_3081_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_3076_, v_as_3077_, v_i_3078_, v_stop_3079_, v_b_3080_);
return v___x_3081_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___boxed(lean_object* v_00_u03b2_3082_, lean_object* v_00_u03c3_3083_, lean_object* v_00_u03b1_3084_, lean_object* v_ext_3085_, lean_object* v_as_3086_, lean_object* v_i_3087_, lean_object* v_stop_3088_, lean_object* v_b_3089_){
_start:
{
size_t v_i_boxed_3090_; size_t v_stop_boxed_3091_; lean_object* v_res_3092_; 
v_i_boxed_3090_ = lean_unbox_usize(v_i_3087_);
lean_dec(v_i_3087_);
v_stop_boxed_3091_ = lean_unbox_usize(v_stop_3088_);
lean_dec(v_stop_3088_);
v_res_3092_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5(v_00_u03b2_3082_, v_00_u03c3_3083_, v_00_u03b1_3084_, v_ext_3085_, v_as_3086_, v_i_boxed_3090_, v_stop_boxed_3091_, v_b_3089_);
lean_dec_ref(v_as_3086_);
return v_res_3092_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6(lean_object* v_00_u03b2_3093_, lean_object* v_00_u03c3_3094_, lean_object* v_00_u03b1_3095_, lean_object* v_ext_3096_, lean_object* v_x_3097_, lean_object* v_x_3098_){
_start:
{
lean_object* v___x_3099_; 
v___x_3099_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_3096_, v_x_3097_, v_x_3098_);
return v___x_3099_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___boxed(lean_object* v_00_u03b2_3100_, lean_object* v_00_u03c3_3101_, lean_object* v_00_u03b1_3102_, lean_object* v_ext_3103_, lean_object* v_x_3104_, lean_object* v_x_3105_){
_start:
{
lean_object* v_res_3106_; 
v_res_3106_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6(v_00_u03b2_3100_, v_00_u03c3_3101_, v_00_u03b1_3102_, v_ext_3103_, v_x_3104_, v_x_3105_);
lean_dec_ref(v_x_3104_);
return v_res_3106_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3107_, lean_object* v_val_3108_, lean_object* v_as_3109_, size_t v_i_3110_, size_t v_stop_3111_, lean_object* v_b_3112_){
_start:
{
lean_object* v___x_3113_; 
v___x_3113_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_3108_, v_as_3109_, v_i_3110_, v_stop_3111_, v_b_3112_);
return v___x_3113_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3114_, lean_object* v_val_3115_, lean_object* v_as_3116_, lean_object* v_i_3117_, lean_object* v_stop_3118_, lean_object* v_b_3119_){
_start:
{
size_t v_i_boxed_3120_; size_t v_stop_boxed_3121_; lean_object* v_res_3122_; 
v_i_boxed_3120_ = lean_unbox_usize(v_i_3117_);
lean_dec(v_i_3117_);
v_stop_boxed_3121_ = lean_unbox_usize(v_stop_3118_);
lean_dec(v_stop_3118_);
v_res_3122_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1(v_00_u03b2_3114_, v_val_3115_, v_as_3116_, v_i_boxed_3120_, v_stop_boxed_3121_, v_b_3119_);
lean_dec_ref(v_as_3116_);
return v_res_3122_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6(lean_object* v_00_u03b2_3123_, lean_object* v_00_u03c3_3124_, lean_object* v_00_u03b1_3125_, lean_object* v_ext_3126_, lean_object* v_as_3127_, size_t v_i_3128_, size_t v_stop_3129_, lean_object* v_b_3130_){
_start:
{
lean_object* v___x_3131_; 
v___x_3131_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_3126_, v_as_3127_, v_i_3128_, v_stop_3129_, v_b_3130_);
return v___x_3131_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___boxed(lean_object* v_00_u03b2_3132_, lean_object* v_00_u03c3_3133_, lean_object* v_00_u03b1_3134_, lean_object* v_ext_3135_, lean_object* v_as_3136_, lean_object* v_i_3137_, lean_object* v_stop_3138_, lean_object* v_b_3139_){
_start:
{
size_t v_i_boxed_3140_; size_t v_stop_boxed_3141_; lean_object* v_res_3142_; 
v_i_boxed_3140_ = lean_unbox_usize(v_i_3137_);
lean_dec(v_i_3137_);
v_stop_boxed_3141_ = lean_unbox_usize(v_stop_3138_);
lean_dec(v_stop_3138_);
v_res_3142_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6(v_00_u03b2_3132_, v_00_u03c3_3133_, v_00_u03b1_3134_, v_ext_3135_, v_as_3136_, v_i_boxed_3140_, v_stop_boxed_3141_, v_b_3139_);
lean_dec_ref(v_as_3136_);
return v_res_3142_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0(lean_object* v_f_3143_, lean_object* v_descr_3144_, lean_object* v_ps_3145_){
_start:
{
lean_object* v_state_3146_; lean_object* v_stateStack_3147_; 
v_state_3146_ = lean_ctor_get(v_ps_3145_, 1);
lean_inc(v_state_3146_);
v_stateStack_3147_ = lean_ctor_get(v_state_3146_, 0);
lean_inc(v_stateStack_3147_);
if (lean_obj_tag(v_stateStack_3147_) == 1)
{
lean_object* v_importedEntries_3148_; lean_object* v___x_3150_; uint8_t v_isShared_3151_; uint8_t v_isSharedCheck_3190_; 
v_importedEntries_3148_ = lean_ctor_get(v_ps_3145_, 0);
v_isSharedCheck_3190_ = !lean_is_exclusive(v_ps_3145_);
if (v_isSharedCheck_3190_ == 0)
{
lean_object* v_unused_3191_; 
v_unused_3191_ = lean_ctor_get(v_ps_3145_, 1);
lean_dec(v_unused_3191_);
v___x_3150_ = v_ps_3145_;
v_isShared_3151_ = v_isSharedCheck_3190_;
goto v_resetjp_3149_;
}
else
{
lean_inc(v_importedEntries_3148_);
lean_dec(v_ps_3145_);
v___x_3150_ = lean_box(0);
v_isShared_3151_ = v_isSharedCheck_3190_;
goto v_resetjp_3149_;
}
v_resetjp_3149_:
{
lean_object* v_scopedEntries_3152_; lean_object* v_newEntries_3153_; lean_object* v___x_3155_; uint8_t v_isShared_3156_; uint8_t v_isSharedCheck_3188_; 
v_scopedEntries_3152_ = lean_ctor_get(v_state_3146_, 1);
v_newEntries_3153_ = lean_ctor_get(v_state_3146_, 2);
v_isSharedCheck_3188_ = !lean_is_exclusive(v_state_3146_);
if (v_isSharedCheck_3188_ == 0)
{
lean_object* v_unused_3189_; 
v_unused_3189_ = lean_ctor_get(v_state_3146_, 0);
lean_dec(v_unused_3189_);
v___x_3155_ = v_state_3146_;
v_isShared_3156_ = v_isSharedCheck_3188_;
goto v_resetjp_3154_;
}
else
{
lean_inc(v_newEntries_3153_);
lean_inc(v_scopedEntries_3152_);
lean_dec(v_state_3146_);
v___x_3155_ = lean_box(0);
v_isShared_3156_ = v_isSharedCheck_3188_;
goto v_resetjp_3154_;
}
v_resetjp_3154_:
{
lean_object* v_head_3157_; lean_object* v_tail_3158_; lean_object* v___x_3160_; uint8_t v_isShared_3161_; uint8_t v_isSharedCheck_3187_; 
v_head_3157_ = lean_ctor_get(v_stateStack_3147_, 0);
v_tail_3158_ = lean_ctor_get(v_stateStack_3147_, 1);
v_isSharedCheck_3187_ = !lean_is_exclusive(v_stateStack_3147_);
if (v_isSharedCheck_3187_ == 0)
{
v___x_3160_ = v_stateStack_3147_;
v_isShared_3161_ = v_isSharedCheck_3187_;
goto v_resetjp_3159_;
}
else
{
lean_inc(v_tail_3158_);
lean_inc(v_head_3157_);
lean_dec(v_stateStack_3147_);
v___x_3160_ = lean_box(0);
v_isShared_3161_ = v_isSharedCheck_3187_;
goto v_resetjp_3159_;
}
v_resetjp_3159_:
{
uint8_t v___y_3163_; uint8_t v_scopeChanged_3185_; 
v_scopeChanged_3185_ = lean_ctor_get_uint8(v_head_3157_, sizeof(void*)*3 + 1);
if (v_scopeChanged_3185_ == 0)
{
uint8_t v___x_3186_; 
v___x_3186_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_3144_);
v___y_3163_ = v___x_3186_;
goto v___jp_3162_;
}
else
{
v___y_3163_ = v_scopeChanged_3185_;
goto v___jp_3162_;
}
v___jp_3162_:
{
lean_object* v___x_3164_; lean_object* v_state_3165_; lean_object* v_activeScopes_3166_; uint8_t v_delimitsLocal_3167_; lean_object* v_scopeChangedDecls_3168_; lean_object* v___x_3170_; uint8_t v_isShared_3171_; uint8_t v_isSharedCheck_3184_; 
v___x_3164_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_3157_, v_f_3143_);
v_state_3165_ = lean_ctor_get(v___x_3164_, 0);
v_activeScopes_3166_ = lean_ctor_get(v___x_3164_, 1);
v_delimitsLocal_3167_ = lean_ctor_get_uint8(v___x_3164_, sizeof(void*)*3);
v_scopeChangedDecls_3168_ = lean_ctor_get(v___x_3164_, 2);
v_isSharedCheck_3184_ = !lean_is_exclusive(v___x_3164_);
if (v_isSharedCheck_3184_ == 0)
{
v___x_3170_ = v___x_3164_;
v_isShared_3171_ = v_isSharedCheck_3184_;
goto v_resetjp_3169_;
}
else
{
lean_inc(v_scopeChangedDecls_3168_);
lean_inc(v_activeScopes_3166_);
lean_inc(v_state_3165_);
lean_dec(v___x_3164_);
v___x_3170_ = lean_box(0);
v_isShared_3171_ = v_isSharedCheck_3184_;
goto v_resetjp_3169_;
}
v_resetjp_3169_:
{
lean_object* v___x_3173_; 
if (v_isShared_3171_ == 0)
{
v___x_3173_ = v___x_3170_;
goto v_reusejp_3172_;
}
else
{
lean_object* v_reuseFailAlloc_3183_; 
v_reuseFailAlloc_3183_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_3183_, 0, v_state_3165_);
lean_ctor_set(v_reuseFailAlloc_3183_, 1, v_activeScopes_3166_);
lean_ctor_set(v_reuseFailAlloc_3183_, 2, v_scopeChangedDecls_3168_);
lean_ctor_set_uint8(v_reuseFailAlloc_3183_, sizeof(void*)*3, v_delimitsLocal_3167_);
v___x_3173_ = v_reuseFailAlloc_3183_;
goto v_reusejp_3172_;
}
v_reusejp_3172_:
{
lean_object* v___x_3175_; 
lean_ctor_set_uint8(v___x_3173_, sizeof(void*)*3 + 1, v___y_3163_);
if (v_isShared_3161_ == 0)
{
lean_ctor_set(v___x_3160_, 0, v___x_3173_);
v___x_3175_ = v___x_3160_;
goto v_reusejp_3174_;
}
else
{
lean_object* v_reuseFailAlloc_3182_; 
v_reuseFailAlloc_3182_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3182_, 0, v___x_3173_);
lean_ctor_set(v_reuseFailAlloc_3182_, 1, v_tail_3158_);
v___x_3175_ = v_reuseFailAlloc_3182_;
goto v_reusejp_3174_;
}
v_reusejp_3174_:
{
lean_object* v___x_3177_; 
if (v_isShared_3156_ == 0)
{
lean_ctor_set(v___x_3155_, 0, v___x_3175_);
v___x_3177_ = v___x_3155_;
goto v_reusejp_3176_;
}
else
{
lean_object* v_reuseFailAlloc_3181_; 
v_reuseFailAlloc_3181_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3181_, 0, v___x_3175_);
lean_ctor_set(v_reuseFailAlloc_3181_, 1, v_scopedEntries_3152_);
lean_ctor_set(v_reuseFailAlloc_3181_, 2, v_newEntries_3153_);
v___x_3177_ = v_reuseFailAlloc_3181_;
goto v_reusejp_3176_;
}
v_reusejp_3176_:
{
lean_object* v___x_3179_; 
if (v_isShared_3151_ == 0)
{
lean_ctor_set(v___x_3150_, 1, v___x_3177_);
v___x_3179_ = v___x_3150_;
goto v_reusejp_3178_;
}
else
{
lean_object* v_reuseFailAlloc_3180_; 
v_reuseFailAlloc_3180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3180_, 0, v_importedEntries_3148_);
lean_ctor_set(v_reuseFailAlloc_3180_, 1, v___x_3177_);
v___x_3179_ = v_reuseFailAlloc_3180_;
goto v_reusejp_3178_;
}
v_reusejp_3178_:
{
return v___x_3179_;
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
lean_object* v_importedEntries_3192_; lean_object* v___x_3194_; uint8_t v_isShared_3195_; uint8_t v_isSharedCheck_3199_; 
lean_dec(v_stateStack_3147_);
lean_dec(v_f_3143_);
v_importedEntries_3192_ = lean_ctor_get(v_ps_3145_, 0);
v_isSharedCheck_3199_ = !lean_is_exclusive(v_ps_3145_);
if (v_isSharedCheck_3199_ == 0)
{
lean_object* v_unused_3200_; 
v_unused_3200_ = lean_ctor_get(v_ps_3145_, 1);
lean_dec(v_unused_3200_);
v___x_3194_ = v_ps_3145_;
v_isShared_3195_ = v_isSharedCheck_3199_;
goto v_resetjp_3193_;
}
else
{
lean_inc(v_importedEntries_3192_);
lean_dec(v_ps_3145_);
v___x_3194_ = lean_box(0);
v_isShared_3195_ = v_isSharedCheck_3199_;
goto v_resetjp_3193_;
}
v_resetjp_3193_:
{
lean_object* v___x_3197_; 
if (v_isShared_3195_ == 0)
{
v___x_3197_ = v___x_3194_;
goto v_reusejp_3196_;
}
else
{
lean_object* v_reuseFailAlloc_3198_; 
v_reuseFailAlloc_3198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3198_, 0, v_importedEntries_3192_);
lean_ctor_set(v_reuseFailAlloc_3198_, 1, v_state_3146_);
v___x_3197_ = v_reuseFailAlloc_3198_;
goto v_reusejp_3196_;
}
v_reusejp_3196_:
{
return v___x_3197_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0___boxed(lean_object* v_f_3201_, lean_object* v_descr_3202_, lean_object* v_ps_3203_){
_start:
{
lean_object* v_res_3204_; 
v_res_3204_ = l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0(v_f_3201_, v_descr_3202_, v_ps_3203_);
lean_dec_ref(v_descr_3202_);
return v_res_3204_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg(lean_object* v_ext_3205_, lean_object* v_env_3206_, lean_object* v_f_3207_){
_start:
{
lean_object* v_ext_3208_; lean_object* v_toEnvExtension_3209_; lean_object* v_descr_3210_; lean_object* v_asyncMode_3211_; uint8_t v_logWrites_3212_; lean_object* v___f_3213_; lean_object* v___x_3214_; uint8_t v___x_3215_; 
v_ext_3208_ = lean_ctor_get(v_ext_3205_, 1);
v_toEnvExtension_3209_ = lean_ctor_get(v_ext_3208_, 0);
lean_inc_ref(v_toEnvExtension_3209_);
v_descr_3210_ = lean_ctor_get(v_ext_3205_, 0);
lean_inc_ref(v_descr_3210_);
lean_dec_ref(v_ext_3205_);
v_asyncMode_3211_ = lean_ctor_get(v_toEnvExtension_3209_, 2);
lean_inc(v_asyncMode_3211_);
v_logWrites_3212_ = lean_ctor_get_uint8(v_toEnvExtension_3209_, sizeof(void*)*6);
v___f_3213_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3213_, 0, v_f_3207_);
lean_closure_set(v___f_3213_, 1, v_descr_3210_);
v___x_3214_ = lean_box(0);
v___x_3215_ = 1;
if (v_logWrites_3212_ == 0)
{
lean_object* v___x_3216_; 
v___x_3216_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3209_, v_env_3206_, v___f_3213_, v_asyncMode_3211_, v___x_3214_, v___x_3215_);
lean_dec(v_asyncMode_3211_);
return v___x_3216_;
}
else
{
lean_object* v___x_3217_; lean_object* v___x_3218_; 
lean_inc_ref(v_toEnvExtension_3209_);
v___x_3217_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3209_, v_env_3206_);
lean_dec_ref(v_env_3206_);
v___x_3218_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3209_, v___x_3217_, v___f_3213_, v_asyncMode_3211_, v___x_3214_, v___x_3215_);
lean_dec(v_asyncMode_3211_);
return v___x_3218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState(lean_object* v_00_u03b1_3219_, lean_object* v_00_u03b2_3220_, lean_object* v_00_u03c3_3221_, lean_object* v_ext_3222_, lean_object* v_env_3223_, lean_object* v_f_3224_){
_start:
{
lean_object* v___x_3225_; 
v___x_3225_ = l_Lean_ScopedEnvExtension_modifyState___redArg(v_ext_3222_, v_env_3223_, v_f_3224_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__0(lean_object* v_toPure_3226_, lean_object* v_____s_3227_){
_start:
{
lean_object* v___x_3228_; lean_object* v___x_3229_; 
v___x_3228_ = lean_box(0);
v___x_3229_ = lean_apply_2(v_toPure_3226_, lean_box(0), v___x_3228_);
return v___x_3229_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__1(lean_object* v___x_3230_, lean_object* v_toPure_3231_, lean_object* v_r_3232_){
_start:
{
lean_object* v___x_3233_; lean_object* v___x_3234_; 
v___x_3233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3233_, 0, v___x_3230_);
v___x_3234_ = lean_apply_2(v_toPure_3231_, lean_box(0), v___x_3233_);
return v___x_3234_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__2(lean_object* v_inst_3235_, lean_object* v_toBind_3236_, lean_object* v___f_3237_, lean_object* v_a_3238_, lean_object* v_x_3239_, lean_object* v___y_3240_){
_start:
{
lean_object* v_modifyEnv_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; 
v_modifyEnv_3241_ = lean_ctor_get(v_inst_3235_, 1);
lean_inc(v_modifyEnv_3241_);
lean_dec_ref(v_inst_3235_);
v___x_3242_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_pushScope), 5, 4);
lean_closure_set(v___x_3242_, 0, lean_box(0));
lean_closure_set(v___x_3242_, 1, lean_box(0));
lean_closure_set(v___x_3242_, 2, lean_box(0));
lean_closure_set(v___x_3242_, 3, v_a_3238_);
v___x_3243_ = lean_apply_1(v_modifyEnv_3241_, v___x_3242_);
v___x_3244_ = lean_apply_4(v_toBind_3236_, lean_box(0), lean_box(0), v___x_3243_, v___f_3237_);
return v___x_3244_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__3(lean_object* v_toPure_3245_, lean_object* v_inst_3246_, lean_object* v_toBind_3247_, lean_object* v_inst_3248_, lean_object* v___f_3249_, lean_object* v_____do__lift_3250_){
_start:
{
lean_object* v___x_3251_; lean_object* v___f_3252_; lean_object* v___f_3253_; size_t v_sz_3254_; size_t v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; 
v___x_3251_ = lean_box(0);
v___f_3252_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3252_, 0, v___x_3251_);
lean_closure_set(v___f_3252_, 1, v_toPure_3245_);
lean_inc(v_toBind_3247_);
v___f_3253_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__2), 6, 3);
lean_closure_set(v___f_3253_, 0, v_inst_3246_);
lean_closure_set(v___f_3253_, 1, v_toBind_3247_);
lean_closure_set(v___f_3253_, 2, v___f_3252_);
v_sz_3254_ = lean_array_size(v_____do__lift_3250_);
v___x_3255_ = ((size_t)0ULL);
v___x_3256_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3248_, v_____do__lift_3250_, v___f_3253_, v_sz_3254_, v___x_3255_, v___x_3251_);
v___x_3257_ = lean_apply_4(v_toBind_3247_, lean_box(0), lean_box(0), v___x_3256_, v___f_3249_);
return v___x_3257_;
}
}
static lean_object* _init_l_Lean_pushScope___redArg___closed__0(void){
_start:
{
lean_object* v___x_3258_; lean_object* v___x_3259_; 
v___x_3258_ = l_Lean_scopedEnvExtensionsRef;
v___x_3259_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3259_, 0, lean_box(0));
lean_closure_set(v___x_3259_, 1, lean_box(0));
lean_closure_set(v___x_3259_, 2, v___x_3258_);
return v___x_3259_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg(lean_object* v_inst_3260_, lean_object* v_inst_3261_, lean_object* v_inst_3262_){
_start:
{
lean_object* v_toApplicative_3263_; lean_object* v_toBind_3264_; lean_object* v_toPure_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___f_3268_; lean_object* v___f_3269_; lean_object* v___x_3270_; 
v_toApplicative_3263_ = lean_ctor_get(v_inst_3260_, 0);
v_toBind_3264_ = lean_ctor_get(v_inst_3260_, 1);
lean_inc_n(v_toBind_3264_, 2);
v_toPure_3265_ = lean_ctor_get(v_toApplicative_3263_, 1);
lean_inc_n(v_toPure_3265_, 2);
v___x_3266_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3267_ = lean_apply_2(v_inst_3262_, lean_box(0), v___x_3266_);
v___f_3268_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3268_, 0, v_toPure_3265_);
v___f_3269_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__3), 6, 5);
lean_closure_set(v___f_3269_, 0, v_toPure_3265_);
lean_closure_set(v___f_3269_, 1, v_inst_3261_);
lean_closure_set(v___f_3269_, 2, v_toBind_3264_);
lean_closure_set(v___f_3269_, 3, v_inst_3260_);
lean_closure_set(v___f_3269_, 4, v___f_3268_);
v___x_3270_ = lean_apply_4(v_toBind_3264_, lean_box(0), lean_box(0), v___x_3267_, v___f_3269_);
return v___x_3270_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope(lean_object* v_m_3271_, lean_object* v_inst_3272_, lean_object* v_inst_3273_, lean_object* v_inst_3274_){
_start:
{
lean_object* v___x_3275_; 
v___x_3275_ = l_Lean_pushScope___redArg(v_inst_3272_, v_inst_3273_, v_inst_3274_);
return v___x_3275_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope___redArg___lam__2(lean_object* v_inst_3276_, lean_object* v_toBind_3277_, lean_object* v___f_3278_, lean_object* v_a_3279_, lean_object* v_x_3280_, lean_object* v___y_3281_){
_start:
{
lean_object* v_modifyEnv_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; 
v_modifyEnv_3282_ = lean_ctor_get(v_inst_3276_, 1);
lean_inc(v_modifyEnv_3282_);
lean_dec_ref(v_inst_3276_);
v___x_3283_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_popScope), 5, 4);
lean_closure_set(v___x_3283_, 0, lean_box(0));
lean_closure_set(v___x_3283_, 1, lean_box(0));
lean_closure_set(v___x_3283_, 2, lean_box(0));
lean_closure_set(v___x_3283_, 3, v_a_3279_);
v___x_3284_ = lean_apply_1(v_modifyEnv_3282_, v___x_3283_);
v___x_3285_ = lean_apply_4(v_toBind_3277_, lean_box(0), lean_box(0), v___x_3284_, v___f_3278_);
return v___x_3285_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope___redArg___lam__0(lean_object* v_toPure_3286_, lean_object* v_inst_3287_, lean_object* v_toBind_3288_, lean_object* v_inst_3289_, lean_object* v___f_3290_, lean_object* v_____do__lift_3291_){
_start:
{
lean_object* v___x_3292_; lean_object* v___f_3293_; lean_object* v___f_3294_; size_t v_sz_3295_; size_t v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; 
v___x_3292_ = lean_box(0);
v___f_3293_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3293_, 0, v___x_3292_);
lean_closure_set(v___f_3293_, 1, v_toPure_3286_);
lean_inc(v_toBind_3288_);
v___f_3294_ = lean_alloc_closure((void*)(l_Lean_popScope___redArg___lam__2), 6, 3);
lean_closure_set(v___f_3294_, 0, v_inst_3287_);
lean_closure_set(v___f_3294_, 1, v_toBind_3288_);
lean_closure_set(v___f_3294_, 2, v___f_3293_);
v_sz_3295_ = lean_array_size(v_____do__lift_3291_);
v___x_3296_ = ((size_t)0ULL);
v___x_3297_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3289_, v_____do__lift_3291_, v___f_3294_, v_sz_3295_, v___x_3296_, v___x_3292_);
v___x_3298_ = lean_apply_4(v_toBind_3288_, lean_box(0), lean_box(0), v___x_3297_, v___f_3290_);
return v___x_3298_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope___redArg(lean_object* v_inst_3299_, lean_object* v_inst_3300_, lean_object* v_inst_3301_){
_start:
{
lean_object* v_toApplicative_3302_; lean_object* v_toBind_3303_; lean_object* v_toPure_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; lean_object* v___f_3307_; lean_object* v___f_3308_; lean_object* v___x_3309_; 
v_toApplicative_3302_ = lean_ctor_get(v_inst_3299_, 0);
v_toBind_3303_ = lean_ctor_get(v_inst_3299_, 1);
lean_inc_n(v_toBind_3303_, 2);
v_toPure_3304_ = lean_ctor_get(v_toApplicative_3302_, 1);
lean_inc_n(v_toPure_3304_, 2);
v___x_3305_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3306_ = lean_apply_2(v_inst_3301_, lean_box(0), v___x_3305_);
v___f_3307_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3307_, 0, v_toPure_3304_);
v___f_3308_ = lean_alloc_closure((void*)(l_Lean_popScope___redArg___lam__0), 6, 5);
lean_closure_set(v___f_3308_, 0, v_toPure_3304_);
lean_closure_set(v___f_3308_, 1, v_inst_3300_);
lean_closure_set(v___f_3308_, 2, v_toBind_3303_);
lean_closure_set(v___f_3308_, 3, v_inst_3299_);
lean_closure_set(v___f_3308_, 4, v___f_3307_);
v___x_3309_ = lean_apply_4(v_toBind_3303_, lean_box(0), lean_box(0), v___x_3306_, v___f_3308_);
return v___x_3309_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope(lean_object* v_m_3310_, lean_object* v_inst_3311_, lean_object* v_inst_3312_, lean_object* v_inst_3313_){
_start:
{
lean_object* v___x_3314_; 
v___x_3314_ = l_Lean_popScope___redArg(v_inst_3311_, v_inst_3312_, v_inst_3313_);
return v___x_3314_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__2(lean_object* v_a_3315_, lean_object* v_depth_3316_, lean_object* v_x_3317_){
_start:
{
lean_object* v___x_3318_; 
v___x_3318_ = l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(v_a_3315_, v_x_3317_, v_depth_3316_);
return v___x_3318_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__0(lean_object* v_inst_3319_, lean_object* v_depth_3320_, lean_object* v_toBind_3321_, lean_object* v___f_3322_, lean_object* v_a_3323_, lean_object* v_x_3324_, lean_object* v___y_3325_){
_start:
{
lean_object* v_modifyEnv_3326_; lean_object* v___f_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; 
v_modifyEnv_3326_ = lean_ctor_get(v_inst_3319_, 1);
lean_inc(v_modifyEnv_3326_);
lean_dec_ref(v_inst_3319_);
v___f_3327_ = lean_alloc_closure((void*)(l_Lean_setDelimitsLocal___redArg___lam__2), 3, 2);
lean_closure_set(v___f_3327_, 0, v_a_3323_);
lean_closure_set(v___f_3327_, 1, v_depth_3320_);
v___x_3328_ = lean_apply_1(v_modifyEnv_3326_, v___f_3327_);
v___x_3329_ = lean_apply_4(v_toBind_3321_, lean_box(0), lean_box(0), v___x_3328_, v___f_3322_);
return v___x_3329_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__1(lean_object* v_toPure_3330_, lean_object* v_inst_3331_, lean_object* v_depth_3332_, lean_object* v_toBind_3333_, lean_object* v_inst_3334_, lean_object* v___f_3335_, lean_object* v_____do__lift_3336_){
_start:
{
lean_object* v___x_3337_; lean_object* v___f_3338_; lean_object* v___f_3339_; size_t v_sz_3340_; size_t v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; 
v___x_3337_ = lean_box(0);
v___f_3338_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3338_, 0, v___x_3337_);
lean_closure_set(v___f_3338_, 1, v_toPure_3330_);
lean_inc(v_toBind_3333_);
v___f_3339_ = lean_alloc_closure((void*)(l_Lean_setDelimitsLocal___redArg___lam__0), 7, 4);
lean_closure_set(v___f_3339_, 0, v_inst_3331_);
lean_closure_set(v___f_3339_, 1, v_depth_3332_);
lean_closure_set(v___f_3339_, 2, v_toBind_3333_);
lean_closure_set(v___f_3339_, 3, v___f_3338_);
v_sz_3340_ = lean_array_size(v_____do__lift_3336_);
v___x_3341_ = ((size_t)0ULL);
v___x_3342_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3334_, v_____do__lift_3336_, v___f_3339_, v_sz_3340_, v___x_3341_, v___x_3337_);
v___x_3343_ = lean_apply_4(v_toBind_3333_, lean_box(0), lean_box(0), v___x_3342_, v___f_3335_);
return v___x_3343_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg(lean_object* v_inst_3344_, lean_object* v_inst_3345_, lean_object* v_inst_3346_, lean_object* v_depth_3347_){
_start:
{
lean_object* v_toApplicative_3348_; lean_object* v_toBind_3349_; lean_object* v_toPure_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___f_3353_; lean_object* v___f_3354_; lean_object* v___x_3355_; 
v_toApplicative_3348_ = lean_ctor_get(v_inst_3344_, 0);
v_toBind_3349_ = lean_ctor_get(v_inst_3344_, 1);
lean_inc_n(v_toBind_3349_, 2);
v_toPure_3350_ = lean_ctor_get(v_toApplicative_3348_, 1);
lean_inc_n(v_toPure_3350_, 2);
v___x_3351_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3352_ = lean_apply_2(v_inst_3346_, lean_box(0), v___x_3351_);
v___f_3353_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3353_, 0, v_toPure_3350_);
v___f_3354_ = lean_alloc_closure((void*)(l_Lean_setDelimitsLocal___redArg___lam__1), 7, 6);
lean_closure_set(v___f_3354_, 0, v_toPure_3350_);
lean_closure_set(v___f_3354_, 1, v_inst_3345_);
lean_closure_set(v___f_3354_, 2, v_depth_3347_);
lean_closure_set(v___f_3354_, 3, v_toBind_3349_);
lean_closure_set(v___f_3354_, 4, v_inst_3344_);
lean_closure_set(v___f_3354_, 5, v___f_3353_);
v___x_3355_ = lean_apply_4(v_toBind_3349_, lean_box(0), lean_box(0), v___x_3352_, v___f_3354_);
return v___x_3355_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal(lean_object* v_m_3356_, lean_object* v_inst_3357_, lean_object* v_inst_3358_, lean_object* v_inst_3359_, lean_object* v_depth_3360_){
_start:
{
lean_object* v___x_3361_; 
v___x_3361_ = l_Lean_setDelimitsLocal___redArg(v_inst_3357_, v_inst_3358_, v_inst_3359_, v_depth_3360_);
return v___x_3361_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__2(lean_object* v_a_3362_, lean_object* v_namespaceName_3363_, lean_object* v_x_3364_){
_start:
{
lean_object* v___x_3365_; 
v___x_3365_ = l_Lean_ScopedEnvExtension_activateScoped___redArg(v_a_3362_, v_x_3364_, v_namespaceName_3363_);
return v___x_3365_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__0(lean_object* v_inst_3366_, lean_object* v_namespaceName_3367_, lean_object* v_toBind_3368_, lean_object* v___f_3369_, lean_object* v_a_3370_, lean_object* v_x_3371_, lean_object* v___y_3372_){
_start:
{
lean_object* v_modifyEnv_3373_; lean_object* v___f_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; 
v_modifyEnv_3373_ = lean_ctor_get(v_inst_3366_, 1);
lean_inc(v_modifyEnv_3373_);
lean_dec_ref(v_inst_3366_);
v___f_3374_ = lean_alloc_closure((void*)(l_Lean_activateScoped___redArg___lam__2), 3, 2);
lean_closure_set(v___f_3374_, 0, v_a_3370_);
lean_closure_set(v___f_3374_, 1, v_namespaceName_3367_);
v___x_3375_ = lean_apply_1(v_modifyEnv_3373_, v___f_3374_);
v___x_3376_ = lean_apply_4(v_toBind_3368_, lean_box(0), lean_box(0), v___x_3375_, v___f_3369_);
return v___x_3376_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__1(lean_object* v_toPure_3377_, lean_object* v_inst_3378_, lean_object* v_namespaceName_3379_, lean_object* v_toBind_3380_, lean_object* v_inst_3381_, lean_object* v___f_3382_, lean_object* v_____do__lift_3383_){
_start:
{
lean_object* v___x_3384_; lean_object* v___f_3385_; lean_object* v___f_3386_; size_t v_sz_3387_; size_t v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; 
v___x_3384_ = lean_box(0);
v___f_3385_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3385_, 0, v___x_3384_);
lean_closure_set(v___f_3385_, 1, v_toPure_3377_);
lean_inc(v_toBind_3380_);
v___f_3386_ = lean_alloc_closure((void*)(l_Lean_activateScoped___redArg___lam__0), 7, 4);
lean_closure_set(v___f_3386_, 0, v_inst_3378_);
lean_closure_set(v___f_3386_, 1, v_namespaceName_3379_);
lean_closure_set(v___f_3386_, 2, v_toBind_3380_);
lean_closure_set(v___f_3386_, 3, v___f_3385_);
v_sz_3387_ = lean_array_size(v_____do__lift_3383_);
v___x_3388_ = ((size_t)0ULL);
v___x_3389_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3381_, v_____do__lift_3383_, v___f_3386_, v_sz_3387_, v___x_3388_, v___x_3384_);
v___x_3390_ = lean_apply_4(v_toBind_3380_, lean_box(0), lean_box(0), v___x_3389_, v___f_3382_);
return v___x_3390_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg(lean_object* v_inst_3391_, lean_object* v_inst_3392_, lean_object* v_inst_3393_, lean_object* v_namespaceName_3394_){
_start:
{
lean_object* v_toApplicative_3395_; lean_object* v_toBind_3396_; lean_object* v_toPure_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___f_3400_; lean_object* v___f_3401_; lean_object* v___x_3402_; 
v_toApplicative_3395_ = lean_ctor_get(v_inst_3391_, 0);
v_toBind_3396_ = lean_ctor_get(v_inst_3391_, 1);
lean_inc_n(v_toBind_3396_, 2);
v_toPure_3397_ = lean_ctor_get(v_toApplicative_3395_, 1);
lean_inc_n(v_toPure_3397_, 2);
v___x_3398_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3399_ = lean_apply_2(v_inst_3393_, lean_box(0), v___x_3398_);
v___f_3400_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3400_, 0, v_toPure_3397_);
v___f_3401_ = lean_alloc_closure((void*)(l_Lean_activateScoped___redArg___lam__1), 7, 6);
lean_closure_set(v___f_3401_, 0, v_toPure_3397_);
lean_closure_set(v___f_3401_, 1, v_inst_3392_);
lean_closure_set(v___f_3401_, 2, v_namespaceName_3394_);
lean_closure_set(v___f_3401_, 3, v_toBind_3396_);
lean_closure_set(v___f_3401_, 4, v_inst_3391_);
lean_closure_set(v___f_3401_, 5, v___f_3400_);
v___x_3402_ = lean_apply_4(v_toBind_3396_, lean_box(0), lean_box(0), v___x_3399_, v___f_3401_);
return v___x_3402_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped(lean_object* v_m_3403_, lean_object* v_inst_3404_, lean_object* v_inst_3405_, lean_object* v_inst_3406_, lean_object* v_namespaceName_3407_){
_start:
{
lean_object* v___x_3408_; 
v___x_3408_ = l_Lean_activateScoped___redArg(v_inst_3404_, v_inst_3405_, v_inst_3406_, v_namespaceName_3407_);
return v___x_3408_;
}
}
static lean_object* _init_l_Lean_SimpleScopedEnvExtension_Descr_name___autoParam(void){
_start:
{
lean_object* v___x_3409_; 
v___x_3409_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28);
return v___x_3409_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0(lean_object* v___y_3410_){
_start:
{
lean_inc(v___y_3410_);
return v___y_3410_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0___boxed(lean_object* v___y_3411_){
_start:
{
lean_object* v_res_3412_; 
v_res_3412_ = l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0(v___y_3411_);
lean_dec(v___y_3411_);
return v_res_3412_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1(lean_object* v_x_3413_, lean_object* v_a_3414_, lean_object* v___y_3415_){
_start:
{
lean_object* v___x_3417_; 
v___x_3417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3417_, 0, v_a_3414_);
return v___x_3417_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1___boxed(lean_object* v_x_3418_, lean_object* v_a_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_){
_start:
{
lean_object* v_res_3422_; 
v_res_3422_ = l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1(v_x_3418_, v_a_3419_, v___y_3420_);
lean_dec_ref(v___y_3420_);
lean_dec(v_x_3418_);
return v_res_3422_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2(lean_object* v_initial_3423_){
_start:
{
lean_object* v___x_3425_; 
v___x_3425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3425_, 0, v_initial_3423_);
return v___x_3425_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2___boxed(lean_object* v_initial_3426_, lean_object* v___y_3427_){
_start:
{
lean_object* v_res_3428_; 
v_res_3428_ = l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2(v_initial_3426_);
return v_res_3428_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg(lean_object* v_descr_3431_){
_start:
{
lean_object* v_name_3433_; lean_object* v_addEntry_3434_; lean_object* v_addImportedEntry_3435_; lean_object* v_initial_3436_; lean_object* v_finalizeImport_3437_; lean_object* v_exportEntry_x3f_3438_; uint8_t v_trackGen_3439_; uint8_t v_logWrites_3440_; lean_object* v_entryDecl_x3f_3441_; lean_object* v_importGlobals_x3f_3442_; lean_object* v___f_3443_; lean_object* v___f_3444_; lean_object* v___f_3445_; 
v_name_3433_ = lean_ctor_get(v_descr_3431_, 0);
lean_inc(v_name_3433_);
v_addEntry_3434_ = lean_ctor_get(v_descr_3431_, 1);
lean_inc(v_addEntry_3434_);
v_addImportedEntry_3435_ = lean_ctor_get(v_descr_3431_, 2);
lean_inc(v_addImportedEntry_3435_);
v_initial_3436_ = lean_ctor_get(v_descr_3431_, 3);
lean_inc_n(v_initial_3436_, 2);
v_finalizeImport_3437_ = lean_ctor_get(v_descr_3431_, 4);
lean_inc(v_finalizeImport_3437_);
v_exportEntry_x3f_3438_ = lean_ctor_get(v_descr_3431_, 5);
lean_inc_ref(v_exportEntry_x3f_3438_);
v_trackGen_3439_ = lean_ctor_get_uint8(v_descr_3431_, sizeof(void*)*8);
v_logWrites_3440_ = lean_ctor_get_uint8(v_descr_3431_, sizeof(void*)*8 + 1);
v_entryDecl_x3f_3441_ = lean_ctor_get(v_descr_3431_, 6);
lean_inc(v_entryDecl_x3f_3441_);
v_importGlobals_x3f_3442_ = lean_ctor_get(v_descr_3431_, 7);
lean_inc(v_importGlobals_x3f_3442_);
lean_dec_ref(v_descr_3431_);
v___f_3443_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtension___redArg___closed__0));
v___f_3444_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtension___redArg___closed__1));
v___f_3445_ = lean_alloc_closure((void*)(l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_3445_, 0, v_initial_3436_);
if (!lean_is_scalar(v_importGlobals_x3f_3442_))
{
lean_object* v_val_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; 
lean_dec(v_initial_3436_);
v_val_3450_ = lean_ctor_get(v_importGlobals_x3f_3442_, 0);
lean_inc(v_val_3450_);
lean_dec_ref_known(v_importGlobals_x3f_3442_, 1);
v___x_3451_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_3451_, 0, v_name_3433_);
lean_ctor_set(v___x_3451_, 1, v___f_3445_);
lean_ctor_set(v___x_3451_, 2, v___f_3444_);
lean_ctor_set(v___x_3451_, 3, v___f_3443_);
lean_ctor_set(v___x_3451_, 4, v_addEntry_3434_);
lean_ctor_set(v___x_3451_, 5, v_addImportedEntry_3435_);
lean_ctor_set(v___x_3451_, 6, v_finalizeImport_3437_);
lean_ctor_set(v___x_3451_, 7, v_exportEntry_x3f_3438_);
lean_ctor_set(v___x_3451_, 8, v_entryDecl_x3f_3441_);
lean_ctor_set(v___x_3451_, 9, v_val_3450_);
lean_ctor_set_uint8(v___x_3451_, sizeof(void*)*10, v_trackGen_3439_);
lean_ctor_set_uint8(v___x_3451_, sizeof(void*)*10 + 1, v_logWrites_3440_);
v___x_3452_ = l_Lean_registerScopedEnvExtension___redArg(v___x_3451_);
return v___x_3452_;
}
else
{
lean_object* v___x_3446_; lean_object* v_coreDescr_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; 
lean_inc_n(v_addImportedEntry_3435_, 2);
lean_inc_ref(v___f_3445_);
v___x_3446_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addImportedGlobals___boxed), 9, 6);
lean_closure_set(v___x_3446_, 0, lean_box(0));
lean_closure_set(v___x_3446_, 1, lean_box(0));
lean_closure_set(v___x_3446_, 2, lean_box(0));
lean_closure_set(v___x_3446_, 3, v___f_3445_);
lean_closure_set(v___x_3446_, 4, v___f_3444_);
lean_closure_set(v___x_3446_, 5, v_addImportedEntry_3435_);
lean_inc(v_finalizeImport_3437_);
v_coreDescr_3447_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_coreDescr_3447_, 0, v_name_3433_);
lean_ctor_set(v_coreDescr_3447_, 1, v___f_3445_);
lean_ctor_set(v_coreDescr_3447_, 2, v___f_3444_);
lean_ctor_set(v_coreDescr_3447_, 3, v___f_3443_);
lean_ctor_set(v_coreDescr_3447_, 4, v_addEntry_3434_);
lean_ctor_set(v_coreDescr_3447_, 5, v_addImportedEntry_3435_);
lean_ctor_set(v_coreDescr_3447_, 6, v_finalizeImport_3437_);
lean_ctor_set(v_coreDescr_3447_, 7, v_exportEntry_x3f_3438_);
lean_ctor_set(v_coreDescr_3447_, 8, v_entryDecl_x3f_3441_);
lean_ctor_set(v_coreDescr_3447_, 9, v___x_3446_);
lean_ctor_set_uint8(v_coreDescr_3447_, sizeof(void*)*10, v_trackGen_3439_);
lean_ctor_set_uint8(v_coreDescr_3447_, sizeof(void*)*10 + 1, v_logWrites_3440_);
v___x_3448_ = lean_alloc_closure((void*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___boxed), 8, 5);
lean_closure_set(v___x_3448_, 0, lean_box(0));
lean_closure_set(v___x_3448_, 1, lean_box(0));
lean_closure_set(v___x_3448_, 2, v_initial_3436_);
lean_closure_set(v___x_3448_, 3, v_addImportedEntry_3435_);
lean_closure_set(v___x_3448_, 4, v_finalizeImport_3437_);
v___x_3449_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_coreDescr_3447_, v___x_3448_);
return v___x_3449_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___boxed(lean_object* v_descr_3453_, lean_object* v_a_3454_){
_start:
{
lean_object* v_res_3455_; 
v_res_3455_ = l_Lean_registerSimpleScopedEnvExtension___redArg(v_descr_3453_);
return v_res_3455_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension(lean_object* v_00_u03b1_3456_, lean_object* v_00_u03c3_3457_, lean_object* v_descr_3458_){
_start:
{
lean_object* v___x_3460_; 
v___x_3460_ = l_Lean_registerSimpleScopedEnvExtension___redArg(v_descr_3458_);
return v___x_3460_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___boxed(lean_object* v_00_u03b1_3461_, lean_object* v_00_u03c3_3462_, lean_object* v_descr_3463_, lean_object* v_a_3464_){
_start:
{
lean_object* v_res_3465_; 
v_res_3465_ = l_Lean_registerSimpleScopedEnvExtension(v_00_u03b1_3461_, v_00_u03c3_3462_, v_descr_3463_);
return v_res_3465_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg(lean_object* v_summary_x3f_3466_){
_start:
{
lean_inc(v_summary_x3f_3466_);
return v_summary_x3f_3466_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg___boxed(lean_object* v_summary_x3f_3467_){
_start:
{
lean_object* v_res_3468_; 
v_res_3468_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg(v_summary_x3f_3467_);
lean_dec(v_summary_x3f_3467_);
return v_res_3468_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1(lean_object* v_00_u03b9_3469_, lean_object* v_summary_x3f_3470_){
_start:
{
lean_inc(v_summary_x3f_3470_);
return v_summary_x3f_3470_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___boxed(lean_object* v_00_u03b9_3471_, lean_object* v_summary_x3f_3472_){
_start:
{
lean_object* v_res_3473_; 
v_res_3473_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1(v_00_u03b9_3471_, v_summary_x3f_3472_);
lean_dec(v_summary_x3f_3472_);
return v_res_3473_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__0(lean_object* v_s_3474_, lean_object* v_x_3475_){
_start:
{
return v_s_3474_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__1(lean_object* v_x_3476_){
_start:
{
lean_object* v___x_3477_; 
v___x_3477_ = lean_box(0);
return v___x_3477_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2(lean_object* v_x_3480_){
_start:
{
lean_object* v___x_3481_; 
v___x_3481_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0));
return v___x_3481_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0(lean_object* v_summaryName_3485_, lean_object* v_as_3486_, size_t v_sz_3487_, size_t v_i_3488_, lean_object* v_b_3489_){
_start:
{
uint8_t v___x_3490_; 
v___x_3490_ = lean_usize_dec_lt(v_i_3488_, v_sz_3487_);
if (v___x_3490_ == 0)
{
lean_inc_ref(v_b_3489_);
return v_b_3489_;
}
else
{
lean_object* v_a_3491_; lean_object* v_name_3492_; lean_object* v___x_3493_; uint8_t v___x_3494_; 
v_a_3491_ = lean_array_uget_borrowed(v_as_3486_, v_i_3488_);
v_name_3492_ = lean_ctor_get(v_a_3491_, 1);
v___x_3493_ = lean_box(0);
v___x_3494_ = lean_name_eq(v_name_3492_, v_summaryName_3485_);
if (v___x_3494_ == 0)
{
lean_object* v___x_3495_; size_t v___x_3496_; size_t v___x_3497_; 
v___x_3495_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___closed__0));
v___x_3496_ = ((size_t)1ULL);
v___x_3497_ = lean_usize_add(v_i_3488_, v___x_3496_);
v_i_3488_ = v___x_3497_;
v_b_3489_ = v___x_3495_;
goto _start;
}
else
{
lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; 
lean_inc(v_a_3491_);
v___x_3499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3499_, 0, v_a_3491_);
v___x_3500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3500_, 0, v___x_3499_);
v___x_3501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3501_, 0, v___x_3500_);
lean_ctor_set(v___x_3501_, 1, v___x_3493_);
return v___x_3501_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___boxed(lean_object* v_summaryName_3502_, lean_object* v_as_3503_, lean_object* v_sz_3504_, lean_object* v_i_3505_, lean_object* v_b_3506_){
_start:
{
size_t v_sz_boxed_3507_; size_t v_i_boxed_3508_; lean_object* v_res_3509_; 
v_sz_boxed_3507_ = lean_unbox_usize(v_sz_3504_);
lean_dec(v_sz_3504_);
v_i_boxed_3508_ = lean_unbox_usize(v_i_3505_);
lean_dec(v_i_3505_);
v_res_3509_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0(v_summaryName_3502_, v_as_3503_, v_sz_boxed_3507_, v_i_boxed_3508_, v_b_3506_);
lean_dec_ref(v_b_3506_);
lean_dec_ref(v_as_3503_);
lean_dec(v_summaryName_3502_);
return v_res_3509_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_3510_; 
v___x_3510_ = l_Array_instInhabited___redArg();
return v___x_3510_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(lean_object* v___x_3514_, size_t v_sz_3515_, size_t v_i_3516_, lean_object* v_bs_3517_){
_start:
{
uint8_t v___x_3518_; 
v___x_3518_ = lean_usize_dec_lt(v_i_3516_, v_sz_3515_);
if (v___x_3518_ == 0)
{
return v_bs_3517_;
}
else
{
lean_object* v___x_3519_; lean_object* v_v_3520_; lean_object* v___x_3521_; lean_object* v_bs_x27_3522_; lean_object* v___y_3524_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; uint8_t v___x_3532_; 
v___x_3519_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0);
v_v_3520_ = lean_array_uget(v_bs_3517_, v_i_3516_);
v___x_3521_ = lean_unsigned_to_nat(0u);
v_bs_x27_3522_ = lean_array_uset(v_bs_3517_, v_i_3516_, v___x_3521_);
v___x_3529_ = lean_usize_to_nat(v_i_3516_);
v___x_3530_ = lean_array_get_borrowed(v___x_3519_, v___x_3514_, v___x_3529_);
lean_dec(v___x_3529_);
v___x_3531_ = lean_array_get_size(v___x_3530_);
v___x_3532_ = lean_nat_dec_lt(v___x_3521_, v___x_3531_);
if (v___x_3532_ == 0)
{
lean_object* v___x_3533_; uint8_t v___x_3534_; 
v___x_3533_ = lean_array_get_size(v_v_3520_);
v___x_3534_ = lean_nat_dec_eq(v___x_3533_, v___x_3521_);
if (v___x_3534_ == 0)
{
lean_object* v___x_3535_; lean_object* v___x_3536_; 
v___x_3535_ = lean_box(0);
v___x_3536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3536_, 0, v___x_3535_);
lean_ctor_set(v___x_3536_, 1, v_v_3520_);
v___y_3524_ = v___x_3536_;
goto v___jp_3523_;
}
else
{
lean_object* v___x_3537_; 
lean_dec(v_v_3520_);
v___x_3537_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__1));
v___y_3524_ = v___x_3537_;
goto v___jp_3523_;
}
}
else
{
lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; 
v___x_3538_ = lean_array_fget_borrowed(v___x_3530_, v___x_3521_);
lean_inc(v___x_3538_);
v___x_3539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3539_, 0, v___x_3538_);
v___x_3540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3540_, 0, v___x_3539_);
lean_ctor_set(v___x_3540_, 1, v_v_3520_);
v___y_3524_ = v___x_3540_;
goto v___jp_3523_;
}
v___jp_3523_:
{
size_t v___x_3525_; size_t v___x_3526_; lean_object* v___x_3527_; 
v___x_3525_ = ((size_t)1ULL);
v___x_3526_ = lean_usize_add(v_i_3516_, v___x_3525_);
v___x_3527_ = lean_array_uset(v_bs_x27_3522_, v_i_3516_, v___y_3524_);
v_i_3516_ = v___x_3526_;
v_bs_3517_ = v___x_3527_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___boxed(lean_object* v___x_3541_, lean_object* v_sz_3542_, lean_object* v_i_3543_, lean_object* v_bs_3544_){
_start:
{
size_t v_sz_boxed_3545_; size_t v_i_boxed_3546_; lean_object* v_res_3547_; 
v_sz_boxed_3545_ = lean_unbox_usize(v_sz_3542_);
lean_dec(v_sz_3542_);
v_i_boxed_3546_ = lean_unbox_usize(v_i_3543_);
lean_dec(v_i_3543_);
v_res_3547_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(v___x_3541_, v_sz_boxed_3545_, v_i_boxed_3546_, v_bs_3544_);
lean_dec_ref(v___x_3541_);
return v_res_3547_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3(lean_object* v_summaryName_3550_, lean_object* v___x_3551_, lean_object* v_addImported_3552_, lean_object* v_initial_3553_, lean_object* v_as_3554_, lean_object* v___y_3555_){
_start:
{
lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3568_; size_t v_sz_3569_; size_t v___x_3570_; lean_object* v___x_3571_; lean_object* v_fst_3572_; 
v___x_3557_ = l_Lean_persistentEnvExtensionsRef;
v___x_3558_ = lean_st_ref_get(v___x_3557_);
v___x_3568_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___closed__0));
v_sz_3569_ = lean_array_size(v___x_3558_);
v___x_3570_ = ((size_t)0ULL);
v___x_3571_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0(v_summaryName_3550_, v___x_3558_, v_sz_3569_, v___x_3570_, v___x_3568_);
lean_dec(v___x_3558_);
v_fst_3572_ = lean_ctor_get(v___x_3571_, 0);
lean_inc(v_fst_3572_);
lean_dec_ref(v___x_3571_);
if (!lean_is_scalar(v_fst_3572_))
{
lean_object* v_val_3573_; 
v_val_3573_ = lean_ctor_get(v_fst_3572_, 0);
lean_inc(v_val_3573_);
lean_dec_ref_known(v_fst_3572_, 1);
if (lean_obj_tag(v_val_3573_) == 1)
{
lean_object* v_val_3574_; lean_object* v_env_3575_; lean_object* v_toEnvExtension_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; uint8_t v___x_3579_; lean_object* v___x_3580_; lean_object* v_importedEntries_3581_; size_t v_sz_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; 
lean_dec(v_summaryName_3550_);
v_val_3574_ = lean_ctor_get(v_val_3573_, 0);
lean_inc(v_val_3574_);
lean_dec_ref_known(v_val_3573_, 1);
v_env_3575_ = lean_ctor_get(v___y_3555_, 0);
v_toEnvExtension_3576_ = lean_ctor_get(v_val_3574_, 0);
lean_inc_ref(v_toEnvExtension_3576_);
lean_dec(v_val_3574_);
v___x_3577_ = lean_box(1);
v___x_3578_ = lean_box(0);
v___x_3579_ = 0;
v___x_3580_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3551_, v_toEnvExtension_3576_, v_env_3575_, v___x_3577_, v___x_3578_, v___x_3579_);
lean_dec_ref(v_toEnvExtension_3576_);
v_importedEntries_3581_ = lean_ctor_get(v___x_3580_, 0);
lean_inc_ref(v_importedEntries_3581_);
lean_dec(v___x_3580_);
v_sz_3582_ = lean_array_size(v_as_3554_);
v___x_3583_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(v_importedEntries_3581_, v_sz_3582_, v___x_3570_, v_as_3554_);
lean_dec_ref(v_importedEntries_3581_);
lean_inc_ref(v___y_3555_);
v___x_3584_ = lean_apply_4(v_addImported_3552_, v_initial_3553_, v___x_3583_, v___y_3555_, lean_box(0));
return v___x_3584_;
}
else
{
lean_dec(v_val_3573_);
lean_dec_ref(v_as_3554_);
lean_dec(v_initial_3553_);
lean_dec_ref(v_addImported_3552_);
goto v___jp_3559_;
}
}
else
{
lean_dec_ref(v_as_3554_);
lean_dec(v_initial_3553_);
lean_dec_ref(v_addImported_3552_);
goto v___jp_3559_;
}
v___jp_3559_:
{
lean_object* v___x_3560_; uint8_t v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; 
v___x_3560_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__0));
v___x_3561_ = 1;
v___x_3562_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_summaryName_3550_, v___x_3561_);
v___x_3563_ = lean_string_append(v___x_3560_, v___x_3562_);
lean_dec_ref(v___x_3562_);
v___x_3564_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__1));
v___x_3565_ = lean_string_append(v___x_3563_, v___x_3564_);
v___x_3566_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_3566_, 0, v___x_3565_);
v___x_3567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3567_, 0, v___x_3566_);
return v___x_3567_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___boxed(lean_object* v_summaryName_3585_, lean_object* v___x_3586_, lean_object* v_addImported_3587_, lean_object* v_initial_3588_, lean_object* v_as_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_){
_start:
{
lean_object* v_res_3592_; 
v_res_3592_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3(v_summaryName_3585_, v___x_3586_, v_addImported_3587_, v_initial_3588_, v_as_3589_, v___y_3590_);
lean_dec_ref(v___y_3590_);
lean_dec_ref(v___x_3586_);
return v_res_3592_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(lean_object* v_as_3593_, size_t v_i_3594_, size_t v_stop_3595_, lean_object* v_b_3596_){
_start:
{
lean_object* v___y_3598_; uint8_t v___x_3602_; 
v___x_3602_ = lean_usize_dec_eq(v_i_3594_, v_stop_3595_);
if (v___x_3602_ == 0)
{
lean_object* v___x_3603_; 
v___x_3603_ = lean_array_uget_borrowed(v_as_3593_, v_i_3594_);
if (lean_obj_tag(v___x_3603_) == 0)
{
lean_object* v_a_3604_; lean_object* v___x_3605_; 
v_a_3604_ = lean_ctor_get(v___x_3603_, 0);
lean_inc(v_a_3604_);
v___x_3605_ = lean_array_push(v_b_3596_, v_a_3604_);
v___y_3598_ = v___x_3605_;
goto v___jp_3597_;
}
else
{
v___y_3598_ = v_b_3596_;
goto v___jp_3597_;
}
}
else
{
return v_b_3596_;
}
v___jp_3597_:
{
size_t v___x_3599_; size_t v___x_3600_; 
v___x_3599_ = ((size_t)1ULL);
v___x_3600_ = lean_usize_add(v_i_3594_, v___x_3599_);
v_i_3594_ = v___x_3600_;
v_b_3596_ = v___y_3598_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg___boxed(lean_object* v_as_3606_, lean_object* v_i_3607_, lean_object* v_stop_3608_, lean_object* v_b_3609_){
_start:
{
size_t v_i_boxed_3610_; size_t v_stop_boxed_3611_; lean_object* v_res_3612_; 
v_i_boxed_3610_ = lean_unbox_usize(v_i_3607_);
lean_dec(v_i_3607_);
v_stop_boxed_3611_ = lean_unbox_usize(v_stop_3608_);
lean_dec(v_stop_3608_);
v_res_3612_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3606_, v_i_boxed_3610_, v_stop_boxed_3611_, v_b_3609_);
lean_dec_ref(v_as_3606_);
return v_res_3612_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(lean_object* v_as_3613_, lean_object* v_start_3614_, lean_object* v_stop_3615_){
_start:
{
lean_object* v___x_3616_; uint8_t v___x_3617_; 
v___x_3616_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0));
v___x_3617_ = lean_nat_dec_lt(v_start_3614_, v_stop_3615_);
if (v___x_3617_ == 0)
{
return v___x_3616_;
}
else
{
lean_object* v___x_3618_; uint8_t v___x_3619_; 
v___x_3618_ = lean_array_get_size(v_as_3613_);
v___x_3619_ = lean_nat_dec_le(v_stop_3615_, v___x_3618_);
if (v___x_3619_ == 0)
{
uint8_t v___x_3620_; 
v___x_3620_ = lean_nat_dec_lt(v_start_3614_, v___x_3618_);
if (v___x_3620_ == 0)
{
return v___x_3616_;
}
else
{
size_t v___x_3621_; size_t v___x_3622_; lean_object* v___x_3623_; 
v___x_3621_ = lean_usize_of_nat(v_start_3614_);
v___x_3622_ = lean_usize_of_nat(v___x_3618_);
v___x_3623_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3613_, v___x_3621_, v___x_3622_, v___x_3616_);
return v___x_3623_;
}
}
else
{
size_t v___x_3624_; size_t v___x_3625_; lean_object* v___x_3626_; 
v___x_3624_ = lean_usize_of_nat(v_start_3614_);
v___x_3625_ = lean_usize_of_nat(v_stop_3615_);
v___x_3626_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3613_, v___x_3624_, v___x_3625_, v___x_3616_);
return v___x_3626_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg___boxed(lean_object* v_as_3627_, lean_object* v_start_3628_, lean_object* v_stop_3629_){
_start:
{
lean_object* v_res_3630_; 
v_res_3630_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(v_as_3627_, v_start_3628_, v_stop_3629_);
lean_dec(v_stop_3629_);
lean_dec(v_start_3628_);
lean_dec_ref(v_as_3627_);
return v_res_3630_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(lean_object* v_build_3631_, lean_object* v_env_3632_, lean_object* v_es_3633_){
_start:
{
lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; uint8_t v___x_3638_; 
v___x_3634_ = lean_unsigned_to_nat(0u);
v___x_3635_ = lean_array_get_size(v_es_3633_);
v___x_3636_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(v_es_3633_, v___x_3634_, v___x_3635_);
v___x_3637_ = lean_array_get_size(v___x_3636_);
v___x_3638_ = lean_nat_dec_eq(v___x_3637_, v___x_3634_);
if (v___x_3638_ == 0)
{
lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; 
v___x_3639_ = lean_apply_2(v_build_3631_, v_env_3632_, v___x_3636_);
v___x_3640_ = lean_unsigned_to_nat(1u);
v___x_3641_ = lean_mk_empty_array_with_capacity(v___x_3640_);
v___x_3642_ = lean_array_push(v___x_3641_, v___x_3639_);
return v___x_3642_;
}
else
{
lean_object* v___x_3643_; 
lean_dec_ref(v___x_3636_);
lean_dec_ref(v_env_3632_);
lean_dec(v_build_3631_);
v___x_3643_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0));
return v___x_3643_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4___boxed(lean_object* v_build_3644_, lean_object* v_env_3645_, lean_object* v_es_3646_){
_start:
{
lean_object* v_res_3647_; 
v_res_3647_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3644_, v_env_3645_, v_es_3646_);
lean_dec_ref(v_es_3646_);
return v_res_3647_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__5(lean_object* v_a_3648_, lean_object* v___x_3649_, lean_object* v_build_3650_, lean_object* v_env_3651_, lean_object* v_x_3652_){
_start:
{
lean_object* v_ext_3653_; lean_object* v_toEnvExtension_3654_; lean_object* v_descr_3655_; lean_object* v_asyncMode_3656_; lean_object* v___x_3657_; uint8_t v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v_state_3661_; lean_object* v___x_3662_; lean_object* v_exported_3663_; lean_object* v_server_3664_; lean_object* v_private_3665_; lean_object* v___x_3667_; uint8_t v_isShared_3668_; uint8_t v_isSharedCheck_3675_; 
v_ext_3653_ = lean_ctor_get(v_a_3648_, 1);
v_toEnvExtension_3654_ = lean_ctor_get(v_ext_3653_, 0);
lean_inc_ref(v_toEnvExtension_3654_);
v_descr_3655_ = lean_ctor_get(v_a_3648_, 0);
lean_inc_ref(v_descr_3655_);
lean_dec_ref(v_a_3648_);
v_asyncMode_3656_ = lean_ctor_get(v_toEnvExtension_3654_, 2);
lean_inc(v_asyncMode_3656_);
v___x_3657_ = lean_box(0);
v___x_3658_ = 0;
v___x_3659_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3649_);
v___x_3660_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3659_, v_toEnvExtension_3654_, v_env_3651_, v_asyncMode_3656_, v___x_3657_, v___x_3658_);
lean_dec(v_asyncMode_3656_);
lean_dec_ref(v_toEnvExtension_3654_);
lean_dec_ref(v___x_3659_);
v_state_3661_ = lean_ctor_get(v___x_3660_, 1);
lean_inc(v_state_3661_);
lean_dec(v___x_3660_);
lean_inc_ref(v_env_3651_);
v___x_3662_ = l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(v_descr_3655_, v_env_3651_, v_state_3661_);
v_exported_3663_ = lean_ctor_get(v___x_3662_, 0);
v_server_3664_ = lean_ctor_get(v___x_3662_, 1);
v_private_3665_ = lean_ctor_get(v___x_3662_, 2);
v_isSharedCheck_3675_ = !lean_is_exclusive(v___x_3662_);
if (v_isSharedCheck_3675_ == 0)
{
v___x_3667_ = v___x_3662_;
v_isShared_3668_ = v_isSharedCheck_3675_;
goto v_resetjp_3666_;
}
else
{
lean_inc(v_private_3665_);
lean_inc(v_server_3664_);
lean_inc(v_exported_3663_);
lean_dec(v___x_3662_);
v___x_3667_ = lean_box(0);
v_isShared_3668_ = v_isSharedCheck_3675_;
goto v_resetjp_3666_;
}
v_resetjp_3666_:
{
lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3673_; 
lean_inc_ref_n(v_env_3651_, 2);
lean_inc_n(v_build_3650_, 2);
v___x_3669_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3650_, v_env_3651_, v_exported_3663_);
lean_dec(v_exported_3663_);
v___x_3670_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3650_, v_env_3651_, v_server_3664_);
lean_dec(v_server_3664_);
v___x_3671_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3650_, v_env_3651_, v_private_3665_);
lean_dec(v_private_3665_);
if (v_isShared_3668_ == 0)
{
lean_ctor_set(v___x_3667_, 2, v___x_3671_);
lean_ctor_set(v___x_3667_, 1, v___x_3670_);
lean_ctor_set(v___x_3667_, 0, v___x_3669_);
v___x_3673_ = v___x_3667_;
goto v_reusejp_3672_;
}
else
{
lean_object* v_reuseFailAlloc_3674_; 
v_reuseFailAlloc_3674_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3674_, 0, v___x_3669_);
lean_ctor_set(v_reuseFailAlloc_3674_, 1, v___x_3670_);
lean_ctor_set(v_reuseFailAlloc_3674_, 2, v___x_3671_);
v___x_3673_ = v_reuseFailAlloc_3674_;
goto v_reusejp_3672_;
}
v_reusejp_3672_:
{
return v___x_3673_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6(lean_object* v___x_3676_){
_start:
{
lean_object* v___x_3678_; 
v___x_3678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3678_, 0, v___x_3676_);
return v___x_3678_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6___boxed(lean_object* v___x_3679_, lean_object* v___y_3680_){
_start:
{
lean_object* v_res_3681_; 
v_res_3681_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6(v___x_3679_);
return v_res_3681_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7(lean_object* v___x_3682_, lean_object* v_x_3683_, lean_object* v___y_3684_){
_start:
{
lean_object* v___x_3686_; 
v___x_3686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3686_, 0, v___x_3682_);
return v___x_3686_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7___boxed(lean_object* v___x_3687_, lean_object* v_x_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_){
_start:
{
lean_object* v_res_3691_; 
v_res_3691_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7(v___x_3687_, v_x_3688_, v___y_3689_);
lean_dec_ref(v___y_3689_);
lean_dec_ref(v_x_3688_);
return v_res_3691_;
}
}
static lean_object* _init_l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3(void){
_start:
{
lean_object* v___x_3695_; lean_object* v___x_3696_; 
v___x_3695_ = l_Lean_instInhabitedEnvExtensionState;
v___x_3696_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3695_);
return v___x_3696_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(lean_object* v_descr_3704_, lean_object* v_build_3705_, lean_object* v_addImported_3706_){
_start:
{
lean_object* v_name_3708_; lean_object* v_addEntry_3709_; lean_object* v_addImportedEntry_3710_; lean_object* v_initial_3711_; lean_object* v_finalizeImport_3712_; lean_object* v_exportEntry_x3f_3713_; uint8_t v_trackGen_3714_; uint8_t v_logWrites_3715_; lean_object* v_entryDecl_x3f_3716_; lean_object* v___x_3718_; uint8_t v_isShared_3719_; uint8_t v_isSharedCheck_3759_; 
v_name_3708_ = lean_ctor_get(v_descr_3704_, 0);
v_addEntry_3709_ = lean_ctor_get(v_descr_3704_, 1);
v_addImportedEntry_3710_ = lean_ctor_get(v_descr_3704_, 2);
v_initial_3711_ = lean_ctor_get(v_descr_3704_, 3);
v_finalizeImport_3712_ = lean_ctor_get(v_descr_3704_, 4);
v_exportEntry_x3f_3713_ = lean_ctor_get(v_descr_3704_, 5);
v_trackGen_3714_ = lean_ctor_get_uint8(v_descr_3704_, sizeof(void*)*8);
v_logWrites_3715_ = lean_ctor_get_uint8(v_descr_3704_, sizeof(void*)*8 + 1);
v_entryDecl_x3f_3716_ = lean_ctor_get(v_descr_3704_, 6);
v_isSharedCheck_3759_ = !lean_is_exclusive(v_descr_3704_);
if (v_isSharedCheck_3759_ == 0)
{
lean_object* v_unused_3760_; 
v_unused_3760_ = lean_ctor_get(v_descr_3704_, 7);
lean_dec(v_unused_3760_);
v___x_3718_ = v_descr_3704_;
v_isShared_3719_ = v_isSharedCheck_3759_;
goto v_resetjp_3717_;
}
else
{
lean_inc(v_entryDecl_x3f_3716_);
lean_inc(v_exportEntry_x3f_3713_);
lean_inc(v_finalizeImport_3712_);
lean_inc(v_initial_3711_);
lean_inc(v_addImportedEntry_3710_);
lean_inc(v_addEntry_3709_);
lean_inc(v_name_3708_);
lean_dec(v_descr_3704_);
v___x_3718_ = lean_box(0);
v_isShared_3719_ = v_isSharedCheck_3759_;
goto v_resetjp_3717_;
}
v_resetjp_3717_:
{
lean_object* v___f_3720_; lean_object* v___f_3721_; lean_object* v___f_3722_; lean_object* v___x_3723_; lean_object* v___x_3724_; lean_object* v_summaryName_3725_; lean_object* v___f_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3730_; 
v___f_3720_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__0));
v___f_3721_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__1));
v___f_3722_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__2));
v___x_3723_ = lean_obj_once(&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3, &l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3_once, _init_l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3);
v___x_3724_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__5));
lean_inc(v_name_3708_);
v_summaryName_3725_ = l_Lean_Name_append(v_name_3708_, v___x_3724_);
lean_inc(v_initial_3711_);
lean_inc(v_summaryName_3725_);
v___f_3726_ = lean_alloc_closure((void*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___boxed), 7, 4);
lean_closure_set(v___f_3726_, 0, v_summaryName_3725_);
lean_closure_set(v___f_3726_, 1, v___x_3723_);
lean_closure_set(v___f_3726_, 2, v_addImported_3706_);
lean_closure_set(v___f_3726_, 3, v_initial_3711_);
v___x_3727_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0);
v___x_3728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3728_, 0, v___f_3726_);
if (v_isShared_3719_ == 0)
{
lean_ctor_set(v___x_3718_, 7, v___x_3728_);
v___x_3730_ = v___x_3718_;
goto v_reusejp_3729_;
}
else
{
lean_object* v_reuseFailAlloc_3758_; 
v_reuseFailAlloc_3758_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_3758_, 0, v_name_3708_);
lean_ctor_set(v_reuseFailAlloc_3758_, 1, v_addEntry_3709_);
lean_ctor_set(v_reuseFailAlloc_3758_, 2, v_addImportedEntry_3710_);
lean_ctor_set(v_reuseFailAlloc_3758_, 3, v_initial_3711_);
lean_ctor_set(v_reuseFailAlloc_3758_, 4, v_finalizeImport_3712_);
lean_ctor_set(v_reuseFailAlloc_3758_, 5, v_exportEntry_x3f_3713_);
lean_ctor_set(v_reuseFailAlloc_3758_, 6, v_entryDecl_x3f_3716_);
lean_ctor_set(v_reuseFailAlloc_3758_, 7, v___x_3728_);
lean_ctor_set_uint8(v_reuseFailAlloc_3758_, sizeof(void*)*8, v_trackGen_3714_);
lean_ctor_set_uint8(v_reuseFailAlloc_3758_, sizeof(void*)*8 + 1, v_logWrites_3715_);
v___x_3730_ = v_reuseFailAlloc_3758_;
goto v_reusejp_3729_;
}
v_reusejp_3729_:
{
lean_object* v___x_3731_; 
v___x_3731_ = l_Lean_registerSimpleScopedEnvExtension___redArg(v___x_3730_);
if (lean_ptr_tag(v___x_3731_) == 0)
{
lean_object* v_a_3732_; lean_object* v___f_3733_; lean_object* v___f_3734_; lean_object* v___f_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; uint8_t v___x_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; 
v_a_3732_ = lean_ctor_get(v___x_3731_, 0);
lean_inc_n(v_a_3732_, 2);
lean_dec_ref_known(v___x_3731_, 1);
v___f_3733_ = lean_alloc_closure((void*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__5), 5, 3);
lean_closure_set(v___f_3733_, 0, v_a_3732_);
lean_closure_set(v___f_3733_, 1, v___x_3727_);
lean_closure_set(v___f_3733_, 2, v_build_3705_);
v___f_3734_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__6));
v___f_3735_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__7));
v___x_3736_ = lean_box(2);
v___x_3737_ = lean_box(0);
v___x_3738_ = 0;
v___x_3739_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_3739_, 0, v_summaryName_3725_);
lean_ctor_set(v___x_3739_, 1, v___f_3734_);
lean_ctor_set(v___x_3739_, 2, v___f_3735_);
lean_ctor_set(v___x_3739_, 3, v___f_3720_);
lean_ctor_set(v___x_3739_, 4, v___f_3733_);
lean_ctor_set(v___x_3739_, 5, v___f_3721_);
lean_ctor_set(v___x_3739_, 6, v___x_3736_);
lean_ctor_set(v___x_3739_, 7, v___x_3737_);
lean_ctor_set_uint8(v___x_3739_, sizeof(void*)*8, v___x_3738_);
lean_ctor_set_uint8(v___x_3739_, sizeof(void*)*8 + 1, v___x_3738_);
v___x_3740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3740_, 0, v___x_3739_);
lean_ctor_set(v___x_3740_, 1, v___f_3722_);
v___x_3741_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_3740_);
if (lean_ptr_tag(v___x_3741_) == 0)
{
lean_object* v___x_3743_; uint8_t v_isShared_3744_; uint8_t v_isSharedCheck_3748_; 
v_isSharedCheck_3748_ = !lean_is_exclusive(v___x_3741_);
if (v_isSharedCheck_3748_ == 0)
{
lean_object* v_unused_3749_; 
v_unused_3749_ = lean_ctor_get(v___x_3741_, 0);
lean_dec(v_unused_3749_);
v___x_3743_ = v___x_3741_;
v_isShared_3744_ = v_isSharedCheck_3748_;
goto v_resetjp_3742_;
}
else
{
lean_dec(v___x_3741_);
v___x_3743_ = lean_box(0);
v_isShared_3744_ = v_isSharedCheck_3748_;
goto v_resetjp_3742_;
}
v_resetjp_3742_:
{
lean_object* v___x_3746_; 
if (v_isShared_3744_ == 0)
{
lean_ctor_set(v___x_3743_, 0, v_a_3732_);
v___x_3746_ = v___x_3743_;
goto v_reusejp_3745_;
}
else
{
lean_object* v_reuseFailAlloc_3747_; 
v_reuseFailAlloc_3747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3747_, 0, v_a_3732_);
v___x_3746_ = v_reuseFailAlloc_3747_;
goto v_reusejp_3745_;
}
v_reusejp_3745_:
{
return v___x_3746_;
}
}
}
else
{
lean_object* v_a_3750_; lean_object* v___x_3752_; uint8_t v_isShared_3753_; uint8_t v_isSharedCheck_3757_; 
lean_dec(v_a_3732_);
v_a_3750_ = lean_ctor_get(v___x_3741_, 0);
v_isSharedCheck_3757_ = !lean_is_exclusive(v___x_3741_);
if (v_isSharedCheck_3757_ == 0)
{
v___x_3752_ = v___x_3741_;
v_isShared_3753_ = v_isSharedCheck_3757_;
goto v_resetjp_3751_;
}
else
{
lean_inc(v_a_3750_);
lean_dec(v___x_3741_);
v___x_3752_ = lean_box(0);
v_isShared_3753_ = v_isSharedCheck_3757_;
goto v_resetjp_3751_;
}
v_resetjp_3751_:
{
lean_object* v___x_3755_; 
if (v_isShared_3753_ == 0)
{
v___x_3755_ = v___x_3752_;
goto v_reusejp_3754_;
}
else
{
lean_object* v_reuseFailAlloc_3756_; 
v_reuseFailAlloc_3756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3756_, 0, v_a_3750_);
v___x_3755_ = v_reuseFailAlloc_3756_;
goto v_reusejp_3754_;
}
v_reusejp_3754_:
{
return v___x_3755_;
}
}
}
}
else
{
lean_dec(v_summaryName_3725_);
lean_dec(v_build_3705_);
return v___x_3731_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___boxed(lean_object* v_descr_3761_, lean_object* v_build_3762_, lean_object* v_addImported_3763_, lean_object* v_a_3764_){
_start:
{
lean_object* v_res_3765_; 
v_res_3765_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(v_descr_3761_, v_build_3762_, v_addImported_3763_);
return v_res_3765_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries(lean_object* v_00_u03b1_3766_, lean_object* v_00_u03c3_3767_, lean_object* v_00_u03b9_3768_, lean_object* v_descr_3769_, lean_object* v_build_3770_, lean_object* v_addImported_3771_){
_start:
{
lean_object* v___x_3773_; 
v___x_3773_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(v_descr_3769_, v_build_3770_, v_addImported_3771_);
return v___x_3773_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___boxed(lean_object* v_00_u03b1_3774_, lean_object* v_00_u03c3_3775_, lean_object* v_00_u03b9_3776_, lean_object* v_descr_3777_, lean_object* v_build_3778_, lean_object* v_addImported_3779_, lean_object* v_a_3780_){
_start:
{
lean_object* v_res_3781_; 
v_res_3781_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries(v_00_u03b1_3774_, v_00_u03c3_3775_, v_00_u03b9_3776_, v_descr_3777_, v_build_3778_, v_addImported_3779_);
return v_res_3781_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1(lean_object* v_00_u03b1_3782_, lean_object* v_00_u03b9_3783_, lean_object* v___x_3784_, lean_object* v_as_3785_, size_t v_sz_3786_, size_t v_i_3787_, lean_object* v_bs_3788_){
_start:
{
lean_object* v___x_3789_; 
v___x_3789_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(v___x_3784_, v_sz_3786_, v_i_3787_, v_bs_3788_);
return v___x_3789_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___boxed(lean_object* v_00_u03b1_3790_, lean_object* v_00_u03b9_3791_, lean_object* v___x_3792_, lean_object* v_as_3793_, lean_object* v_sz_3794_, lean_object* v_i_3795_, lean_object* v_bs_3796_){
_start:
{
size_t v_sz_boxed_3797_; size_t v_i_boxed_3798_; lean_object* v_res_3799_; 
v_sz_boxed_3797_ = lean_unbox_usize(v_sz_3794_);
lean_dec(v_sz_3794_);
v_i_boxed_3798_ = lean_unbox_usize(v_i_3795_);
lean_dec(v_i_3795_);
v_res_3799_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1(v_00_u03b1_3790_, v_00_u03b9_3791_, v___x_3792_, v_as_3793_, v_sz_boxed_3797_, v_i_boxed_3798_, v_bs_3796_);
lean_dec_ref(v_as_3793_);
lean_dec_ref(v___x_3792_);
return v_res_3799_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2(lean_object* v_00_u03b1_3800_, lean_object* v_as_3801_, lean_object* v_start_3802_, lean_object* v_stop_3803_){
_start:
{
lean_object* v___x_3804_; 
v___x_3804_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(v_as_3801_, v_start_3802_, v_stop_3803_);
return v___x_3804_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___boxed(lean_object* v_00_u03b1_3805_, lean_object* v_as_3806_, lean_object* v_start_3807_, lean_object* v_stop_3808_){
_start:
{
lean_object* v_res_3809_; 
v_res_3809_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2(v_00_u03b1_3805_, v_as_3806_, v_start_3807_, v_stop_3808_);
lean_dec(v_stop_3808_);
lean_dec(v_start_3807_);
lean_dec_ref(v_as_3806_);
return v_res_3809_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2(lean_object* v_00_u03b1_3810_, lean_object* v_as_3811_, size_t v_i_3812_, size_t v_stop_3813_, lean_object* v_b_3814_){
_start:
{
lean_object* v___x_3815_; 
v___x_3815_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3811_, v_i_3812_, v_stop_3813_, v_b_3814_);
return v___x_3815_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___boxed(lean_object* v_00_u03b1_3816_, lean_object* v_as_3817_, lean_object* v_i_3818_, lean_object* v_stop_3819_, lean_object* v_b_3820_){
_start:
{
size_t v_i_boxed_3821_; size_t v_stop_boxed_3822_; lean_object* v_res_3823_; 
v_i_boxed_3821_ = lean_unbox_usize(v_i_3818_);
lean_dec(v_i_3818_);
v_stop_boxed_3822_ = lean_unbox_usize(v_stop_3819_);
lean_dec(v_stop_3819_);
v_res_3823_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2(v_00_u03b1_3816_, v_as_3817_, v_i_boxed_3821_, v_stop_boxed_3822_, v_b_3820_);
lean_dec_ref(v_as_3817_);
return v_res_3823_;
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
res = l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_();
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
