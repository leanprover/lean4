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
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
extern lean_object* l_Lean_persistentEnvExtensionsRef;
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Array_instInhabited___redArg();
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
uint8_t v___x_164_; 
v___x_164_ = lean_usize_dec_lt(v_i_160_, v_sz_159_);
if (v___x_164_ == 0)
{
lean_object* v___x_165_; 
lean_dec(v_addImportedEntry_157_);
lean_dec_ref(v_ofOLeanEntry_156_);
v___x_165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_165_, 0, v_b_161_);
return v___x_165_;
}
else
{
lean_object* v_a_166_; size_t v_sz_167_; size_t v___x_168_; lean_object* v___x_169_; 
v_a_166_ = lean_array_uget_borrowed(v_as_158_, v_i_160_);
v_sz_167_ = lean_array_size(v_a_166_);
v___x_168_ = ((size_t)0ULL);
lean_inc(v_addImportedEntry_157_);
lean_inc_ref(v_ofOLeanEntry_156_);
v___x_169_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg(v_ofOLeanEntry_156_, v_addImportedEntry_157_, v_a_166_, v_sz_167_, v___x_168_, v_b_161_, v___y_162_);
if (lean_ptr_tag(v___x_169_) == 0)
{
lean_object* v_a_170_; size_t v___x_171_; size_t v___x_172_; 
v_a_170_ = lean_ctor_get(v___x_169_, 0);
lean_inc(v_a_170_);
lean_dec_ref_known(v___x_169_, 1);
v___x_171_ = ((size_t)1ULL);
v___x_172_ = lean_usize_add(v_i_160_, v___x_171_);
v_i_160_ = v___x_172_;
v_b_161_ = v_a_170_;
goto _start;
}
else
{
lean_dec(v_addImportedEntry_157_);
lean_dec_ref(v_ofOLeanEntry_156_);
return v___x_169_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg___boxed(lean_object* v_ofOLeanEntry_174_, lean_object* v_addImportedEntry_175_, lean_object* v_as_176_, lean_object* v_sz_177_, lean_object* v_i_178_, lean_object* v_b_179_, lean_object* v___y_180_, lean_object* v___y_181_){
_start:
{
size_t v_sz_boxed_182_; size_t v_i_boxed_183_; lean_object* v_res_184_; 
v_sz_boxed_182_ = lean_unbox_usize(v_sz_177_);
lean_dec(v_sz_177_);
v_i_boxed_183_ = lean_unbox_usize(v_i_178_);
lean_dec(v_i_178_);
v_res_184_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg(v_ofOLeanEntry_174_, v_addImportedEntry_175_, v_as_176_, v_sz_boxed_182_, v_i_boxed_183_, v_b_179_, v___y_180_);
lean_dec_ref(v___y_180_);
lean_dec_ref(v_as_176_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___redArg(lean_object* v_mkInitial_185_, lean_object* v_ofOLeanEntry_186_, lean_object* v_addImportedEntry_187_, lean_object* v_as_188_, lean_object* v_a_189_){
_start:
{
lean_object* v___x_191_; 
v___x_191_ = lean_apply_1(v_mkInitial_185_, lean_box(0));
if (lean_ptr_tag(v___x_191_) == 0)
{
lean_object* v_a_192_; size_t v_sz_193_; size_t v___x_194_; lean_object* v___x_195_; 
v_a_192_ = lean_ctor_get(v___x_191_, 0);
lean_inc(v_a_192_);
lean_dec_ref_known(v___x_191_, 1);
v_sz_193_ = lean_array_size(v_as_188_);
v___x_194_ = ((size_t)0ULL);
v___x_195_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg(v_ofOLeanEntry_186_, v_addImportedEntry_187_, v_as_188_, v_sz_193_, v___x_194_, v_a_192_, v_a_189_);
return v___x_195_;
}
else
{
lean_dec(v_addImportedEntry_187_);
lean_dec_ref(v_ofOLeanEntry_186_);
return v___x_191_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___redArg___boxed(lean_object* v_mkInitial_196_, lean_object* v_ofOLeanEntry_197_, lean_object* v_addImportedEntry_198_, lean_object* v_as_199_, lean_object* v_a_200_, lean_object* v_a_201_){
_start:
{
lean_object* v_res_202_; 
v_res_202_ = l_Lean_ScopedEnvExtension_addImportedGlobals___redArg(v_mkInitial_196_, v_ofOLeanEntry_197_, v_addImportedEntry_198_, v_as_199_, v_a_200_);
lean_dec_ref(v_a_200_);
lean_dec_ref(v_as_199_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals(lean_object* v_00_u03c3_203_, lean_object* v_00_u03b1_204_, lean_object* v_00_u03b2_205_, lean_object* v_mkInitial_206_, lean_object* v_ofOLeanEntry_207_, lean_object* v_addImportedEntry_208_, lean_object* v_as_209_, lean_object* v_a_210_){
_start:
{
lean_object* v___x_212_; 
v___x_212_ = l_Lean_ScopedEnvExtension_addImportedGlobals___redArg(v_mkInitial_206_, v_ofOLeanEntry_207_, v_addImportedEntry_208_, v_as_209_, v_a_210_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedGlobals___boxed(lean_object* v_00_u03c3_213_, lean_object* v_00_u03b1_214_, lean_object* v_00_u03b2_215_, lean_object* v_mkInitial_216_, lean_object* v_ofOLeanEntry_217_, lean_object* v_addImportedEntry_218_, lean_object* v_as_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
lean_object* v_res_222_; 
v_res_222_ = l_Lean_ScopedEnvExtension_addImportedGlobals(v_00_u03c3_213_, v_00_u03b1_214_, v_00_u03b2_215_, v_mkInitial_216_, v_ofOLeanEntry_217_, v_addImportedEntry_218_, v_as_219_, v_a_220_);
lean_dec_ref(v_a_220_);
lean_dec_ref(v_as_219_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0(lean_object* v_00_u03b1_223_, lean_object* v_00_u03c3_224_, lean_object* v_00_u03b2_225_, lean_object* v_ofOLeanEntry_226_, lean_object* v_addImportedEntry_227_, lean_object* v_as_228_, size_t v_sz_229_, size_t v_i_230_, lean_object* v_b_231_, lean_object* v___y_232_){
_start:
{
lean_object* v___x_234_; 
v___x_234_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___redArg(v_ofOLeanEntry_226_, v_addImportedEntry_227_, v_as_228_, v_sz_229_, v_i_230_, v_b_231_, v___y_232_);
return v___x_234_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0___boxed(lean_object* v_00_u03b1_235_, lean_object* v_00_u03c3_236_, lean_object* v_00_u03b2_237_, lean_object* v_ofOLeanEntry_238_, lean_object* v_addImportedEntry_239_, lean_object* v_as_240_, lean_object* v_sz_241_, lean_object* v_i_242_, lean_object* v_b_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
size_t v_sz_boxed_246_; size_t v_i_boxed_247_; lean_object* v_res_248_; 
v_sz_boxed_246_ = lean_unbox_usize(v_sz_241_);
lean_dec(v_sz_241_);
v_i_boxed_247_ = lean_unbox_usize(v_i_242_);
lean_dec(v_i_242_);
v_res_248_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__0(v_00_u03b1_235_, v_00_u03c3_236_, v_00_u03b2_237_, v_ofOLeanEntry_238_, v_addImportedEntry_239_, v_as_240_, v_sz_boxed_246_, v_i_boxed_247_, v_b_243_, v___y_244_);
lean_dec_ref(v___y_244_);
lean_dec_ref(v_as_240_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1(lean_object* v_00_u03b1_249_, lean_object* v_00_u03c3_250_, lean_object* v_00_u03b2_251_, lean_object* v_ofOLeanEntry_252_, lean_object* v_addImportedEntry_253_, lean_object* v_as_254_, size_t v_sz_255_, size_t v_i_256_, lean_object* v_b_257_, lean_object* v___y_258_){
_start:
{
lean_object* v___x_260_; 
v___x_260_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___redArg(v_ofOLeanEntry_252_, v_addImportedEntry_253_, v_as_254_, v_sz_255_, v_i_256_, v_b_257_, v___y_258_);
return v___x_260_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1___boxed(lean_object* v_00_u03b1_261_, lean_object* v_00_u03c3_262_, lean_object* v_00_u03b2_263_, lean_object* v_ofOLeanEntry_264_, lean_object* v_addImportedEntry_265_, lean_object* v_as_266_, lean_object* v_sz_267_, lean_object* v_i_268_, lean_object* v_b_269_, lean_object* v___y_270_, lean_object* v___y_271_){
_start:
{
size_t v_sz_boxed_272_; size_t v_i_boxed_273_; lean_object* v_res_274_; 
v_sz_boxed_272_ = lean_unbox_usize(v_sz_267_);
lean_dec(v_sz_267_);
v_i_boxed_273_ = lean_unbox_usize(v_i_268_);
lean_dec(v_i_268_);
v_res_274_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedGlobals_spec__1(v_00_u03b1_261_, v_00_u03c3_262_, v_00_u03b2_263_, v_ofOLeanEntry_264_, v_addImportedEntry_265_, v_as_266_, v_sz_boxed_272_, v_i_boxed_273_, v_b_269_, v___y_270_);
lean_dec_ref(v___y_270_);
lean_dec_ref(v_as_266_);
return v_res_274_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__12(void){
_start:
{
lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_301_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__10));
v___x_302_ = l_Lean_mkAtom(v___x_301_);
return v___x_302_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__13(void){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_303_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__12, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__12_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__12);
v___x_304_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__5));
v___x_305_ = lean_array_push(v___x_304_, v___x_303_);
return v___x_305_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__18(void){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_314_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__17));
v___x_315_ = l_Lean_mkAtom(v___x_314_);
return v___x_315_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__19(void){
_start:
{
lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_316_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__18, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__18_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__18);
v___x_317_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__5));
v___x_318_ = lean_array_push(v___x_317_, v___x_316_);
return v___x_318_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__20(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_319_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__19, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__19_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__19);
v___x_320_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__16));
v___x_321_ = lean_box(2);
v___x_322_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_322_, 0, v___x_321_);
lean_ctor_set(v___x_322_, 1, v___x_320_);
lean_ctor_set(v___x_322_, 2, v___x_319_);
return v___x_322_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__21(void){
_start:
{
lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; 
v___x_323_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__20, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__20_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__20);
v___x_324_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__13, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__13_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__13);
v___x_325_ = lean_array_push(v___x_324_, v___x_323_);
return v___x_325_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__22(void){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_326_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__21, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__21_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__21);
v___x_327_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__11));
v___x_328_ = lean_box(2);
v___x_329_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_329_, 0, v___x_328_);
lean_ctor_set(v___x_329_, 1, v___x_327_);
lean_ctor_set(v___x_329_, 2, v___x_326_);
return v___x_329_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__23(void){
_start:
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_330_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__22, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__22_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__22);
v___x_331_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__5));
v___x_332_ = lean_array_push(v___x_331_, v___x_330_);
return v___x_332_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__24(void){
_start:
{
lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_333_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__23, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__23_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__23);
v___x_334_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__9));
v___x_335_ = lean_box(2);
v___x_336_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_336_, 0, v___x_335_);
lean_ctor_set(v___x_336_, 1, v___x_334_);
lean_ctor_set(v___x_336_, 2, v___x_333_);
return v___x_336_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__25(void){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_337_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__24, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__24_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__24);
v___x_338_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__5));
v___x_339_ = lean_array_push(v___x_338_, v___x_337_);
return v___x_339_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__26(void){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_340_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__25, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__25_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__25);
v___x_341_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__7));
v___x_342_ = lean_box(2);
v___x_343_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_343_, 0, v___x_342_);
lean_ctor_set(v___x_343_, 1, v___x_341_);
lean_ctor_set(v___x_343_, 2, v___x_340_);
return v___x_343_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__27(void){
_start:
{
lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; 
v___x_344_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__26, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__26_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__26);
v___x_345_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__5));
v___x_346_ = lean_array_push(v___x_345_, v___x_344_);
return v___x_346_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28(void){
_start:
{
lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_347_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__27, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__27_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__27);
v___x_348_ = ((lean_object*)(l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__4));
v___x_349_ = lean_box(2);
v___x_350_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_350_, 0, v___x_349_);
lean_ctor_set(v___x_350_, 1, v___x_348_);
lean_ctor_set(v___x_350_, 2, v___x_347_);
return v___x_350_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam(void){
_start:
{
lean_object* v___x_351_; 
v___x_351_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28);
return v___x_351_;
}
}
LEAN_EXPORT uint8_t l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(lean_object* v_descr_352_){
_start:
{
uint8_t v_trackGen_353_; 
v_trackGen_353_ = lean_ctor_get_uint8(v_descr_352_, sizeof(void*)*10);
if (v_trackGen_353_ == 0)
{
uint8_t v_logWrites_354_; 
v_logWrites_354_ = lean_ctor_get_uint8(v_descr_352_, sizeof(void*)*10 + 1);
return v_logWrites_354_;
}
else
{
return v_trackGen_353_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg___boxed(lean_object* v_descr_355_){
_start:
{
uint8_t v_res_356_; lean_object* v_r_357_; 
v_res_356_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_355_);
lean_dec_ref(v_descr_355_);
v_r_357_ = lean_box(v_res_356_);
return v_r_357_;
}
}
LEAN_EXPORT uint8_t l_Lean_ScopedEnvExtension_Descr_tracksScopes(lean_object* v_00_u03b1_358_, lean_object* v_00_u03b2_359_, lean_object* v_00_u03c3_360_, lean_object* v_descr_361_){
_start:
{
uint8_t v___x_362_; 
v___x_362_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_361_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Descr_tracksScopes___boxed(lean_object* v_00_u03b1_363_, lean_object* v_00_u03b2_364_, lean_object* v_00_u03c3_365_, lean_object* v_descr_366_){
_start:
{
uint8_t v_res_367_; lean_object* v_r_368_; 
v_res_367_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes(v_00_u03b1_363_, v_00_u03b2_364_, v_00_u03c3_365_, v_descr_366_);
lean_dec_ref(v_descr_366_);
v_r_368_ = lean_box(v_res_367_);
return v_r_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(lean_object* v_descr_369_, lean_object* v_s_370_, lean_object* v_b_371_){
_start:
{
uint8_t v___x_372_; 
v___x_372_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_369_);
if (v___x_372_ == 0)
{
lean_dec(v_b_371_);
lean_dec_ref(v_descr_369_);
return v_s_370_;
}
else
{
lean_object* v_entryDecl_x3f_373_; 
v_entryDecl_x3f_373_ = lean_ctor_get(v_descr_369_, 8);
lean_inc(v_entryDecl_x3f_373_);
lean_dec_ref(v_descr_369_);
if (!lean_is_scalar(v_entryDecl_x3f_373_))
{
lean_object* v_state_385_; lean_object* v_activeScopes_386_; uint8_t v_delimitsLocal_387_; lean_object* v_scopeChangedDecls_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_398_; 
v_state_385_ = lean_ctor_get(v_s_370_, 0);
v_activeScopes_386_ = lean_ctor_get(v_s_370_, 1);
v_delimitsLocal_387_ = lean_ctor_get_uint8(v_s_370_, sizeof(void*)*3);
v_scopeChangedDecls_388_ = lean_ctor_get(v_s_370_, 2);
v_isSharedCheck_398_ = !lean_is_exclusive(v_s_370_);
if (v_isSharedCheck_398_ == 0)
{
v___x_390_ = v_s_370_;
v_isShared_391_ = v_isSharedCheck_398_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_scopeChangedDecls_388_);
lean_inc(v_activeScopes_386_);
lean_inc(v_state_385_);
lean_dec(v_s_370_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_398_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v_val_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_396_; 
v_val_392_ = lean_ctor_get(v_entryDecl_x3f_373_, 0);
lean_inc(v_val_392_);
lean_dec_ref_known(v_entryDecl_x3f_373_, 1);
v___x_393_ = lean_apply_1(v_val_392_, v_b_371_);
v___x_394_ = lean_array_push(v_scopeChangedDecls_388_, v___x_393_);
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 2, v___x_394_);
v___x_396_ = v___x_390_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v_state_385_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v_activeScopes_386_);
lean_ctor_set(v_reuseFailAlloc_397_, 2, v___x_394_);
lean_ctor_set_uint8(v_reuseFailAlloc_397_, sizeof(void*)*3, v_delimitsLocal_387_);
v___x_396_ = v_reuseFailAlloc_397_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
lean_ctor_set_uint8(v___x_396_, sizeof(void*)*3 + 1, v___x_372_);
return v___x_396_;
}
}
}
else
{
lean_object* v_state_374_; lean_object* v_activeScopes_375_; uint8_t v_delimitsLocal_376_; lean_object* v_scopeChangedDecls_377_; lean_object* v___x_379_; uint8_t v_isShared_380_; uint8_t v_isSharedCheck_384_; 
lean_dec(v_b_371_);
v_state_374_ = lean_ctor_get(v_s_370_, 0);
v_activeScopes_375_ = lean_ctor_get(v_s_370_, 1);
v_delimitsLocal_376_ = lean_ctor_get_uint8(v_s_370_, sizeof(void*)*3);
v_scopeChangedDecls_377_ = lean_ctor_get(v_s_370_, 2);
v_isSharedCheck_384_ = !lean_is_exclusive(v_s_370_);
if (v_isSharedCheck_384_ == 0)
{
v___x_379_ = v_s_370_;
v_isShared_380_ = v_isSharedCheck_384_;
goto v_resetjp_378_;
}
else
{
lean_inc(v_scopeChangedDecls_377_);
lean_inc(v_activeScopes_375_);
lean_inc(v_state_374_);
lean_dec(v_s_370_);
v___x_379_ = lean_box(0);
v_isShared_380_ = v_isSharedCheck_384_;
goto v_resetjp_378_;
}
v_resetjp_378_:
{
lean_object* v___x_382_; 
if (v_isShared_380_ == 0)
{
v___x_382_ = v___x_379_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v_state_374_);
lean_ctor_set(v_reuseFailAlloc_383_, 1, v_activeScopes_375_);
lean_ctor_set(v_reuseFailAlloc_383_, 2, v_scopeChangedDecls_377_);
lean_ctor_set_uint8(v_reuseFailAlloc_383_, sizeof(void*)*3, v_delimitsLocal_376_);
v___x_382_ = v_reuseFailAlloc_383_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
lean_ctor_set_uint8(v___x_382_, sizeof(void*)*3 + 1, v___x_372_);
return v___x_382_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_Descr_noteScopeChange(lean_object* v_00_u03b1_399_, lean_object* v_00_u03b2_400_, lean_object* v_00_u03c3_401_, lean_object* v_descr_402_, lean_object* v_s_403_, lean_object* v_b_404_){
_start:
{
lean_object* v___x_405_; 
v___x_405_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_402_, v_s_403_, v_b_404_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0(lean_object* v_x_409_, lean_object* v___y_410_, lean_object* v___y_411_){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_413_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__1));
v___x_414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_414_, 0, v___x_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___boxed(lean_object* v_x_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
lean_object* v_res_419_; 
v_res_419_ = l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0(v_x_415_, v___y_416_, v___y_417_);
lean_dec_ref(v___y_417_);
lean_dec(v___y_416_);
lean_dec(v_x_415_);
return v_res_419_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1(lean_object* v_inst_420_, lean_object* v_x_421_){
_start:
{
lean_inc(v_inst_420_);
return v_inst_420_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1___boxed(lean_object* v_inst_422_, lean_object* v_x_423_){
_start:
{
lean_object* v_res_424_; 
v_res_424_ = l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1(v_inst_422_, v_x_423_);
lean_dec(v_x_423_);
lean_dec(v_inst_422_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__2(lean_object* v_s_425_, lean_object* v_x_426_){
_start:
{
lean_inc(v_s_425_);
return v_s_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__2___boxed(lean_object* v_s_427_, lean_object* v_x_428_){
_start:
{
lean_object* v_res_429_; 
v_res_429_ = l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__2(v_s_427_, v_x_428_);
lean_dec(v_x_428_);
lean_dec(v_s_427_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__3(lean_object* v_x_430_, lean_object* v_a_431_){
_start:
{
lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_432_, 0, v_a_431_);
lean_inc_ref_n(v___x_432_, 2);
v___x_433_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_433_, 0, v___x_432_);
lean_ctor_set(v___x_433_, 1, v___x_432_);
lean_ctor_set(v___x_433_, 2, v___x_432_);
return v___x_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__3___boxed(lean_object* v_x_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__3(v_x_434_, v_a_435_);
lean_dec_ref(v_x_434_);
return v_res_436_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3(void){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_440_ = l_instInhabitedError;
v___x_441_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_441_, 0, lean_box(0));
lean_closure_set(v___x_441_, 1, lean_box(0));
lean_closure_set(v___x_441_, 2, v___x_440_);
return v___x_441_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5(void){
_start:
{
lean_object* v___f_443_; lean_object* v___f_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v___f_443_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__1));
v___f_444_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__0));
v___x_445_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3);
v___x_446_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addImportedGlobals___boxed), 9, 6);
lean_closure_set(v___x_446_, 0, lean_box(0));
lean_closure_set(v___x_446_, 1, lean_box(0));
lean_closure_set(v___x_446_, 2, lean_box(0));
lean_closure_set(v___x_446_, 3, v___x_445_);
lean_closure_set(v___x_446_, 4, v___f_444_);
lean_closure_set(v___x_446_, 5, v___f_443_);
return v___x_446_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg(lean_object* v_inst_447_){
_start:
{
lean_object* v___f_448_; lean_object* v___f_449_; lean_object* v___f_450_; lean_object* v___f_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; uint8_t v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v___f_448_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__0));
v___f_449_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_449_, 0, v_inst_447_);
v___f_450_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__1));
v___f_451_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__2));
v___x_452_ = lean_box(0);
v___x_453_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3);
v___x_454_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__4));
v___x_455_ = 0;
v___x_456_ = lean_box(0);
v___x_457_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5);
v___x_458_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_458_, 0, v___x_452_);
lean_ctor_set(v___x_458_, 1, v___x_453_);
lean_ctor_set(v___x_458_, 2, v___f_448_);
lean_ctor_set(v___x_458_, 3, v___f_449_);
lean_ctor_set(v___x_458_, 4, v___f_450_);
lean_ctor_set(v___x_458_, 5, v___f_450_);
lean_ctor_set(v___x_458_, 6, v___x_454_);
lean_ctor_set(v___x_458_, 7, v___f_451_);
lean_ctor_set(v___x_458_, 8, v___x_456_);
lean_ctor_set(v___x_458_, 9, v___x_457_);
lean_ctor_set_uint8(v___x_458_, sizeof(void*)*10, v___x_455_);
lean_ctor_set_uint8(v___x_458_, sizeof(void*)*10 + 1, v___x_455_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_instInhabitedDescr(lean_object* v_00_u03b1_459_, lean_object* v_00_u03b2_460_, lean_object* v_00_u03c3_461_, lean_object* v_inst_462_){
_start:
{
lean_object* v___x_463_; 
v___x_463_ = l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg(v_inst_462_);
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial___redArg(lean_object* v_descr_466_){
_start:
{
lean_object* v_mkInitial_468_; lean_object* v___x_469_; 
v_mkInitial_468_ = lean_ctor_get(v_descr_466_, 1);
lean_inc_ref(v_mkInitial_468_);
lean_dec_ref(v_descr_466_);
v___x_469_ = lean_apply_1(v_mkInitial_468_, lean_box(0));
if (lean_ptr_tag(v___x_469_) == 0)
{
lean_object* v_a_470_; lean_object* v___x_472_; uint8_t v_isShared_473_; uint8_t v_isSharedCheck_487_; 
v_a_470_ = lean_ctor_get(v___x_469_, 0);
v_isSharedCheck_487_ = !lean_is_exclusive(v___x_469_);
if (v_isSharedCheck_487_ == 0)
{
v___x_472_ = v___x_469_;
v_isShared_473_ = v_isSharedCheck_487_;
goto v_resetjp_471_;
}
else
{
lean_inc(v_a_470_);
lean_dec(v___x_469_);
v___x_472_ = lean_box(0);
v_isShared_473_ = v_isSharedCheck_487_;
goto v_resetjp_471_;
}
v_resetjp_471_:
{
lean_object* v___x_474_; lean_object* v___x_475_; uint8_t v___x_476_; uint8_t v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_485_; 
v___x_474_ = lean_thunk_pure(v_a_470_);
v___x_475_ = l_Lean_NameSet_empty;
v___x_476_ = 1;
v___x_477_ = 0;
v___x_478_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_479_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_479_, 0, v___x_474_);
lean_ctor_set(v___x_479_, 1, v___x_475_);
lean_ctor_set(v___x_479_, 2, v___x_478_);
lean_ctor_set_uint8(v___x_479_, sizeof(void*)*3, v___x_476_);
lean_ctor_set_uint8(v___x_479_, sizeof(void*)*3 + 1, v___x_477_);
v___x_480_ = lean_box(0);
v___x_481_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_481_, 0, v___x_479_);
lean_ctor_set(v___x_481_, 1, v___x_480_);
v___x_482_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4);
v___x_483_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_483_, 0, v___x_481_);
lean_ctor_set(v___x_483_, 1, v___x_482_);
lean_ctor_set(v___x_483_, 2, v___x_480_);
if (v_isShared_473_ == 0)
{
lean_ctor_set(v___x_472_, 0, v___x_483_);
v___x_485_ = v___x_472_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v___x_483_);
v___x_485_ = v_reuseFailAlloc_486_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
return v___x_485_;
}
}
}
else
{
lean_object* v_a_488_; lean_object* v___x_490_; uint8_t v_isShared_491_; uint8_t v_isSharedCheck_495_; 
v_a_488_ = lean_ctor_get(v___x_469_, 0);
v_isSharedCheck_495_ = !lean_is_exclusive(v___x_469_);
if (v_isSharedCheck_495_ == 0)
{
v___x_490_ = v___x_469_;
v_isShared_491_ = v_isSharedCheck_495_;
goto v_resetjp_489_;
}
else
{
lean_inc(v_a_488_);
lean_dec(v___x_469_);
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
v_reuseFailAlloc_494_ = lean_alloc_ctor(1, 1, 0);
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
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial___redArg___boxed(lean_object* v_descr_496_, lean_object* v_a_497_){
_start:
{
lean_object* v_res_498_; 
v_res_498_ = l_Lean_ScopedEnvExtension_mkInitial___redArg(v_descr_496_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial(lean_object* v_00_u03b1_499_, lean_object* v_00_u03b2_500_, lean_object* v_00_u03c3_501_, lean_object* v_descr_502_){
_start:
{
lean_object* v___x_504_; 
v___x_504_ = l_Lean_ScopedEnvExtension_mkInitial___redArg(v_descr_502_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_mkInitial___boxed(lean_object* v_00_u03b1_505_, lean_object* v_00_u03b2_506_, lean_object* v_00_u03c3_507_, lean_object* v_descr_508_, lean_object* v_a_509_){
_start:
{
lean_object* v_res_510_; 
v_res_510_ = l_Lean_ScopedEnvExtension_mkInitial(v_00_u03b1_505_, v_00_u03b2_506_, v_00_u03c3_507_, v_descr_508_);
return v_res_510_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(lean_object* v_a_511_, lean_object* v_x_512_){
_start:
{
if (!lean_is_scalar(v_x_512_))
{
lean_object* v_key_514_; lean_object* v_value_515_; lean_object* v_tail_516_; uint8_t v___x_517_; 
v_key_514_ = lean_ctor_get(v_x_512_, 0);
v_value_515_ = lean_ctor_get(v_x_512_, 1);
v_tail_516_ = lean_ctor_get(v_x_512_, 2);
v___x_517_ = lean_name_eq(v_key_514_, v_a_511_);
if (v___x_517_ == 0)
{
v_x_512_ = v_tail_516_;
goto _start;
}
else
{
lean_object* v___x_519_; 
lean_inc(v_value_515_);
v___x_519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_519_, 0, v_value_515_);
return v___x_519_;
}
}
else
{
lean_object* v___x_513_; 
v___x_513_ = lean_box(0);
return v___x_513_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_a_520_, lean_object* v_x_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(v_a_520_, v_x_521_);
lean_dec(v_x_521_);
lean_dec(v_a_520_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(lean_object* v_m_523_, lean_object* v_a_524_){
_start:
{
lean_object* v_buckets_525_; lean_object* v___x_526_; uint64_t v___y_528_; 
v_buckets_525_ = lean_ctor_get(v_m_523_, 1);
v___x_526_ = lean_array_get_size(v_buckets_525_);
if (lean_obj_tag(v_a_524_) == 0)
{
uint64_t v___x_542_; 
v___x_542_ = 1723ULL;
v___y_528_ = v___x_542_;
goto v___jp_527_;
}
else
{
uint64_t v_hash_543_; 
v_hash_543_ = lean_ctor_get_uint64(v_a_524_, sizeof(void*)*2);
v___y_528_ = v_hash_543_;
goto v___jp_527_;
}
v___jp_527_:
{
uint64_t v___x_529_; uint64_t v___x_530_; uint64_t v_fold_531_; uint64_t v___x_532_; uint64_t v___x_533_; uint64_t v___x_534_; size_t v___x_535_; size_t v___x_536_; size_t v___x_537_; size_t v___x_538_; size_t v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; 
v___x_529_ = 32ULL;
v___x_530_ = lean_uint64_shift_right(v___y_528_, v___x_529_);
v_fold_531_ = lean_uint64_xor(v___y_528_, v___x_530_);
v___x_532_ = 16ULL;
v___x_533_ = lean_uint64_shift_right(v_fold_531_, v___x_532_);
v___x_534_ = lean_uint64_xor(v_fold_531_, v___x_533_);
v___x_535_ = lean_uint64_to_usize(v___x_534_);
v___x_536_ = lean_usize_of_nat(v___x_526_);
v___x_537_ = ((size_t)1ULL);
v___x_538_ = lean_usize_sub(v___x_536_, v___x_537_);
v___x_539_ = lean_usize_land(v___x_535_, v___x_538_);
v___x_540_ = lean_array_uget_borrowed(v_buckets_525_, v___x_539_);
v___x_541_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(v_a_524_, v___x_540_);
return v___x_541_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg___boxed(lean_object* v_m_544_, lean_object* v_a_545_){
_start:
{
lean_object* v_res_546_; 
v_res_546_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_m_544_, v_a_545_);
lean_dec(v_a_545_);
lean_dec_ref(v_m_544_);
return v_res_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_keys_547_, lean_object* v_vals_548_, lean_object* v_i_549_, lean_object* v_k_550_){
_start:
{
lean_object* v___x_551_; uint8_t v___x_552_; 
v___x_551_ = lean_array_get_size(v_keys_547_);
v___x_552_ = lean_nat_dec_lt(v_i_549_, v___x_551_);
if (v___x_552_ == 0)
{
lean_object* v___x_553_; 
lean_dec(v_i_549_);
v___x_553_ = lean_box(0);
return v___x_553_;
}
else
{
lean_object* v_k_x27_554_; uint8_t v___x_555_; 
v_k_x27_554_ = lean_array_fget_borrowed(v_keys_547_, v_i_549_);
v___x_555_ = lean_name_eq(v_k_550_, v_k_x27_554_);
if (v___x_555_ == 0)
{
lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_556_ = lean_unsigned_to_nat(1u);
v___x_557_ = lean_nat_add(v_i_549_, v___x_556_);
lean_dec(v_i_549_);
v_i_549_ = v___x_557_;
goto _start;
}
else
{
lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_559_ = lean_array_fget_borrowed(v_vals_548_, v_i_549_);
lean_dec(v_i_549_);
lean_inc(v___x_559_);
v___x_560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
return v___x_560_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_keys_561_, lean_object* v_vals_562_, lean_object* v_i_563_, lean_object* v_k_564_){
_start:
{
lean_object* v_res_565_; 
v_res_565_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(v_keys_561_, v_vals_562_, v_i_563_, v_k_564_);
lean_dec(v_k_564_);
lean_dec_ref(v_vals_562_);
lean_dec_ref(v_keys_561_);
return v_res_565_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(lean_object* v_x_566_, size_t v_x_567_, lean_object* v_x_568_){
_start:
{
if (lean_ptr_tag(v_x_566_) == 0)
{
lean_object* v_es_569_; lean_object* v___x_570_; size_t v___x_571_; size_t v___x_572_; lean_object* v_j_573_; lean_object* v___x_574_; 
v_es_569_ = lean_ctor_get(v_x_566_, 0);
v___x_570_ = lean_box(2);
v___x_571_ = ((size_t)31ULL);
v___x_572_ = lean_usize_land(v_x_567_, v___x_571_);
v_j_573_ = lean_usize_to_nat(v___x_572_);
v___x_574_ = lean_array_get_borrowed(v___x_570_, v_es_569_, v_j_573_);
lean_dec(v_j_573_);
switch(lean_obj_tag(v___x_574_))
{
case 0:
{
lean_object* v_key_575_; lean_object* v_val_576_; uint8_t v___x_577_; 
v_key_575_ = lean_ctor_get(v___x_574_, 0);
v_val_576_ = lean_ctor_get(v___x_574_, 1);
v___x_577_ = lean_name_eq(v_x_568_, v_key_575_);
if (v___x_577_ == 0)
{
lean_object* v___x_578_; 
v___x_578_ = lean_box(0);
return v___x_578_;
}
else
{
lean_object* v___x_579_; 
lean_inc(v_val_576_);
v___x_579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_579_, 0, v_val_576_);
return v___x_579_;
}
}
case 1:
{
lean_object* v_node_580_; size_t v___x_581_; size_t v___x_582_; 
v_node_580_ = lean_ctor_get(v___x_574_, 0);
v___x_581_ = ((size_t)5ULL);
v___x_582_ = lean_usize_shift_right(v_x_567_, v___x_581_);
v_x_566_ = v_node_580_;
v_x_567_ = v___x_582_;
goto _start;
}
default: 
{
lean_object* v___x_584_; 
v___x_584_ = lean_box(0);
return v___x_584_;
}
}
}
else
{
lean_object* v_ks_585_; lean_object* v_vs_586_; lean_object* v___x_587_; lean_object* v___x_588_; 
v_ks_585_ = lean_ctor_get(v_x_566_, 0);
v_vs_586_ = lean_ctor_get(v_x_566_, 1);
v___x_587_ = lean_unsigned_to_nat(0u);
v___x_588_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(v_ks_585_, v_vs_586_, v___x_587_, v_x_568_);
return v___x_588_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_589_, lean_object* v_x_590_, lean_object* v_x_591_){
_start:
{
size_t v_x_996__boxed_592_; lean_object* v_res_593_; 
v_x_996__boxed_592_ = lean_unbox_usize(v_x_590_);
lean_dec(v_x_590_);
v_res_593_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(v_x_589_, v_x_996__boxed_592_, v_x_591_);
lean_dec(v_x_591_);
lean_dec_ref(v_x_589_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(lean_object* v_x_594_, lean_object* v_x_595_){
_start:
{
uint64_t v___y_597_; 
if (lean_obj_tag(v_x_595_) == 0)
{
uint64_t v___x_600_; 
v___x_600_ = 1723ULL;
v___y_597_ = v___x_600_;
goto v___jp_596_;
}
else
{
uint64_t v_hash_601_; 
v_hash_601_ = lean_ctor_get_uint64(v_x_595_, sizeof(void*)*2);
v___y_597_ = v_hash_601_;
goto v___jp_596_;
}
v___jp_596_:
{
size_t v___x_598_; lean_object* v___x_599_; 
v___x_598_ = lean_uint64_to_usize(v___y_597_);
v___x_599_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(v_x_594_, v___x_598_, v_x_595_);
return v___x_599_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg___boxed(lean_object* v_x_602_, lean_object* v_x_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(v_x_602_, v_x_603_);
lean_dec(v_x_603_);
lean_dec_ref(v_x_602_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(lean_object* v_x_605_, lean_object* v_x_606_){
_start:
{
uint8_t v_stage_u2081_607_; 
v_stage_u2081_607_ = lean_ctor_get_uint8(v_x_605_, sizeof(void*)*2);
if (v_stage_u2081_607_ == 0)
{
lean_object* v_map_u2081_608_; lean_object* v_map_u2082_609_; lean_object* v___x_610_; 
v_map_u2081_608_ = lean_ctor_get(v_x_605_, 0);
v_map_u2082_609_ = lean_ctor_get(v_x_605_, 1);
v___x_610_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(v_map_u2082_609_, v_x_606_);
if (!lean_is_scalar(v___x_610_))
{
return v___x_610_;
}
else
{
lean_object* v___x_611_; 
v___x_611_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_map_u2081_608_, v_x_606_);
return v___x_611_;
}
}
else
{
lean_object* v_map_u2081_612_; lean_object* v___x_613_; 
v_map_u2081_612_ = lean_ctor_get(v_x_605_, 0);
v___x_613_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_map_u2081_612_, v_x_606_);
return v___x_613_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg___boxed(lean_object* v_x_614_, lean_object* v_x_615_){
_start:
{
lean_object* v_res_616_; 
v_res_616_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_x_614_, v_x_615_);
lean_dec(v_x_615_);
lean_dec_ref(v_x_614_);
return v_res_616_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(lean_object* v_a_617_, lean_object* v_b_618_, lean_object* v_x_619_){
_start:
{
if (!lean_is_scalar(v_x_619_))
{
lean_object* v_key_620_; lean_object* v_value_621_; lean_object* v_tail_622_; lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_634_; 
v_key_620_ = lean_ctor_get(v_x_619_, 0);
v_value_621_ = lean_ctor_get(v_x_619_, 1);
v_tail_622_ = lean_ctor_get(v_x_619_, 2);
v_isSharedCheck_634_ = !lean_is_exclusive(v_x_619_);
if (v_isSharedCheck_634_ == 0)
{
v___x_624_ = v_x_619_;
v_isShared_625_ = v_isSharedCheck_634_;
goto v_resetjp_623_;
}
else
{
lean_inc(v_tail_622_);
lean_inc(v_value_621_);
lean_inc(v_key_620_);
lean_dec(v_x_619_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_634_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
uint8_t v___x_626_; 
v___x_626_ = lean_name_eq(v_key_620_, v_a_617_);
if (v___x_626_ == 0)
{
lean_object* v___x_627_; lean_object* v___x_629_; 
v___x_627_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(v_a_617_, v_b_618_, v_tail_622_);
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 2, v___x_627_);
v___x_629_ = v___x_624_;
goto v_reusejp_628_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v_key_620_);
lean_ctor_set(v_reuseFailAlloc_630_, 1, v_value_621_);
lean_ctor_set(v_reuseFailAlloc_630_, 2, v___x_627_);
v___x_629_ = v_reuseFailAlloc_630_;
goto v_reusejp_628_;
}
v_reusejp_628_:
{
return v___x_629_;
}
}
else
{
lean_object* v___x_632_; 
lean_dec(v_value_621_);
lean_dec(v_key_620_);
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 1, v_b_618_);
lean_ctor_set(v___x_624_, 0, v_a_617_);
v___x_632_ = v___x_624_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v_a_617_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v_b_618_);
lean_ctor_set(v_reuseFailAlloc_633_, 2, v_tail_622_);
v___x_632_ = v_reuseFailAlloc_633_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
return v___x_632_;
}
}
}
}
else
{
lean_dec(v_b_618_);
lean_dec(v_a_617_);
return v_x_619_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15___redArg(lean_object* v_x_635_, lean_object* v_x_636_){
_start:
{
if (!lean_is_scalar(v_x_636_))
{
lean_object* v_key_637_; lean_object* v_value_638_; lean_object* v_tail_639_; lean_object* v___x_641_; uint8_t v_isShared_642_; uint8_t v_isSharedCheck_665_; 
v_key_637_ = lean_ctor_get(v_x_636_, 0);
v_value_638_ = lean_ctor_get(v_x_636_, 1);
v_tail_639_ = lean_ctor_get(v_x_636_, 2);
v_isSharedCheck_665_ = !lean_is_exclusive(v_x_636_);
if (v_isSharedCheck_665_ == 0)
{
v___x_641_ = v_x_636_;
v_isShared_642_ = v_isSharedCheck_665_;
goto v_resetjp_640_;
}
else
{
lean_inc(v_tail_639_);
lean_inc(v_value_638_);
lean_inc(v_key_637_);
lean_dec(v_x_636_);
v___x_641_ = lean_box(0);
v_isShared_642_ = v_isSharedCheck_665_;
goto v_resetjp_640_;
}
v_resetjp_640_:
{
lean_object* v___x_643_; uint64_t v___y_645_; 
v___x_643_ = lean_array_get_size(v_x_635_);
if (lean_obj_tag(v_key_637_) == 0)
{
uint64_t v___x_663_; 
v___x_663_ = 1723ULL;
v___y_645_ = v___x_663_;
goto v___jp_644_;
}
else
{
uint64_t v_hash_664_; 
v_hash_664_ = lean_ctor_get_uint64(v_key_637_, sizeof(void*)*2);
v___y_645_ = v_hash_664_;
goto v___jp_644_;
}
v___jp_644_:
{
uint64_t v___x_646_; uint64_t v___x_647_; uint64_t v_fold_648_; uint64_t v___x_649_; uint64_t v___x_650_; uint64_t v___x_651_; size_t v___x_652_; size_t v___x_653_; size_t v___x_654_; size_t v___x_655_; size_t v___x_656_; lean_object* v___x_657_; lean_object* v___x_659_; 
v___x_646_ = 32ULL;
v___x_647_ = lean_uint64_shift_right(v___y_645_, v___x_646_);
v_fold_648_ = lean_uint64_xor(v___y_645_, v___x_647_);
v___x_649_ = 16ULL;
v___x_650_ = lean_uint64_shift_right(v_fold_648_, v___x_649_);
v___x_651_ = lean_uint64_xor(v_fold_648_, v___x_650_);
v___x_652_ = lean_uint64_to_usize(v___x_651_);
v___x_653_ = lean_usize_of_nat(v___x_643_);
v___x_654_ = ((size_t)1ULL);
v___x_655_ = lean_usize_sub(v___x_653_, v___x_654_);
v___x_656_ = lean_usize_land(v___x_652_, v___x_655_);
v___x_657_ = lean_array_uget_borrowed(v_x_635_, v___x_656_);
lean_inc(v___x_657_);
if (v_isShared_642_ == 0)
{
lean_ctor_set(v___x_641_, 2, v___x_657_);
v___x_659_ = v___x_641_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v_key_637_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v_value_638_);
lean_ctor_set(v_reuseFailAlloc_662_, 2, v___x_657_);
v___x_659_ = v_reuseFailAlloc_662_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
lean_object* v___x_660_; 
v___x_660_ = lean_array_uset(v_x_635_, v___x_656_, v___x_659_);
v_x_635_ = v___x_660_;
v_x_636_ = v_tail_639_;
goto _start;
}
}
}
}
else
{
return v_x_635_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13___redArg(lean_object* v_i_666_, lean_object* v_source_667_, lean_object* v_target_668_){
_start:
{
lean_object* v___x_669_; uint8_t v___x_670_; 
v___x_669_ = lean_array_get_size(v_source_667_);
v___x_670_ = lean_nat_dec_lt(v_i_666_, v___x_669_);
if (v___x_670_ == 0)
{
lean_dec_ref(v_source_667_);
lean_dec(v_i_666_);
return v_target_668_;
}
else
{
lean_object* v_xs_671_; lean_object* v_es_672_; lean_object* v___x_673_; lean_object* v_source_674_; lean_object* v_target_675_; lean_object* v___x_676_; lean_object* v___x_677_; 
v_xs_671_ = lean_ensure_exclusive_array(v_source_667_);
v_es_672_ = lean_array_fget_borrowed(v_xs_671_, v_i_666_);
v___x_673_ = lean_box(0);
v_source_674_ = lean_array_fset_exclusive_no_dec(v_xs_671_, v_i_666_, v___x_673_);
v_target_675_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15___redArg(v_target_668_, v_es_672_);
v___x_676_ = lean_unsigned_to_nat(1u);
v___x_677_ = lean_nat_add(v_i_666_, v___x_676_);
lean_dec(v_i_666_);
v_i_666_ = v___x_677_;
v_source_667_ = v_source_674_;
v_target_668_ = v_target_675_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9___redArg(lean_object* v_data_679_){
_start:
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v_nbuckets_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_680_ = lean_array_get_size(v_data_679_);
v___x_681_ = lean_unsigned_to_nat(2u);
v_nbuckets_682_ = lean_nat_mul(v___x_680_, v___x_681_);
v___x_683_ = lean_unsigned_to_nat(0u);
v___x_684_ = lean_box(0);
v___x_685_ = lean_mk_array(v_nbuckets_682_, v___x_684_);
v___x_686_ = lean_array_propagate_mark(v_data_679_, v___x_685_);
v___x_687_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13___redArg(v___x_683_, v_data_679_, v___x_686_);
return v___x_687_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(lean_object* v_a_688_, lean_object* v_x_689_){
_start:
{
if (!lean_is_scalar(v_x_689_))
{
lean_object* v_key_691_; lean_object* v_tail_692_; uint8_t v___x_693_; 
v_key_691_ = lean_ctor_get(v_x_689_, 0);
v_tail_692_ = lean_ctor_get(v_x_689_, 2);
v___x_693_ = lean_name_eq(v_key_691_, v_a_688_);
if (v___x_693_ == 0)
{
v_x_689_ = v_tail_692_;
goto _start;
}
else
{
return v___x_693_;
}
}
else
{
uint8_t v___x_690_; 
v___x_690_ = 0;
return v___x_690_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg___boxed(lean_object* v_a_695_, lean_object* v_x_696_){
_start:
{
uint8_t v_res_697_; lean_object* v_r_698_; 
v_res_697_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(v_a_695_, v_x_696_);
lean_dec(v_x_696_);
lean_dec(v_a_695_);
v_r_698_ = lean_box(v_res_697_);
return v_r_698_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4___redArg(lean_object* v_m_699_, lean_object* v_a_700_, lean_object* v_b_701_){
_start:
{
lean_object* v_size_702_; lean_object* v_buckets_703_; lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_749_; 
v_size_702_ = lean_ctor_get(v_m_699_, 0);
v_buckets_703_ = lean_ctor_get(v_m_699_, 1);
v_isSharedCheck_749_ = !lean_is_exclusive(v_m_699_);
if (v_isSharedCheck_749_ == 0)
{
v___x_705_ = v_m_699_;
v_isShared_706_ = v_isSharedCheck_749_;
goto v_resetjp_704_;
}
else
{
lean_inc(v_buckets_703_);
lean_inc(v_size_702_);
lean_dec(v_m_699_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_749_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
lean_object* v___x_707_; uint64_t v___y_709_; 
v___x_707_ = lean_array_get_size(v_buckets_703_);
if (lean_obj_tag(v_a_700_) == 0)
{
uint64_t v___x_747_; 
v___x_747_ = 1723ULL;
v___y_709_ = v___x_747_;
goto v___jp_708_;
}
else
{
uint64_t v_hash_748_; 
v_hash_748_ = lean_ctor_get_uint64(v_a_700_, sizeof(void*)*2);
v___y_709_ = v_hash_748_;
goto v___jp_708_;
}
v___jp_708_:
{
uint64_t v___x_710_; uint64_t v___x_711_; uint64_t v_fold_712_; uint64_t v___x_713_; uint64_t v___x_714_; uint64_t v___x_715_; size_t v___x_716_; size_t v___x_717_; size_t v___x_718_; size_t v___x_719_; size_t v___x_720_; lean_object* v_bkt_721_; uint8_t v___x_722_; 
v___x_710_ = 32ULL;
v___x_711_ = lean_uint64_shift_right(v___y_709_, v___x_710_);
v_fold_712_ = lean_uint64_xor(v___y_709_, v___x_711_);
v___x_713_ = 16ULL;
v___x_714_ = lean_uint64_shift_right(v_fold_712_, v___x_713_);
v___x_715_ = lean_uint64_xor(v_fold_712_, v___x_714_);
v___x_716_ = lean_uint64_to_usize(v___x_715_);
v___x_717_ = lean_usize_of_nat(v___x_707_);
v___x_718_ = ((size_t)1ULL);
v___x_719_ = lean_usize_sub(v___x_717_, v___x_718_);
v___x_720_ = lean_usize_land(v___x_716_, v___x_719_);
v_bkt_721_ = lean_array_uget_borrowed(v_buckets_703_, v___x_720_);
v___x_722_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(v_a_700_, v_bkt_721_);
if (v___x_722_ == 0)
{
lean_object* v___x_723_; lean_object* v_size_x27_724_; lean_object* v___x_725_; lean_object* v_buckets_x27_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; uint8_t v___x_732_; 
v___x_723_ = lean_unsigned_to_nat(1u);
v_size_x27_724_ = lean_nat_add(v_size_702_, v___x_723_);
lean_dec(v_size_702_);
lean_inc(v_bkt_721_);
v___x_725_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_725_, 0, v_a_700_);
lean_ctor_set(v___x_725_, 1, v_b_701_);
lean_ctor_set(v___x_725_, 2, v_bkt_721_);
v_buckets_x27_726_ = lean_array_uset(v_buckets_703_, v___x_720_, v___x_725_);
v___x_727_ = lean_unsigned_to_nat(4u);
v___x_728_ = lean_nat_mul(v_size_x27_724_, v___x_727_);
v___x_729_ = lean_unsigned_to_nat(3u);
v___x_730_ = lean_nat_div(v___x_728_, v___x_729_);
lean_dec(v___x_728_);
v___x_731_ = lean_array_get_size(v_buckets_x27_726_);
v___x_732_ = lean_nat_dec_le(v___x_730_, v___x_731_);
lean_dec(v___x_730_);
if (v___x_732_ == 0)
{
lean_object* v_val_733_; lean_object* v___x_735_; 
v_val_733_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9___redArg(v_buckets_x27_726_);
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 1, v_val_733_);
lean_ctor_set(v___x_705_, 0, v_size_x27_724_);
v___x_735_ = v___x_705_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v_size_x27_724_);
lean_ctor_set(v_reuseFailAlloc_736_, 1, v_val_733_);
v___x_735_ = v_reuseFailAlloc_736_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
return v___x_735_;
}
}
else
{
lean_object* v___x_738_; 
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 1, v_buckets_x27_726_);
lean_ctor_set(v___x_705_, 0, v_size_x27_724_);
v___x_738_ = v___x_705_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v_size_x27_724_);
lean_ctor_set(v_reuseFailAlloc_739_, 1, v_buckets_x27_726_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
return v___x_738_;
}
}
}
else
{
lean_object* v___x_740_; lean_object* v_buckets_x27_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_745_; 
lean_inc(v_bkt_721_);
v___x_740_ = lean_box(0);
v_buckets_x27_741_ = lean_array_uset(v_buckets_703_, v___x_720_, v___x_740_);
v___x_742_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(v_a_700_, v_b_701_, v_bkt_721_);
v___x_743_ = lean_array_uset(v_buckets_x27_741_, v___x_720_, v___x_742_);
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 1, v___x_743_);
v___x_745_ = v___x_705_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v_size_702_);
lean_ctor_set(v_reuseFailAlloc_746_, 1, v___x_743_);
v___x_745_ = v_reuseFailAlloc_746_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
return v___x_745_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10___redArg(lean_object* v_x_750_, lean_object* v_x_751_, lean_object* v_x_752_, lean_object* v_x_753_){
_start:
{
lean_object* v_ks_754_; lean_object* v_vs_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_779_; 
v_ks_754_ = lean_ctor_get(v_x_750_, 0);
v_vs_755_ = lean_ctor_get(v_x_750_, 1);
v_isSharedCheck_779_ = !lean_is_exclusive(v_x_750_);
if (v_isSharedCheck_779_ == 0)
{
v___x_757_ = v_x_750_;
v_isShared_758_ = v_isSharedCheck_779_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_vs_755_);
lean_inc(v_ks_754_);
lean_dec(v_x_750_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_779_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v___x_759_; uint8_t v___x_760_; 
v___x_759_ = lean_array_get_size(v_ks_754_);
v___x_760_ = lean_nat_dec_lt(v_x_751_, v___x_759_);
if (v___x_760_ == 0)
{
lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_764_; 
lean_dec(v_x_751_);
v___x_761_ = lean_array_push(v_ks_754_, v_x_752_);
v___x_762_ = lean_array_push(v_vs_755_, v_x_753_);
if (v_isShared_758_ == 0)
{
lean_ctor_set(v___x_757_, 1, v___x_762_);
lean_ctor_set(v___x_757_, 0, v___x_761_);
v___x_764_ = v___x_757_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v___x_761_);
lean_ctor_set(v_reuseFailAlloc_765_, 1, v___x_762_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
return v___x_764_;
}
}
else
{
lean_object* v_k_x27_766_; uint8_t v___x_767_; 
v_k_x27_766_ = lean_array_fget_borrowed(v_ks_754_, v_x_751_);
v___x_767_ = lean_name_eq(v_x_752_, v_k_x27_766_);
if (v___x_767_ == 0)
{
lean_object* v___x_769_; 
if (v_isShared_758_ == 0)
{
v___x_769_ = v___x_757_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_ks_754_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v_vs_755_);
v___x_769_ = v_reuseFailAlloc_773_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
lean_object* v___x_770_; lean_object* v___x_771_; 
v___x_770_ = lean_unsigned_to_nat(1u);
v___x_771_ = lean_nat_add(v_x_751_, v___x_770_);
lean_dec(v_x_751_);
v_x_750_ = v___x_769_;
v_x_751_ = v___x_771_;
goto _start;
}
}
else
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_777_; 
v___x_774_ = lean_array_fset(v_ks_754_, v_x_751_, v_x_752_);
v___x_775_ = lean_array_fset(v_vs_755_, v_x_751_, v_x_753_);
lean_dec(v_x_751_);
if (v_isShared_758_ == 0)
{
lean_ctor_set(v___x_757_, 1, v___x_775_);
lean_ctor_set(v___x_757_, 0, v___x_774_);
v___x_777_ = v___x_757_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v___x_774_);
lean_ctor_set(v_reuseFailAlloc_778_, 1, v___x_775_);
v___x_777_ = v_reuseFailAlloc_778_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
return v___x_777_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8___redArg(lean_object* v_n_780_, lean_object* v_k_781_, lean_object* v_v_782_){
_start:
{
lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_783_ = lean_unsigned_to_nat(0u);
v___x_784_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10___redArg(v_n_780_, v___x_783_, v_k_781_, v_v_782_);
return v___x_784_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_785_; 
v___x_785_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(lean_object* v_x_786_, size_t v_x_787_, size_t v_x_788_, lean_object* v_x_789_, lean_object* v_x_790_){
_start:
{
if (lean_ptr_tag(v_x_786_) == 0)
{
lean_object* v_es_791_; size_t v___x_792_; size_t v___x_793_; lean_object* v_j_794_; lean_object* v___x_795_; uint8_t v___x_796_; 
v_es_791_ = lean_ctor_get(v_x_786_, 0);
v___x_792_ = ((size_t)31ULL);
v___x_793_ = lean_usize_land(v_x_787_, v___x_792_);
v_j_794_ = lean_usize_to_nat(v___x_793_);
v___x_795_ = lean_array_get_size(v_es_791_);
v___x_796_ = lean_nat_dec_lt(v_j_794_, v___x_795_);
if (v___x_796_ == 0)
{
lean_dec(v_j_794_);
lean_dec(v_x_790_);
lean_dec(v_x_789_);
return v_x_786_;
}
else
{
lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_836_; 
lean_inc_ref(v_es_791_);
v_isSharedCheck_836_ = !lean_is_exclusive(v_x_786_);
if (v_isSharedCheck_836_ == 0)
{
lean_object* v_unused_837_; 
v_unused_837_ = lean_ctor_get(v_x_786_, 0);
lean_dec(v_unused_837_);
v___x_798_ = v_x_786_;
v_isShared_799_ = v_isSharedCheck_836_;
goto v_resetjp_797_;
}
else
{
lean_dec(v_x_786_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_836_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v_xs_800_; lean_object* v_v_801_; lean_object* v___x_802_; lean_object* v_xs_x27_803_; lean_object* v___y_805_; 
v_xs_800_ = lean_ensure_exclusive_array(v_es_791_);
v_v_801_ = lean_array_fget_borrowed(v_xs_800_, v_j_794_);
v___x_802_ = lean_box(0);
v_xs_x27_803_ = lean_array_fset_exclusive_no_dec(v_xs_800_, v_j_794_, v___x_802_);
switch(lean_obj_tag(v_v_801_))
{
case 0:
{
lean_object* v_key_810_; lean_object* v_val_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_821_; 
v_key_810_ = lean_ctor_get(v_v_801_, 0);
v_val_811_ = lean_ctor_get(v_v_801_, 1);
v_isSharedCheck_821_ = !lean_is_exclusive(v_v_801_);
if (v_isSharedCheck_821_ == 0)
{
v___x_813_ = v_v_801_;
v_isShared_814_ = v_isSharedCheck_821_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_val_811_);
lean_inc(v_key_810_);
lean_dec(v_v_801_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_821_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
uint8_t v___x_815_; 
v___x_815_ = lean_name_eq(v_x_789_, v_key_810_);
if (v___x_815_ == 0)
{
lean_object* v___x_816_; lean_object* v___x_817_; 
lean_del_object(v___x_813_);
v___x_816_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_810_, v_val_811_, v_x_789_, v_x_790_);
v___x_817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_817_, 0, v___x_816_);
v___y_805_ = v___x_817_;
goto v___jp_804_;
}
else
{
lean_object* v___x_819_; 
lean_dec(v_val_811_);
lean_dec(v_key_810_);
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 1, v_x_790_);
lean_ctor_set(v___x_813_, 0, v_x_789_);
v___x_819_ = v___x_813_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v_x_789_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v_x_790_);
v___x_819_ = v_reuseFailAlloc_820_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
v___y_805_ = v___x_819_;
goto v___jp_804_;
}
}
}
}
case 1:
{
lean_object* v_node_822_; lean_object* v___x_824_; uint8_t v_isShared_825_; uint8_t v_isSharedCheck_834_; 
v_node_822_ = lean_ctor_get(v_v_801_, 0);
v_isSharedCheck_834_ = !lean_is_exclusive(v_v_801_);
if (v_isSharedCheck_834_ == 0)
{
v___x_824_ = v_v_801_;
v_isShared_825_ = v_isSharedCheck_834_;
goto v_resetjp_823_;
}
else
{
lean_inc(v_node_822_);
lean_dec(v_v_801_);
v___x_824_ = lean_box(0);
v_isShared_825_ = v_isSharedCheck_834_;
goto v_resetjp_823_;
}
v_resetjp_823_:
{
size_t v___x_826_; size_t v___x_827_; size_t v___x_828_; size_t v___x_829_; lean_object* v___x_830_; lean_object* v___x_832_; 
v___x_826_ = ((size_t)5ULL);
v___x_827_ = lean_usize_shift_right(v_x_787_, v___x_826_);
v___x_828_ = ((size_t)1ULL);
v___x_829_ = lean_usize_add(v_x_788_, v___x_828_);
v___x_830_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_node_822_, v___x_827_, v___x_829_, v_x_789_, v_x_790_);
if (v_isShared_825_ == 0)
{
lean_ctor_set(v___x_824_, 0, v___x_830_);
v___x_832_ = v___x_824_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v___x_830_);
v___x_832_ = v_reuseFailAlloc_833_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
v___y_805_ = v___x_832_;
goto v___jp_804_;
}
}
}
default: 
{
lean_object* v___x_835_; 
v___x_835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_835_, 0, v_x_789_);
lean_ctor_set(v___x_835_, 1, v_x_790_);
v___y_805_ = v___x_835_;
goto v___jp_804_;
}
}
v___jp_804_:
{
lean_object* v___x_806_; lean_object* v___x_808_; 
v___x_806_ = lean_array_fset(v_xs_x27_803_, v_j_794_, v___y_805_);
lean_dec(v_j_794_);
if (v_isShared_799_ == 0)
{
lean_ctor_set(v___x_798_, 0, v___x_806_);
v___x_808_ = v___x_798_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v___x_806_);
v___x_808_ = v_reuseFailAlloc_809_;
goto v_reusejp_807_;
}
v_reusejp_807_:
{
return v___x_808_;
}
}
}
}
}
else
{
lean_object* v_ks_838_; lean_object* v_vs_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_857_; 
v_ks_838_ = lean_ctor_get(v_x_786_, 0);
v_vs_839_ = lean_ctor_get(v_x_786_, 1);
v_isSharedCheck_857_ = !lean_is_exclusive(v_x_786_);
if (v_isSharedCheck_857_ == 0)
{
v___x_841_ = v_x_786_;
v_isShared_842_ = v_isSharedCheck_857_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_vs_839_);
lean_inc(v_ks_838_);
lean_dec(v_x_786_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_857_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v___x_844_; 
if (v_isShared_842_ == 0)
{
v___x_844_ = v___x_841_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v_ks_838_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v_vs_839_);
v___x_844_ = v_reuseFailAlloc_856_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
lean_object* v_newNode_845_; size_t v___x_846_; uint8_t v___x_847_; 
v_newNode_845_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8___redArg(v___x_844_, v_x_789_, v_x_790_);
v___x_846_ = ((size_t)7ULL);
v___x_847_ = lean_usize_dec_le(v___x_846_, v_x_788_);
if (v___x_847_ == 0)
{
lean_object* v___x_848_; lean_object* v___x_849_; uint8_t v___x_850_; 
v___x_848_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_845_);
v___x_849_ = lean_unsigned_to_nat(4u);
v___x_850_ = lean_nat_dec_lt(v___x_848_, v___x_849_);
lean_dec(v___x_848_);
if (v___x_850_ == 0)
{
lean_object* v_ks_851_; lean_object* v_vs_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
v_ks_851_ = lean_ctor_get(v_newNode_845_, 0);
lean_inc_ref(v_ks_851_);
v_vs_852_ = lean_ctor_get(v_newNode_845_, 1);
lean_inc_ref(v_vs_852_);
lean_dec_ref(v_newNode_845_);
v___x_853_ = lean_unsigned_to_nat(0u);
v___x_854_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0);
v___x_855_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(v_x_788_, v_ks_851_, v_vs_852_, v___x_853_, v___x_854_);
lean_dec_ref(v_vs_852_);
lean_dec_ref(v_ks_851_);
return v___x_855_;
}
else
{
return v_newNode_845_;
}
}
else
{
return v_newNode_845_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(size_t v_depth_858_, lean_object* v_keys_859_, lean_object* v_vals_860_, lean_object* v_i_861_, lean_object* v_entries_862_){
_start:
{
lean_object* v___x_863_; uint8_t v___x_864_; 
v___x_863_ = lean_array_get_size(v_keys_859_);
v___x_864_ = lean_nat_dec_lt(v_i_861_, v___x_863_);
if (v___x_864_ == 0)
{
lean_dec(v_i_861_);
return v_entries_862_;
}
else
{
lean_object* v_k_865_; lean_object* v_v_866_; uint64_t v___y_868_; 
v_k_865_ = lean_array_fget_borrowed(v_keys_859_, v_i_861_);
v_v_866_ = lean_array_fget_borrowed(v_vals_860_, v_i_861_);
if (lean_obj_tag(v_k_865_) == 0)
{
uint64_t v___x_879_; 
v___x_879_ = 1723ULL;
v___y_868_ = v___x_879_;
goto v___jp_867_;
}
else
{
uint64_t v_hash_880_; 
v_hash_880_ = lean_ctor_get_uint64(v_k_865_, sizeof(void*)*2);
v___y_868_ = v_hash_880_;
goto v___jp_867_;
}
v___jp_867_:
{
size_t v_h_869_; size_t v___x_870_; lean_object* v___x_871_; size_t v___x_872_; size_t v___x_873_; size_t v___x_874_; size_t v_h_875_; lean_object* v___x_876_; lean_object* v___x_877_; 
v_h_869_ = lean_uint64_to_usize(v___y_868_);
v___x_870_ = ((size_t)5ULL);
v___x_871_ = lean_unsigned_to_nat(1u);
v___x_872_ = ((size_t)1ULL);
v___x_873_ = lean_usize_sub(v_depth_858_, v___x_872_);
v___x_874_ = lean_usize_mul(v___x_870_, v___x_873_);
v_h_875_ = lean_usize_shift_right(v_h_869_, v___x_874_);
v___x_876_ = lean_nat_add(v_i_861_, v___x_871_);
lean_dec(v_i_861_);
lean_inc(v_v_866_);
lean_inc(v_k_865_);
v___x_877_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_entries_862_, v_h_875_, v_depth_858_, v_k_865_, v_v_866_);
v_i_861_ = v___x_876_;
v_entries_862_ = v___x_877_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg___boxed(lean_object* v_depth_881_, lean_object* v_keys_882_, lean_object* v_vals_883_, lean_object* v_i_884_, lean_object* v_entries_885_){
_start:
{
size_t v_depth_boxed_886_; lean_object* v_res_887_; 
v_depth_boxed_886_ = lean_unbox_usize(v_depth_881_);
lean_dec(v_depth_881_);
v_res_887_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(v_depth_boxed_886_, v_keys_882_, v_vals_883_, v_i_884_, v_entries_885_);
lean_dec_ref(v_vals_883_);
lean_dec_ref(v_keys_882_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_x_888_, lean_object* v_x_889_, lean_object* v_x_890_, lean_object* v_x_891_, lean_object* v_x_892_){
_start:
{
size_t v_x_1374__boxed_893_; size_t v_x_1375__boxed_894_; lean_object* v_res_895_; 
v_x_1374__boxed_893_ = lean_unbox_usize(v_x_889_);
lean_dec(v_x_889_);
v_x_1375__boxed_894_ = lean_unbox_usize(v_x_890_);
lean_dec(v_x_890_);
v_res_895_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_x_888_, v_x_1374__boxed_893_, v_x_1375__boxed_894_, v_x_891_, v_x_892_);
return v_res_895_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3___redArg(lean_object* v_x_896_, lean_object* v_x_897_, lean_object* v_x_898_){
_start:
{
uint64_t v___y_900_; 
if (lean_obj_tag(v_x_897_) == 0)
{
uint64_t v___x_904_; 
v___x_904_ = 1723ULL;
v___y_900_ = v___x_904_;
goto v___jp_899_;
}
else
{
uint64_t v_hash_905_; 
v_hash_905_ = lean_ctor_get_uint64(v_x_897_, sizeof(void*)*2);
v___y_900_ = v_hash_905_;
goto v___jp_899_;
}
v___jp_899_:
{
size_t v___x_901_; size_t v___x_902_; lean_object* v___x_903_; 
v___x_901_ = lean_uint64_to_usize(v___y_900_);
v___x_902_ = ((size_t)1ULL);
v___x_903_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_x_896_, v___x_901_, v___x_902_, v_x_897_, v_x_898_);
return v___x_903_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(lean_object* v_x_906_, lean_object* v_x_907_, lean_object* v_x_908_){
_start:
{
uint8_t v_stage_u2081_909_; 
v_stage_u2081_909_ = lean_ctor_get_uint8(v_x_906_, sizeof(void*)*2);
if (v_stage_u2081_909_ == 0)
{
lean_object* v_map_u2081_910_; lean_object* v_map_u2082_911_; lean_object* v___x_913_; uint8_t v_isShared_914_; uint8_t v_isSharedCheck_919_; 
v_map_u2081_910_ = lean_ctor_get(v_x_906_, 0);
v_map_u2082_911_ = lean_ctor_get(v_x_906_, 1);
v_isSharedCheck_919_ = !lean_is_exclusive(v_x_906_);
if (v_isSharedCheck_919_ == 0)
{
v___x_913_ = v_x_906_;
v_isShared_914_ = v_isSharedCheck_919_;
goto v_resetjp_912_;
}
else
{
lean_inc(v_map_u2082_911_);
lean_inc(v_map_u2081_910_);
lean_dec(v_x_906_);
v___x_913_ = lean_box(0);
v_isShared_914_ = v_isSharedCheck_919_;
goto v_resetjp_912_;
}
v_resetjp_912_:
{
lean_object* v___x_915_; lean_object* v___x_917_; 
v___x_915_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3___redArg(v_map_u2082_911_, v_x_907_, v_x_908_);
if (v_isShared_914_ == 0)
{
lean_ctor_set(v___x_913_, 1, v___x_915_);
v___x_917_ = v___x_913_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v_map_u2081_910_);
lean_ctor_set(v_reuseFailAlloc_918_, 1, v___x_915_);
lean_ctor_set_uint8(v_reuseFailAlloc_918_, sizeof(void*)*2, v_stage_u2081_909_);
v___x_917_ = v_reuseFailAlloc_918_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
return v___x_917_;
}
}
}
else
{
lean_object* v_map_u2081_920_; lean_object* v_map_u2082_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_929_; 
v_map_u2081_920_ = lean_ctor_get(v_x_906_, 0);
v_map_u2082_921_ = lean_ctor_get(v_x_906_, 1);
v_isSharedCheck_929_ = !lean_is_exclusive(v_x_906_);
if (v_isSharedCheck_929_ == 0)
{
v___x_923_ = v_x_906_;
v_isShared_924_ = v_isSharedCheck_929_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_map_u2082_921_);
lean_inc(v_map_u2081_920_);
lean_dec(v_x_906_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_929_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v___x_925_; lean_object* v___x_927_; 
v___x_925_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4___redArg(v_map_u2081_920_, v_x_907_, v_x_908_);
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 0, v___x_925_);
v___x_927_ = v___x_923_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v___x_925_);
lean_ctor_set(v_reuseFailAlloc_928_, 1, v_map_u2082_921_);
lean_ctor_set_uint8(v_reuseFailAlloc_928_, sizeof(void*)*2, v_stage_u2081_909_);
v___x_927_ = v_reuseFailAlloc_928_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
return v___x_927_;
}
}
}
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0(void){
_start:
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; 
v___x_930_ = lean_unsigned_to_nat(32u);
v___x_931_ = lean_mk_empty_array_with_capacity(v___x_930_);
v___x_932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_932_, 0, v___x_931_);
return v___x_932_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1(void){
_start:
{
size_t v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_933_ = ((size_t)5ULL);
v___x_934_ = lean_unsigned_to_nat(0u);
v___x_935_ = lean_unsigned_to_nat(32u);
v___x_936_ = lean_mk_empty_array_with_capacity(v___x_935_);
v___x_937_ = lean_obj_once(&l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0, &l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0);
v___x_938_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_938_, 0, v___x_937_);
lean_ctor_set(v___x_938_, 1, v___x_936_);
lean_ctor_set(v___x_938_, 2, v___x_934_);
lean_ctor_set(v___x_938_, 3, v___x_934_);
lean_ctor_set_usize(v___x_938_, 4, v___x_933_);
return v___x_938_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(lean_object* v_scopedEntries_939_, lean_object* v_ns_940_, lean_object* v_b_941_){
_start:
{
lean_object* v___x_942_; 
v___x_942_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_scopedEntries_939_, v_ns_940_);
if (!lean_is_scalar(v___x_942_))
{
lean_object* v_val_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v_val_946_ = lean_ctor_get(v___x_942_, 0);
lean_inc(v_val_946_);
lean_dec_ref_known(v___x_942_, 1);
v___x_947_ = l_Lean_PersistentArray_push___redArg(v_val_946_, v_b_941_);
v___x_948_ = l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(v_scopedEntries_939_, v_ns_940_, v___x_947_);
return v___x_948_;
}
else
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
v___x_943_ = lean_obj_once(&l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1, &l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1);
v___x_944_ = l_Lean_PersistentArray_push___redArg(v___x_943_, v_b_941_);
v___x_945_ = l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(v_scopedEntries_939_, v_ns_940_, v___x_944_);
return v___x_945_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_ScopedEntries_insert(lean_object* v_00_u03b2_949_, lean_object* v_scopedEntries_950_, lean_object* v_ns_951_, lean_object* v_b_952_){
_start:
{
lean_object* v___x_953_; 
v___x_953_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_scopedEntries_950_, v_ns_951_, v_b_952_);
return v___x_953_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0(lean_object* v_00_u03b2_954_, lean_object* v_x_955_, lean_object* v_x_956_){
_start:
{
lean_object* v___x_957_; 
v___x_957_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_x_955_, v_x_956_);
return v___x_957_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___boxed(lean_object* v_00_u03b2_958_, lean_object* v_x_959_, lean_object* v_x_960_){
_start:
{
lean_object* v_res_961_; 
v_res_961_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0(v_00_u03b2_958_, v_x_959_, v_x_960_);
lean_dec(v_x_960_);
lean_dec_ref(v_x_959_);
return v_res_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1(lean_object* v_00_u03b2_962_, lean_object* v_x_963_, lean_object* v_x_964_, lean_object* v_x_965_){
_start:
{
lean_object* v___x_966_; 
v___x_966_ = l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(v_x_963_, v_x_964_, v_x_965_);
return v___x_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0(lean_object* v_00_u03b2_967_, lean_object* v_x_968_, lean_object* v_x_969_){
_start:
{
lean_object* v___x_970_; 
v___x_970_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(v_x_968_, v_x_969_);
return v___x_970_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_971_, lean_object* v_x_972_, lean_object* v_x_973_){
_start:
{
lean_object* v_res_974_; 
v_res_974_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0(v_00_u03b2_971_, v_x_972_, v_x_973_);
lean_dec(v_x_973_);
lean_dec_ref(v_x_972_);
return v_res_974_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1(lean_object* v_00_u03b2_975_, lean_object* v_m_976_, lean_object* v_a_977_){
_start:
{
lean_object* v___x_978_; 
v___x_978_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_m_976_, v_a_977_);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___boxed(lean_object* v_00_u03b2_979_, lean_object* v_m_980_, lean_object* v_a_981_){
_start:
{
lean_object* v_res_982_; 
v_res_982_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1(v_00_u03b2_979_, v_m_980_, v_a_981_);
lean_dec(v_a_981_);
lean_dec_ref(v_m_980_);
return v_res_982_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3(lean_object* v_00_u03b2_983_, lean_object* v_x_984_, lean_object* v_x_985_, lean_object* v_x_986_){
_start:
{
lean_object* v___x_987_; 
v___x_987_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3___redArg(v_x_984_, v_x_985_, v_x_986_);
return v___x_987_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4(lean_object* v_00_u03b2_988_, lean_object* v_m_989_, lean_object* v_a_990_, lean_object* v_b_991_){
_start:
{
lean_object* v___x_992_; 
v___x_992_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4___redArg(v_m_989_, v_a_990_, v_b_991_);
return v___x_992_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_993_, lean_object* v_x_994_, size_t v_x_995_, lean_object* v_x_996_){
_start:
{
lean_object* v___x_997_; 
v___x_997_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(v_x_994_, v_x_995_, v_x_996_);
return v___x_997_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_998_, lean_object* v_x_999_, lean_object* v_x_1000_, lean_object* v_x_1001_){
_start:
{
size_t v_x_1677__boxed_1002_; lean_object* v_res_1003_; 
v_x_1677__boxed_1002_ = lean_unbox_usize(v_x_1000_);
lean_dec(v_x_1000_);
v_res_1003_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1(v_00_u03b2_998_, v_x_999_, v_x_1677__boxed_1002_, v_x_1001_);
lean_dec(v_x_1001_);
lean_dec_ref(v_x_999_);
return v_res_1003_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1004_, lean_object* v_a_1005_, lean_object* v_x_1006_){
_start:
{
lean_object* v___x_1007_; 
v___x_1007_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(v_a_1005_, v_x_1006_);
return v___x_1007_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1008_, lean_object* v_a_1009_, lean_object* v_x_1010_){
_start:
{
lean_object* v_res_1011_; 
v_res_1011_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3(v_00_u03b2_1008_, v_a_1009_, v_x_1010_);
lean_dec(v_x_1010_);
lean_dec(v_a_1009_);
return v_res_1011_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_1012_, lean_object* v_x_1013_, size_t v_x_1014_, size_t v_x_1015_, lean_object* v_x_1016_, lean_object* v_x_1017_){
_start:
{
lean_object* v___x_1018_; 
v___x_1018_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_x_1013_, v_x_1014_, v_x_1015_, v_x_1016_, v_x_1017_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b2_1019_, lean_object* v_x_1020_, lean_object* v_x_1021_, lean_object* v_x_1022_, lean_object* v_x_1023_, lean_object* v_x_1024_){
_start:
{
size_t v_x_1693__boxed_1025_; size_t v_x_1694__boxed_1026_; lean_object* v_res_1027_; 
v_x_1693__boxed_1025_ = lean_unbox_usize(v_x_1021_);
lean_dec(v_x_1021_);
v_x_1694__boxed_1026_ = lean_unbox_usize(v_x_1022_);
lean_dec(v_x_1022_);
v_res_1027_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6(v_00_u03b2_1019_, v_x_1020_, v_x_1693__boxed_1025_, v_x_1694__boxed_1026_, v_x_1023_, v_x_1024_);
return v_res_1027_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8(lean_object* v_00_u03b2_1028_, lean_object* v_a_1029_, lean_object* v_x_1030_){
_start:
{
uint8_t v___x_1031_; 
v___x_1031_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(v_a_1029_, v_x_1030_);
return v___x_1031_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___boxed(lean_object* v_00_u03b2_1032_, lean_object* v_a_1033_, lean_object* v_x_1034_){
_start:
{
uint8_t v_res_1035_; lean_object* v_r_1036_; 
v_res_1035_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8(v_00_u03b2_1032_, v_a_1033_, v_x_1034_);
lean_dec(v_x_1034_);
lean_dec(v_a_1033_);
v_r_1036_ = lean_box(v_res_1035_);
return v_r_1036_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9(lean_object* v_00_u03b2_1037_, lean_object* v_data_1038_){
_start:
{
lean_object* v___x_1039_; 
v___x_1039_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9___redArg(v_data_1038_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10(lean_object* v_00_u03b2_1040_, lean_object* v_a_1041_, lean_object* v_b_1042_, lean_object* v_x_1043_){
_start:
{
lean_object* v___x_1044_; 
v___x_1044_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(v_a_1041_, v_b_1042_, v_x_1043_);
return v___x_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1045_, lean_object* v_keys_1046_, lean_object* v_vals_1047_, lean_object* v_heq_1048_, lean_object* v_i_1049_, lean_object* v_k_1050_){
_start:
{
lean_object* v___x_1051_; 
v___x_1051_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(v_keys_1046_, v_vals_1047_, v_i_1049_, v_k_1050_);
return v___x_1051_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1052_, lean_object* v_keys_1053_, lean_object* v_vals_1054_, lean_object* v_heq_1055_, lean_object* v_i_1056_, lean_object* v_k_1057_){
_start:
{
lean_object* v_res_1058_; 
v_res_1058_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_1052_, v_keys_1053_, v_vals_1054_, v_heq_1055_, v_i_1056_, v_k_1057_);
lean_dec(v_k_1057_);
lean_dec_ref(v_vals_1054_);
lean_dec_ref(v_keys_1053_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(lean_object* v_descr_1096_, lean_object* v_a_1097_, lean_object* v_as_1098_, size_t v_sz_1099_, size_t v_i_1100_, lean_object* v_b_1101_, lean_object* v___y_1102_){
_start:
{
lean_object* v_a_1105_; uint8_t v___x_1109_; 
v___x_1109_ = lean_usize_dec_lt(v_i_1100_, v_sz_1099_);
if (v___x_1109_ == 0)
{
lean_object* v___x_1110_; 
lean_dec(v_a_1097_);
lean_dec_ref(v_descr_1096_);
v___x_1110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1110_, 0, v_b_1101_);
return v___x_1110_;
}
else
{
lean_object* v_a_1111_; 
v_a_1111_ = lean_array_uget_borrowed(v_as_1098_, v_i_1100_);
if (lean_obj_tag(v_a_1111_) == 1)
{
lean_object* v_a_1112_; lean_object* v_a_1113_; lean_object* v_ofOLeanEntry_1114_; lean_object* v___x_1115_; 
v_a_1112_ = lean_ctor_get(v_a_1111_, 0);
v_a_1113_ = lean_ctor_get(v_a_1111_, 1);
v_ofOLeanEntry_1114_ = lean_ctor_get(v_descr_1096_, 2);
lean_inc_ref(v_ofOLeanEntry_1114_);
lean_inc_ref(v___y_1102_);
lean_inc(v_a_1113_);
lean_inc(v_a_1097_);
v___x_1115_ = lean_apply_4(v_ofOLeanEntry_1114_, v_a_1097_, v_a_1113_, v___y_1102_, lean_box(0));
if (lean_ptr_tag(v___x_1115_) == 0)
{
lean_object* v_a_1116_; lean_object* v___x_1117_; 
v_a_1116_ = lean_ctor_get(v___x_1115_, 0);
lean_inc(v_a_1116_);
lean_dec_ref_known(v___x_1115_, 1);
lean_inc(v_a_1112_);
v___x_1117_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_b_1101_, v_a_1112_, v_a_1116_);
v_a_1105_ = v___x_1117_;
goto v___jp_1104_;
}
else
{
lean_object* v_a_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1125_; 
lean_dec_ref(v_b_1101_);
lean_dec(v_a_1097_);
lean_dec_ref(v_descr_1096_);
v_a_1118_ = lean_ctor_get(v___x_1115_, 0);
v_isSharedCheck_1125_ = !lean_is_exclusive(v___x_1115_);
if (v_isSharedCheck_1125_ == 0)
{
v___x_1120_ = v___x_1115_;
v_isShared_1121_ = v_isSharedCheck_1125_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_a_1118_);
lean_dec(v___x_1115_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1125_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v___x_1123_; 
if (v_isShared_1121_ == 0)
{
v___x_1123_ = v___x_1120_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1124_; 
v_reuseFailAlloc_1124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1124_, 0, v_a_1118_);
v___x_1123_ = v_reuseFailAlloc_1124_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
return v___x_1123_;
}
}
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg___boxed(lean_object* v_descr_1126_, lean_object* v_a_1127_, lean_object* v_as_1128_, lean_object* v_sz_1129_, lean_object* v_i_1130_, lean_object* v_b_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_){
_start:
{
size_t v_sz_boxed_1134_; size_t v_i_boxed_1135_; lean_object* v_res_1136_; 
v_sz_boxed_1134_ = lean_unbox_usize(v_sz_1129_);
lean_dec(v_sz_1129_);
v_i_boxed_1135_ = lean_unbox_usize(v_i_1130_);
lean_dec(v_i_1130_);
v_res_1136_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(v_descr_1126_, v_a_1127_, v_as_1128_, v_sz_boxed_1134_, v_i_boxed_1135_, v_b_1131_, v___y_1132_);
lean_dec_ref(v___y_1132_);
lean_dec_ref(v_as_1128_);
return v_res_1136_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(lean_object* v_descr_1137_, lean_object* v_a_1138_, lean_object* v_as_1139_, size_t v_sz_1140_, size_t v_i_1141_, lean_object* v_b_1142_, lean_object* v___y_1143_){
_start:
{
uint8_t v___x_1145_; 
v___x_1145_ = lean_usize_dec_lt(v_i_1141_, v_sz_1140_);
if (v___x_1145_ == 0)
{
lean_object* v___x_1146_; 
lean_dec(v_a_1138_);
lean_dec_ref(v_descr_1137_);
v___x_1146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1146_, 0, v_b_1142_);
return v___x_1146_;
}
else
{
lean_object* v_a_1147_; size_t v_sz_1148_; size_t v___x_1149_; lean_object* v___x_1150_; 
v_a_1147_ = lean_array_uget_borrowed(v_as_1139_, v_i_1141_);
v_sz_1148_ = lean_array_size(v_a_1147_);
v___x_1149_ = ((size_t)0ULL);
lean_inc(v_a_1138_);
lean_inc_ref(v_descr_1137_);
v___x_1150_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(v_descr_1137_, v_a_1138_, v_a_1147_, v_sz_1148_, v___x_1149_, v_b_1142_, v___y_1143_);
if (lean_ptr_tag(v___x_1150_) == 0)
{
lean_object* v_a_1151_; size_t v___x_1152_; size_t v___x_1153_; 
v_a_1151_ = lean_ctor_get(v___x_1150_, 0);
lean_inc(v_a_1151_);
lean_dec_ref_known(v___x_1150_, 1);
v___x_1152_ = ((size_t)1ULL);
v___x_1153_ = lean_usize_add(v_i_1141_, v___x_1152_);
v_i_1141_ = v___x_1153_;
v_b_1142_ = v_a_1151_;
goto _start;
}
else
{
lean_dec(v_a_1138_);
lean_dec_ref(v_descr_1137_);
return v___x_1150_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg___boxed(lean_object* v_descr_1155_, lean_object* v_a_1156_, lean_object* v_as_1157_, lean_object* v_sz_1158_, lean_object* v_i_1159_, lean_object* v_b_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_){
_start:
{
size_t v_sz_boxed_1163_; size_t v_i_boxed_1164_; lean_object* v_res_1165_; 
v_sz_boxed_1163_ = lean_unbox_usize(v_sz_1158_);
lean_dec(v_sz_1158_);
v_i_boxed_1164_ = lean_unbox_usize(v_i_1159_);
lean_dec(v_i_1159_);
v_res_1165_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(v_descr_1155_, v_a_1156_, v_as_1157_, v_sz_boxed_1163_, v_i_boxed_1164_, v_b_1160_, v___y_1161_);
lean_dec_ref(v___y_1161_);
lean_dec_ref(v_as_1157_);
return v_res_1165_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___redArg(lean_object* v_descr_1166_, lean_object* v_as_1167_, lean_object* v_a_1168_){
_start:
{
lean_object* v_finalizeImport_1170_; lean_object* v_importGlobals_1171_; lean_object* v___x_1172_; 
v_finalizeImport_1170_ = lean_ctor_get(v_descr_1166_, 6);
lean_inc(v_finalizeImport_1170_);
v_importGlobals_1171_ = lean_ctor_get(v_descr_1166_, 9);
lean_inc_ref(v_importGlobals_1171_);
lean_inc_ref(v_a_1168_);
lean_inc_ref(v_as_1167_);
v___x_1172_ = lean_apply_3(v_importGlobals_1171_, v_as_1167_, v_a_1168_, lean_box(0));
if (lean_ptr_tag(v___x_1172_) == 0)
{
lean_object* v_a_1173_; uint8_t v___x_1174_; lean_object* v___x_1175_; size_t v_sz_1176_; size_t v___x_1177_; lean_object* v___x_1178_; 
v_a_1173_ = lean_ctor_get(v___x_1172_, 0);
lean_inc_n(v_a_1173_, 2);
lean_dec_ref_known(v___x_1172_, 1);
v___x_1174_ = 1;
v___x_1175_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4);
v_sz_1176_ = lean_array_size(v_as_1167_);
v___x_1177_ = ((size_t)0ULL);
v___x_1178_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(v_descr_1166_, v_a_1173_, v_as_1167_, v_sz_1176_, v___x_1177_, v___x_1175_, v_a_1168_);
lean_dec_ref(v_as_1167_);
if (lean_ptr_tag(v___x_1178_) == 0)
{
lean_object* v_a_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1195_; 
v_a_1179_ = lean_ctor_get(v___x_1178_, 0);
v_isSharedCheck_1195_ = !lean_is_exclusive(v___x_1178_);
if (v_isSharedCheck_1195_ == 0)
{
v___x_1181_ = v___x_1178_;
v_isShared_1182_ = v_isSharedCheck_1195_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_a_1179_);
lean_dec(v___x_1178_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1195_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; uint8_t v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1193_; 
v___x_1183_ = lean_apply_1(v_finalizeImport_1170_, v_a_1173_);
v___x_1184_ = lean_thunk_pure(v___x_1183_);
v___x_1185_ = l_Lean_NameSet_empty;
v___x_1186_ = 0;
v___x_1187_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_1188_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_1188_, 0, v___x_1184_);
lean_ctor_set(v___x_1188_, 1, v___x_1185_);
lean_ctor_set(v___x_1188_, 2, v___x_1187_);
lean_ctor_set_uint8(v___x_1188_, sizeof(void*)*3, v___x_1174_);
lean_ctor_set_uint8(v___x_1188_, sizeof(void*)*3 + 1, v___x_1186_);
v___x_1189_ = lean_box(0);
v___x_1190_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1190_, 0, v___x_1188_);
lean_ctor_set(v___x_1190_, 1, v___x_1189_);
v___x_1191_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1191_, 0, v___x_1190_);
lean_ctor_set(v___x_1191_, 1, v_a_1179_);
lean_ctor_set(v___x_1191_, 2, v___x_1189_);
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 0, v___x_1191_);
v___x_1193_ = v___x_1181_;
goto v_reusejp_1192_;
}
else
{
lean_object* v_reuseFailAlloc_1194_; 
v_reuseFailAlloc_1194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1194_, 0, v___x_1191_);
v___x_1193_ = v_reuseFailAlloc_1194_;
goto v_reusejp_1192_;
}
v_reusejp_1192_:
{
return v___x_1193_;
}
}
}
else
{
lean_object* v_a_1196_; lean_object* v___x_1198_; uint8_t v_isShared_1199_; uint8_t v_isSharedCheck_1203_; 
lean_dec(v_a_1173_);
lean_dec(v_finalizeImport_1170_);
v_a_1196_ = lean_ctor_get(v___x_1178_, 0);
v_isSharedCheck_1203_ = !lean_is_exclusive(v___x_1178_);
if (v_isSharedCheck_1203_ == 0)
{
v___x_1198_ = v___x_1178_;
v_isShared_1199_ = v_isSharedCheck_1203_;
goto v_resetjp_1197_;
}
else
{
lean_inc(v_a_1196_);
lean_dec(v___x_1178_);
v___x_1198_ = lean_box(0);
v_isShared_1199_ = v_isSharedCheck_1203_;
goto v_resetjp_1197_;
}
v_resetjp_1197_:
{
lean_object* v___x_1201_; 
if (v_isShared_1199_ == 0)
{
v___x_1201_ = v___x_1198_;
goto v_reusejp_1200_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v_a_1196_);
v___x_1201_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1200_;
}
v_reusejp_1200_:
{
return v___x_1201_;
}
}
}
}
else
{
lean_object* v_a_1204_; lean_object* v___x_1206_; uint8_t v_isShared_1207_; uint8_t v_isSharedCheck_1211_; 
lean_dec(v_finalizeImport_1170_);
lean_dec_ref(v_as_1167_);
lean_dec_ref(v_descr_1166_);
v_a_1204_ = lean_ctor_get(v___x_1172_, 0);
v_isSharedCheck_1211_ = !lean_is_exclusive(v___x_1172_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1206_ = v___x_1172_;
v_isShared_1207_ = v_isSharedCheck_1211_;
goto v_resetjp_1205_;
}
else
{
lean_inc(v_a_1204_);
lean_dec(v___x_1172_);
v___x_1206_ = lean_box(0);
v_isShared_1207_ = v_isSharedCheck_1211_;
goto v_resetjp_1205_;
}
v_resetjp_1205_:
{
lean_object* v___x_1209_; 
if (v_isShared_1207_ == 0)
{
v___x_1209_ = v___x_1206_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v_a_1204_);
v___x_1209_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
return v___x_1209_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___redArg___boxed(lean_object* v_descr_1212_, lean_object* v_as_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_){
_start:
{
lean_object* v_res_1216_; 
v_res_1216_ = l_Lean_ScopedEnvExtension_addImportedFn___redArg(v_descr_1212_, v_as_1213_, v_a_1214_);
lean_dec_ref(v_a_1214_);
return v_res_1216_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn(lean_object* v_00_u03b1_1217_, lean_object* v_00_u03b2_1218_, lean_object* v_00_u03c3_1219_, lean_object* v_descr_1220_, lean_object* v_as_1221_, lean_object* v_a_1222_){
_start:
{
lean_object* v___x_1224_; 
v___x_1224_ = l_Lean_ScopedEnvExtension_addImportedFn___redArg(v_descr_1220_, v_as_1221_, v_a_1222_);
return v___x_1224_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___boxed(lean_object* v_00_u03b1_1225_, lean_object* v_00_u03b2_1226_, lean_object* v_00_u03c3_1227_, lean_object* v_descr_1228_, lean_object* v_as_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_){
_start:
{
lean_object* v_res_1232_; 
v_res_1232_ = l_Lean_ScopedEnvExtension_addImportedFn(v_00_u03b1_1225_, v_00_u03b2_1226_, v_00_u03c3_1227_, v_descr_1228_, v_as_1229_, v_a_1230_);
lean_dec_ref(v_a_1230_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0(lean_object* v_00_u03b1_1233_, lean_object* v_00_u03b2_1234_, lean_object* v_00_u03c3_1235_, lean_object* v_descr_1236_, lean_object* v_a_1237_, lean_object* v_as_1238_, size_t v_sz_1239_, size_t v_i_1240_, lean_object* v_b_1241_, lean_object* v___y_1242_){
_start:
{
lean_object* v___x_1244_; 
v___x_1244_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(v_descr_1236_, v_a_1237_, v_as_1238_, v_sz_1239_, v_i_1240_, v_b_1241_, v___y_1242_);
return v___x_1244_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___boxed(lean_object* v_00_u03b1_1245_, lean_object* v_00_u03b2_1246_, lean_object* v_00_u03c3_1247_, lean_object* v_descr_1248_, lean_object* v_a_1249_, lean_object* v_as_1250_, lean_object* v_sz_1251_, lean_object* v_i_1252_, lean_object* v_b_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
size_t v_sz_boxed_1256_; size_t v_i_boxed_1257_; lean_object* v_res_1258_; 
v_sz_boxed_1256_ = lean_unbox_usize(v_sz_1251_);
lean_dec(v_sz_1251_);
v_i_boxed_1257_ = lean_unbox_usize(v_i_1252_);
lean_dec(v_i_1252_);
v_res_1258_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0(v_00_u03b1_1245_, v_00_u03b2_1246_, v_00_u03c3_1247_, v_descr_1248_, v_a_1249_, v_as_1250_, v_sz_boxed_1256_, v_i_boxed_1257_, v_b_1253_, v___y_1254_);
lean_dec_ref(v___y_1254_);
lean_dec_ref(v_as_1250_);
return v_res_1258_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1(lean_object* v_00_u03b1_1259_, lean_object* v_00_u03b2_1260_, lean_object* v_00_u03c3_1261_, lean_object* v_descr_1262_, lean_object* v_a_1263_, lean_object* v_as_1264_, size_t v_sz_1265_, size_t v_i_1266_, lean_object* v_b_1267_, lean_object* v___y_1268_){
_start:
{
lean_object* v___x_1270_; 
v___x_1270_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(v_descr_1262_, v_a_1263_, v_as_1264_, v_sz_1265_, v_i_1266_, v_b_1267_, v___y_1268_);
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___boxed(lean_object* v_00_u03b1_1271_, lean_object* v_00_u03b2_1272_, lean_object* v_00_u03c3_1273_, lean_object* v_descr_1274_, lean_object* v_a_1275_, lean_object* v_as_1276_, lean_object* v_sz_1277_, lean_object* v_i_1278_, lean_object* v_b_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_){
_start:
{
size_t v_sz_boxed_1282_; size_t v_i_boxed_1283_; lean_object* v_res_1284_; 
v_sz_boxed_1282_ = lean_unbox_usize(v_sz_1277_);
lean_dec(v_sz_1277_);
v_i_boxed_1283_ = lean_unbox_usize(v_i_1278_);
lean_dec(v_i_1278_);
v_res_1284_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1(v_00_u03b1_1271_, v_00_u03b2_1272_, v_00_u03c3_1273_, v_descr_1274_, v_a_1275_, v_as_1276_, v_sz_boxed_1282_, v_i_boxed_1283_, v_b_1279_, v___y_1280_);
lean_dec_ref(v___y_1280_);
lean_dec_ref(v_as_1276_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(lean_object* v_addImportedEntry_1285_, lean_object* v_as_1286_, size_t v_i_1287_, size_t v_stop_1288_, lean_object* v_b_1289_){
_start:
{
lean_object* v___y_1291_; uint8_t v___x_1295_; 
v___x_1295_ = lean_usize_dec_eq(v_i_1287_, v_stop_1288_);
if (v___x_1295_ == 0)
{
lean_object* v___x_1296_; 
v___x_1296_ = lean_array_uget_borrowed(v_as_1286_, v_i_1287_);
if (lean_obj_tag(v___x_1296_) == 0)
{
lean_object* v_a_1297_; lean_object* v___x_1298_; 
v_a_1297_ = lean_ctor_get(v___x_1296_, 0);
lean_inc(v_addImportedEntry_1285_);
lean_inc(v_a_1297_);
v___x_1298_ = lean_apply_2(v_addImportedEntry_1285_, v_b_1289_, v_a_1297_);
v___y_1291_ = v___x_1298_;
goto v___jp_1290_;
}
else
{
v___y_1291_ = v_b_1289_;
goto v___jp_1290_;
}
}
else
{
lean_dec(v_addImportedEntry_1285_);
return v_b_1289_;
}
v___jp_1290_:
{
size_t v___x_1292_; size_t v___x_1293_; 
v___x_1292_ = ((size_t)1ULL);
v___x_1293_ = lean_usize_add(v_i_1287_, v___x_1292_);
v_i_1287_ = v___x_1293_;
v_b_1289_ = v___y_1291_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg___boxed(lean_object* v_addImportedEntry_1299_, lean_object* v_as_1300_, lean_object* v_i_1301_, lean_object* v_stop_1302_, lean_object* v_b_1303_){
_start:
{
size_t v_i_boxed_1304_; size_t v_stop_boxed_1305_; lean_object* v_res_1306_; 
v_i_boxed_1304_ = lean_unbox_usize(v_i_1301_);
lean_dec(v_i_1301_);
v_stop_boxed_1305_ = lean_unbox_usize(v_stop_1302_);
lean_dec(v_stop_1302_);
v_res_1306_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(v_addImportedEntry_1299_, v_as_1300_, v_i_boxed_1304_, v_stop_boxed_1305_, v_b_1303_);
lean_dec_ref(v_as_1300_);
return v_res_1306_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(lean_object* v_addImportedEntry_1307_, lean_object* v_as_1308_, size_t v_i_1309_, size_t v_stop_1310_, lean_object* v_b_1311_){
_start:
{
lean_object* v___y_1313_; uint8_t v___x_1317_; 
v___x_1317_ = lean_usize_dec_eq(v_i_1309_, v_stop_1310_);
if (v___x_1317_ == 0)
{
lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; uint8_t v___x_1321_; 
v___x_1318_ = lean_array_uget_borrowed(v_as_1308_, v_i_1309_);
v___x_1319_ = lean_unsigned_to_nat(0u);
v___x_1320_ = lean_array_get_size(v___x_1318_);
v___x_1321_ = lean_nat_dec_lt(v___x_1319_, v___x_1320_);
if (v___x_1321_ == 0)
{
v___y_1313_ = v_b_1311_;
goto v___jp_1312_;
}
else
{
size_t v___x_1322_; size_t v___x_1323_; lean_object* v___x_1324_; 
v___x_1322_ = ((size_t)0ULL);
v___x_1323_ = lean_usize_of_nat(v___x_1320_);
lean_inc(v_addImportedEntry_1307_);
v___x_1324_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(v_addImportedEntry_1307_, v___x_1318_, v___x_1322_, v___x_1323_, v_b_1311_);
v___y_1313_ = v___x_1324_;
goto v___jp_1312_;
}
}
else
{
lean_dec(v_addImportedEntry_1307_);
return v_b_1311_;
}
v___jp_1312_:
{
size_t v___x_1314_; size_t v___x_1315_; 
v___x_1314_ = ((size_t)1ULL);
v___x_1315_ = lean_usize_add(v_i_1309_, v___x_1314_);
v_i_1309_ = v___x_1315_;
v_b_1311_ = v___y_1313_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg___boxed(lean_object* v_addImportedEntry_1325_, lean_object* v_as_1326_, lean_object* v_i_1327_, lean_object* v_stop_1328_, lean_object* v_b_1329_){
_start:
{
size_t v_i_boxed_1330_; size_t v_stop_boxed_1331_; lean_object* v_res_1332_; 
v_i_boxed_1330_ = lean_unbox_usize(v_i_1327_);
lean_dec(v_i_1327_);
v_stop_boxed_1331_ = lean_unbox_usize(v_stop_1328_);
lean_dec(v_stop_1328_);
v_res_1332_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(v_addImportedEntry_1325_, v_as_1326_, v_i_boxed_1330_, v_stop_boxed_1331_, v_b_1329_);
lean_dec_ref(v_as_1326_);
return v_res_1332_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0(lean_object* v_as_1333_, lean_object* v_finalizeImport_1334_, lean_object* v_initial_1335_, lean_object* v_addImportedEntry_1336_, lean_object* v_x_1337_){
_start:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; uint8_t v___x_1340_; 
v___x_1338_ = lean_unsigned_to_nat(0u);
v___x_1339_ = lean_array_get_size(v_as_1333_);
v___x_1340_ = lean_nat_dec_lt(v___x_1338_, v___x_1339_);
if (v___x_1340_ == 0)
{
lean_object* v___x_1341_; 
lean_dec(v_addImportedEntry_1336_);
v___x_1341_ = lean_apply_1(v_finalizeImport_1334_, v_initial_1335_);
return v___x_1341_;
}
else
{
size_t v___x_1342_; size_t v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
v___x_1342_ = ((size_t)0ULL);
v___x_1343_ = lean_usize_of_nat(v___x_1339_);
v___x_1344_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(v_addImportedEntry_1336_, v_as_1333_, v___x_1342_, v___x_1343_, v_initial_1335_);
v___x_1345_ = lean_apply_1(v_finalizeImport_1334_, v___x_1344_);
return v___x_1345_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0___boxed(lean_object* v_as_1346_, lean_object* v_finalizeImport_1347_, lean_object* v_initial_1348_, lean_object* v_addImportedEntry_1349_, lean_object* v_x_1350_){
_start:
{
lean_object* v_res_1351_; 
v_res_1351_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0(v_as_1346_, v_finalizeImport_1347_, v_initial_1348_, v_addImportedEntry_1349_, v_x_1350_);
lean_dec_ref(v_as_1346_);
return v_res_1351_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(lean_object* v_as_1352_, size_t v_sz_1353_, size_t v_i_1354_, lean_object* v_b_1355_){
_start:
{
lean_object* v_a_1358_; uint8_t v___x_1362_; 
v___x_1362_ = lean_usize_dec_lt(v_i_1354_, v_sz_1353_);
if (v___x_1362_ == 0)
{
lean_object* v___x_1363_; 
v___x_1363_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1363_, 0, v_b_1355_);
return v___x_1363_;
}
else
{
lean_object* v_a_1364_; 
v_a_1364_ = lean_array_uget_borrowed(v_as_1352_, v_i_1354_);
if (lean_obj_tag(v_a_1364_) == 1)
{
lean_object* v_a_1365_; lean_object* v_a_1366_; lean_object* v___x_1367_; 
v_a_1365_ = lean_ctor_get(v_a_1364_, 0);
v_a_1366_ = lean_ctor_get(v_a_1364_, 1);
lean_inc(v_a_1366_);
lean_inc(v_a_1365_);
v___x_1367_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_b_1355_, v_a_1365_, v_a_1366_);
v_a_1358_ = v___x_1367_;
goto v___jp_1357_;
}
else
{
v_a_1358_ = v_b_1355_;
goto v___jp_1357_;
}
}
v___jp_1357_:
{
size_t v___x_1359_; size_t v___x_1360_; 
v___x_1359_ = ((size_t)1ULL);
v___x_1360_ = lean_usize_add(v_i_1354_, v___x_1359_);
v_i_1354_ = v___x_1360_;
v_b_1355_ = v_a_1358_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg___boxed(lean_object* v_as_1368_, lean_object* v_sz_1369_, lean_object* v_i_1370_, lean_object* v_b_1371_, lean_object* v___y_1372_){
_start:
{
size_t v_sz_boxed_1373_; size_t v_i_boxed_1374_; lean_object* v_res_1375_; 
v_sz_boxed_1373_ = lean_unbox_usize(v_sz_1369_);
lean_dec(v_sz_1369_);
v_i_boxed_1374_ = lean_unbox_usize(v_i_1370_);
lean_dec(v_i_1370_);
v_res_1375_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(v_as_1368_, v_sz_boxed_1373_, v_i_boxed_1374_, v_b_1371_);
lean_dec_ref(v_as_1368_);
return v_res_1375_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(lean_object* v_as_1376_, size_t v_sz_1377_, size_t v_i_1378_, lean_object* v_b_1379_, lean_object* v___y_1380_){
_start:
{
uint8_t v___x_1382_; 
v___x_1382_ = lean_usize_dec_lt(v_i_1378_, v_sz_1377_);
if (v___x_1382_ == 0)
{
lean_object* v___x_1383_; 
v___x_1383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1383_, 0, v_b_1379_);
return v___x_1383_;
}
else
{
lean_object* v_a_1384_; size_t v_sz_1385_; size_t v___x_1386_; lean_object* v___x_1387_; 
v_a_1384_ = lean_array_uget_borrowed(v_as_1376_, v_i_1378_);
v_sz_1385_ = lean_array_size(v_a_1384_);
v___x_1386_ = ((size_t)0ULL);
v___x_1387_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(v_a_1384_, v_sz_1385_, v___x_1386_, v_b_1379_);
if (lean_ptr_tag(v___x_1387_) == 0)
{
lean_object* v_a_1388_; size_t v___x_1389_; size_t v___x_1390_; 
v_a_1388_ = lean_ctor_get(v___x_1387_, 0);
lean_inc(v_a_1388_);
lean_dec_ref_known(v___x_1387_, 1);
v___x_1389_ = ((size_t)1ULL);
v___x_1390_ = lean_usize_add(v_i_1378_, v___x_1389_);
v_i_1378_ = v___x_1390_;
v_b_1379_ = v_a_1388_;
goto _start;
}
else
{
return v___x_1387_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg___boxed(lean_object* v_as_1392_, lean_object* v_sz_1393_, lean_object* v_i_1394_, lean_object* v_b_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_){
_start:
{
size_t v_sz_boxed_1398_; size_t v_i_boxed_1399_; lean_object* v_res_1400_; 
v_sz_boxed_1398_ = lean_unbox_usize(v_sz_1393_);
lean_dec(v_sz_1393_);
v_i_boxed_1399_ = lean_unbox_usize(v_i_1394_);
lean_dec(v_i_1394_);
v_res_1400_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(v_as_1392_, v_sz_boxed_1398_, v_i_boxed_1399_, v_b_1395_, v___y_1396_);
lean_dec_ref(v___y_1396_);
lean_dec_ref(v_as_1392_);
return v_res_1400_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(lean_object* v_initial_1401_, lean_object* v_addImportedEntry_1402_, lean_object* v_finalizeImport_1403_, lean_object* v_as_1404_, lean_object* v_a_1405_){
_start:
{
lean_object* v___f_1407_; lean_object* v_state_1408_; uint8_t v___x_1409_; lean_object* v_scopedEntries_1410_; size_t v_sz_1411_; size_t v___x_1412_; lean_object* v___x_1413_; 
lean_inc_ref(v_as_1404_);
v___f_1407_ = lean_alloc_closure((void*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1407_, 0, v_as_1404_);
lean_closure_set(v___f_1407_, 1, v_finalizeImport_1403_);
lean_closure_set(v___f_1407_, 2, v_initial_1401_);
lean_closure_set(v___f_1407_, 3, v_addImportedEntry_1402_);
v_state_1408_ = lean_mk_thunk(v___f_1407_);
v___x_1409_ = 1;
v_scopedEntries_1410_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4);
v_sz_1411_ = lean_array_size(v_as_1404_);
v___x_1412_ = ((size_t)0ULL);
v___x_1413_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(v_as_1404_, v_sz_1411_, v___x_1412_, v_scopedEntries_1410_, v_a_1405_);
lean_dec_ref(v_as_1404_);
if (lean_ptr_tag(v___x_1413_) == 0)
{
lean_object* v_a_1414_; lean_object* v___x_1416_; uint8_t v_isShared_1417_; uint8_t v_isSharedCheck_1428_; 
v_a_1414_ = lean_ctor_get(v___x_1413_, 0);
v_isSharedCheck_1428_ = !lean_is_exclusive(v___x_1413_);
if (v_isSharedCheck_1428_ == 0)
{
v___x_1416_ = v___x_1413_;
v_isShared_1417_ = v_isSharedCheck_1428_;
goto v_resetjp_1415_;
}
else
{
lean_inc(v_a_1414_);
lean_dec(v___x_1413_);
v___x_1416_ = lean_box(0);
v_isShared_1417_ = v_isSharedCheck_1428_;
goto v_resetjp_1415_;
}
v_resetjp_1415_:
{
lean_object* v___x_1418_; uint8_t v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1426_; 
v___x_1418_ = l_Lean_NameSet_empty;
v___x_1419_ = 0;
v___x_1420_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_1421_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_1421_, 0, v_state_1408_);
lean_ctor_set(v___x_1421_, 1, v___x_1418_);
lean_ctor_set(v___x_1421_, 2, v___x_1420_);
lean_ctor_set_uint8(v___x_1421_, sizeof(void*)*3, v___x_1409_);
lean_ctor_set_uint8(v___x_1421_, sizeof(void*)*3 + 1, v___x_1419_);
v___x_1422_ = lean_box(0);
v___x_1423_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1423_, 0, v___x_1421_);
lean_ctor_set(v___x_1423_, 1, v___x_1422_);
v___x_1424_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1423_);
lean_ctor_set(v___x_1424_, 1, v_a_1414_);
lean_ctor_set(v___x_1424_, 2, v___x_1422_);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 0, v___x_1424_);
v___x_1426_ = v___x_1416_;
goto v_reusejp_1425_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v___x_1424_);
v___x_1426_ = v_reuseFailAlloc_1427_;
goto v_reusejp_1425_;
}
v_reusejp_1425_:
{
return v___x_1426_;
}
}
}
else
{
lean_object* v_a_1429_; lean_object* v___x_1431_; uint8_t v_isShared_1432_; uint8_t v_isSharedCheck_1436_; 
lean_dec_ref(v_state_1408_);
v_a_1429_ = lean_ctor_get(v___x_1413_, 0);
v_isSharedCheck_1436_ = !lean_is_exclusive(v___x_1413_);
if (v_isSharedCheck_1436_ == 0)
{
v___x_1431_ = v___x_1413_;
v_isShared_1432_ = v_isSharedCheck_1436_;
goto v_resetjp_1430_;
}
else
{
lean_inc(v_a_1429_);
lean_dec(v___x_1413_);
v___x_1431_ = lean_box(0);
v_isShared_1432_ = v_isSharedCheck_1436_;
goto v_resetjp_1430_;
}
v_resetjp_1430_:
{
lean_object* v___x_1434_; 
if (v_isShared_1432_ == 0)
{
v___x_1434_ = v___x_1431_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1435_; 
v_reuseFailAlloc_1435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1435_, 0, v_a_1429_);
v___x_1434_ = v_reuseFailAlloc_1435_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
return v___x_1434_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___boxed(lean_object* v_initial_1437_, lean_object* v_addImportedEntry_1438_, lean_object* v_finalizeImport_1439_, lean_object* v_as_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_){
_start:
{
lean_object* v_res_1443_; 
v_res_1443_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(v_initial_1437_, v_addImportedEntry_1438_, v_finalizeImport_1439_, v_as_1440_, v_a_1441_);
lean_dec_ref(v_a_1441_);
return v_res_1443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy(lean_object* v_00_u03c3_1444_, lean_object* v_00_u03b1_1445_, lean_object* v_initial_1446_, lean_object* v_addImportedEntry_1447_, lean_object* v_finalizeImport_1448_, lean_object* v_as_1449_, lean_object* v_a_1450_){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(v_initial_1446_, v_addImportedEntry_1447_, v_finalizeImport_1448_, v_as_1449_, v_a_1450_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___boxed(lean_object* v_00_u03c3_1453_, lean_object* v_00_u03b1_1454_, lean_object* v_initial_1455_, lean_object* v_addImportedEntry_1456_, lean_object* v_finalizeImport_1457_, lean_object* v_as_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_){
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy(v_00_u03c3_1453_, v_00_u03b1_1454_, v_initial_1455_, v_addImportedEntry_1456_, v_finalizeImport_1457_, v_as_1458_, v_a_1459_);
lean_dec_ref(v_a_1459_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0(lean_object* v_00_u03b1_1462_, lean_object* v_00_u03c3_1463_, lean_object* v_addImportedEntry_1464_, lean_object* v_as_1465_, size_t v_i_1466_, size_t v_stop_1467_, lean_object* v_b_1468_){
_start:
{
lean_object* v___x_1469_; 
v___x_1469_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(v_addImportedEntry_1464_, v_as_1465_, v_i_1466_, v_stop_1467_, v_b_1468_);
return v___x_1469_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___boxed(lean_object* v_00_u03b1_1470_, lean_object* v_00_u03c3_1471_, lean_object* v_addImportedEntry_1472_, lean_object* v_as_1473_, lean_object* v_i_1474_, lean_object* v_stop_1475_, lean_object* v_b_1476_){
_start:
{
size_t v_i_boxed_1477_; size_t v_stop_boxed_1478_; lean_object* v_res_1479_; 
v_i_boxed_1477_ = lean_unbox_usize(v_i_1474_);
lean_dec(v_i_1474_);
v_stop_boxed_1478_ = lean_unbox_usize(v_stop_1475_);
lean_dec(v_stop_1475_);
v_res_1479_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0(v_00_u03b1_1470_, v_00_u03c3_1471_, v_addImportedEntry_1472_, v_as_1473_, v_i_boxed_1477_, v_stop_boxed_1478_, v_b_1476_);
lean_dec_ref(v_as_1473_);
return v_res_1479_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1(lean_object* v_00_u03b1_1480_, lean_object* v_00_u03c3_1481_, lean_object* v_addImportedEntry_1482_, lean_object* v_as_1483_, size_t v_i_1484_, size_t v_stop_1485_, lean_object* v_b_1486_){
_start:
{
lean_object* v___x_1487_; 
v___x_1487_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(v_addImportedEntry_1482_, v_as_1483_, v_i_1484_, v_stop_1485_, v_b_1486_);
return v___x_1487_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___boxed(lean_object* v_00_u03b1_1488_, lean_object* v_00_u03c3_1489_, lean_object* v_addImportedEntry_1490_, lean_object* v_as_1491_, lean_object* v_i_1492_, lean_object* v_stop_1493_, lean_object* v_b_1494_){
_start:
{
size_t v_i_boxed_1495_; size_t v_stop_boxed_1496_; lean_object* v_res_1497_; 
v_i_boxed_1495_ = lean_unbox_usize(v_i_1492_);
lean_dec(v_i_1492_);
v_stop_boxed_1496_ = lean_unbox_usize(v_stop_1493_);
lean_dec(v_stop_1493_);
v_res_1497_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1(v_00_u03b1_1488_, v_00_u03c3_1489_, v_addImportedEntry_1490_, v_as_1491_, v_i_boxed_1495_, v_stop_boxed_1496_, v_b_1494_);
lean_dec_ref(v_as_1491_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2(lean_object* v_00_u03b1_1498_, lean_object* v_as_1499_, size_t v_sz_1500_, size_t v_i_1501_, lean_object* v_b_1502_, lean_object* v___y_1503_){
_start:
{
lean_object* v___x_1505_; 
v___x_1505_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(v_as_1499_, v_sz_1500_, v_i_1501_, v_b_1502_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___boxed(lean_object* v_00_u03b1_1506_, lean_object* v_as_1507_, lean_object* v_sz_1508_, lean_object* v_i_1509_, lean_object* v_b_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_){
_start:
{
size_t v_sz_boxed_1513_; size_t v_i_boxed_1514_; lean_object* v_res_1515_; 
v_sz_boxed_1513_ = lean_unbox_usize(v_sz_1508_);
lean_dec(v_sz_1508_);
v_i_boxed_1514_ = lean_unbox_usize(v_i_1509_);
lean_dec(v_i_1509_);
v_res_1515_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2(v_00_u03b1_1506_, v_as_1507_, v_sz_boxed_1513_, v_i_boxed_1514_, v_b_1510_, v___y_1511_);
lean_dec_ref(v___y_1511_);
lean_dec_ref(v_as_1507_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3(lean_object* v_00_u03b1_1516_, lean_object* v_as_1517_, size_t v_sz_1518_, size_t v_i_1519_, lean_object* v_b_1520_, lean_object* v___y_1521_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(v_as_1517_, v_sz_1518_, v_i_1519_, v_b_1520_, v___y_1521_);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___boxed(lean_object* v_00_u03b1_1524_, lean_object* v_as_1525_, lean_object* v_sz_1526_, lean_object* v_i_1527_, lean_object* v_b_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_){
_start:
{
size_t v_sz_boxed_1531_; size_t v_i_boxed_1532_; lean_object* v_res_1533_; 
v_sz_boxed_1531_ = lean_unbox_usize(v_sz_1526_);
lean_dec(v_sz_1526_);
v_i_boxed_1532_ = lean_unbox_usize(v_i_1527_);
lean_dec(v_i_1527_);
v_res_1533_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3(v_00_u03b1_1524_, v_as_1525_, v_sz_boxed_1531_, v_i_boxed_1532_, v_b_1528_, v___y_1529_);
lean_dec_ref(v___y_1529_);
lean_dec_ref(v_as_1525_);
return v_res_1533_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg___lam__0(lean_object* v_descr_1534_, lean_object* v_a_1535_, lean_object* v_x_1536_){
_start:
{
lean_object* v_addEntry_1537_; lean_object* v___x_1538_; 
v_addEntry_1537_ = lean_ctor_get(v_descr_1534_, 4);
lean_inc(v_addEntry_1537_);
lean_dec_ref(v_descr_1534_);
v___x_1538_ = lean_apply_2(v_addEntry_1537_, v_x_1536_, v_a_1535_);
return v___x_1538_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(lean_object* v_a_1539_, lean_object* v_descr_1540_, lean_object* v_a_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_){
_start:
{
if (!lean_is_scalar(v_a_1542_))
{
lean_object* v_head_1545_; lean_object* v_tail_1546_; lean_object* v___x_1548_; uint8_t v_isShared_1549_; uint8_t v_isSharedCheck_1561_; 
v_head_1545_ = lean_ctor_get(v_a_1542_, 0);
v_tail_1546_ = lean_ctor_get(v_a_1542_, 1);
v_isSharedCheck_1561_ = !lean_is_exclusive(v_a_1542_);
if (v_isSharedCheck_1561_ == 0)
{
v___x_1548_ = v_a_1542_;
v_isShared_1549_ = v_isSharedCheck_1561_;
goto v_resetjp_1547_;
}
else
{
lean_inc(v_tail_1546_);
lean_inc(v_head_1545_);
lean_dec(v_a_1542_);
v___x_1548_ = lean_box(0);
v_isShared_1549_ = v_isSharedCheck_1561_;
goto v_resetjp_1547_;
}
v_resetjp_1547_:
{
lean_object* v___y_1551_; lean_object* v_activeScopes_1556_; uint8_t v___x_1557_; 
v_activeScopes_1556_ = lean_ctor_get(v_head_1545_, 1);
v___x_1557_ = l_Lean_NameSet_contains(v_activeScopes_1556_, v_a_1539_);
if (v___x_1557_ == 0)
{
v___y_1551_ = v_head_1545_;
goto v___jp_1550_;
}
else
{
lean_object* v___f_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; 
lean_inc_n(v_a_1541_, 2);
lean_inc_ref_n(v_descr_1540_, 2);
v___f_1558_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1558_, 0, v_descr_1540_);
lean_closure_set(v___f_1558_, 1, v_a_1541_);
v___x_1559_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_1545_, v___f_1558_);
v___x_1560_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_1540_, v___x_1559_, v_a_1541_);
v___y_1551_ = v___x_1560_;
goto v___jp_1550_;
}
v___jp_1550_:
{
lean_object* v___x_1553_; 
if (v_isShared_1549_ == 0)
{
lean_ctor_set(v___x_1548_, 1, v_a_1543_);
lean_ctor_set(v___x_1548_, 0, v___y_1551_);
v___x_1553_ = v___x_1548_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v___y_1551_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v_a_1543_);
v___x_1553_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
v_a_1542_ = v_tail_1546_;
v_a_1543_ = v___x_1553_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1544_; 
lean_dec(v_a_1541_);
lean_dec_ref(v_descr_1540_);
v___x_1544_ = l_List_reverse___redArg(v_a_1543_);
return v___x_1544_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg___boxed(lean_object* v_a_1562_, lean_object* v_descr_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_){
_start:
{
lean_object* v_res_1567_; 
v_res_1567_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(v_a_1562_, v_descr_1563_, v_a_1564_, v_a_1565_, v_a_1566_);
lean_dec(v_a_1562_);
return v_res_1567_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg(lean_object* v_descr_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_, lean_object* v_a_1571_){
_start:
{
if (!lean_is_scalar(v_a_1570_))
{
lean_object* v_head_1573_; lean_object* v_tail_1574_; lean_object* v___x_1576_; uint8_t v_isShared_1577_; uint8_t v_isSharedCheck_1584_; 
v_head_1573_ = lean_ctor_get(v_a_1570_, 0);
v_tail_1574_ = lean_ctor_get(v_a_1570_, 1);
v_isSharedCheck_1584_ = !lean_is_exclusive(v_a_1570_);
if (v_isSharedCheck_1584_ == 0)
{
v___x_1576_ = v_a_1570_;
v_isShared_1577_ = v_isSharedCheck_1584_;
goto v_resetjp_1575_;
}
else
{
lean_inc(v_tail_1574_);
lean_inc(v_head_1573_);
lean_dec(v_a_1570_);
v___x_1576_ = lean_box(0);
v_isShared_1577_ = v_isSharedCheck_1584_;
goto v_resetjp_1575_;
}
v_resetjp_1575_:
{
lean_object* v___f_1578_; lean_object* v___x_1579_; lean_object* v___x_1581_; 
lean_inc(v_a_1569_);
lean_inc_ref(v_descr_1568_);
v___f_1578_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1578_, 0, v_descr_1568_);
lean_closure_set(v___f_1578_, 1, v_a_1569_);
v___x_1579_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_1573_, v___f_1578_);
if (v_isShared_1577_ == 0)
{
lean_ctor_set(v___x_1576_, 1, v_a_1571_);
lean_ctor_set(v___x_1576_, 0, v___x_1579_);
v___x_1581_ = v___x_1576_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v___x_1579_);
lean_ctor_set(v_reuseFailAlloc_1583_, 1, v_a_1571_);
v___x_1581_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
v_a_1570_ = v_tail_1574_;
v_a_1571_ = v___x_1581_;
goto _start;
}
}
}
else
{
lean_object* v___x_1572_; 
lean_dec(v_a_1569_);
lean_dec_ref(v_descr_1568_);
v___x_1572_ = l_List_reverse___redArg(v_a_1571_);
return v___x_1572_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntryFn___redArg(lean_object* v_descr_1585_, lean_object* v_s_1586_, lean_object* v_e_1587_){
_start:
{
if (lean_ptr_tag(v_e_1587_) == 0)
{
lean_object* v_stateStack_1588_; lean_object* v_scopedEntries_1589_; lean_object* v_newEntries_1590_; lean_object* v___x_1592_; uint8_t v_isShared_1593_; uint8_t v_isSharedCheck_1610_; 
v_stateStack_1588_ = lean_ctor_get(v_s_1586_, 0);
v_scopedEntries_1589_ = lean_ctor_get(v_s_1586_, 1);
v_newEntries_1590_ = lean_ctor_get(v_s_1586_, 2);
v_isSharedCheck_1610_ = !lean_is_exclusive(v_s_1586_);
if (v_isSharedCheck_1610_ == 0)
{
v___x_1592_ = v_s_1586_;
v_isShared_1593_ = v_isSharedCheck_1610_;
goto v_resetjp_1591_;
}
else
{
lean_inc(v_newEntries_1590_);
lean_inc(v_scopedEntries_1589_);
lean_inc(v_stateStack_1588_);
lean_dec(v_s_1586_);
v___x_1592_ = lean_box(0);
v_isShared_1593_ = v_isSharedCheck_1610_;
goto v_resetjp_1591_;
}
v_resetjp_1591_:
{
lean_object* v_a_1594_; lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1609_; 
v_a_1594_ = lean_ctor_get(v_e_1587_, 0);
v_isSharedCheck_1609_ = !lean_is_exclusive(v_e_1587_);
if (v_isSharedCheck_1609_ == 0)
{
v___x_1596_ = v_e_1587_;
v_isShared_1597_ = v_isSharedCheck_1609_;
goto v_resetjp_1595_;
}
else
{
lean_inc(v_a_1594_);
lean_dec(v_e_1587_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1609_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
lean_object* v_toOLeanEntry_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1603_; 
v_toOLeanEntry_1598_ = lean_ctor_get(v_descr_1585_, 3);
lean_inc(v_toOLeanEntry_1598_);
v___x_1599_ = lean_box(0);
lean_inc(v_a_1594_);
v___x_1600_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg(v_descr_1585_, v_a_1594_, v_stateStack_1588_, v___x_1599_);
v___x_1601_ = lean_apply_1(v_toOLeanEntry_1598_, v_a_1594_);
if (v_isShared_1597_ == 0)
{
lean_ctor_set(v___x_1596_, 0, v___x_1601_);
v___x_1603_ = v___x_1596_;
goto v_reusejp_1602_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v___x_1601_);
v___x_1603_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1602_;
}
v_reusejp_1602_:
{
lean_object* v___x_1604_; lean_object* v___x_1606_; 
v___x_1604_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1604_, 0, v___x_1603_);
lean_ctor_set(v___x_1604_, 1, v_newEntries_1590_);
if (v_isShared_1593_ == 0)
{
lean_ctor_set(v___x_1592_, 2, v___x_1604_);
lean_ctor_set(v___x_1592_, 0, v___x_1600_);
v___x_1606_ = v___x_1592_;
goto v_reusejp_1605_;
}
else
{
lean_object* v_reuseFailAlloc_1607_; 
v_reuseFailAlloc_1607_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1607_, 0, v___x_1600_);
lean_ctor_set(v_reuseFailAlloc_1607_, 1, v_scopedEntries_1589_);
lean_ctor_set(v_reuseFailAlloc_1607_, 2, v___x_1604_);
v___x_1606_ = v_reuseFailAlloc_1607_;
goto v_reusejp_1605_;
}
v_reusejp_1605_:
{
return v___x_1606_;
}
}
}
}
}
else
{
lean_object* v_stateStack_1611_; lean_object* v_scopedEntries_1612_; lean_object* v_newEntries_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1635_; 
v_stateStack_1611_ = lean_ctor_get(v_s_1586_, 0);
v_scopedEntries_1612_ = lean_ctor_get(v_s_1586_, 1);
v_newEntries_1613_ = lean_ctor_get(v_s_1586_, 2);
v_isSharedCheck_1635_ = !lean_is_exclusive(v_s_1586_);
if (v_isSharedCheck_1635_ == 0)
{
v___x_1615_ = v_s_1586_;
v_isShared_1616_ = v_isSharedCheck_1635_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_newEntries_1613_);
lean_inc(v_scopedEntries_1612_);
lean_inc(v_stateStack_1611_);
lean_dec(v_s_1586_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1635_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
lean_object* v_a_1617_; lean_object* v_a_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1634_; 
v_a_1617_ = lean_ctor_get(v_e_1587_, 0);
v_a_1618_ = lean_ctor_get(v_e_1587_, 1);
v_isSharedCheck_1634_ = !lean_is_exclusive(v_e_1587_);
if (v_isSharedCheck_1634_ == 0)
{
v___x_1620_ = v_e_1587_;
v_isShared_1621_ = v_isSharedCheck_1634_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_a_1618_);
lean_inc(v_a_1617_);
lean_dec(v_e_1587_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1634_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v_toOLeanEntry_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1628_; 
v_toOLeanEntry_1622_ = lean_ctor_get(v_descr_1585_, 3);
lean_inc(v_toOLeanEntry_1622_);
v___x_1623_ = lean_box(0);
lean_inc_n(v_a_1618_, 2);
v___x_1624_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(v_a_1617_, v_descr_1585_, v_a_1618_, v_stateStack_1611_, v___x_1623_);
lean_inc(v_a_1617_);
v___x_1625_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_scopedEntries_1612_, v_a_1617_, v_a_1618_);
v___x_1626_ = lean_apply_1(v_toOLeanEntry_1622_, v_a_1618_);
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 1, v___x_1626_);
v___x_1628_ = v___x_1620_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v_a_1617_);
lean_ctor_set(v_reuseFailAlloc_1633_, 1, v___x_1626_);
v___x_1628_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
lean_object* v___x_1629_; lean_object* v___x_1631_; 
v___x_1629_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1629_, 0, v___x_1628_);
lean_ctor_set(v___x_1629_, 1, v_newEntries_1613_);
if (v_isShared_1616_ == 0)
{
lean_ctor_set(v___x_1615_, 2, v___x_1629_);
lean_ctor_set(v___x_1615_, 1, v___x_1625_);
lean_ctor_set(v___x_1615_, 0, v___x_1624_);
v___x_1631_ = v___x_1615_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v___x_1624_);
lean_ctor_set(v_reuseFailAlloc_1632_, 1, v___x_1625_);
lean_ctor_set(v_reuseFailAlloc_1632_, 2, v___x_1629_);
v___x_1631_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
return v___x_1631_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntryFn(lean_object* v_00_u03b1_1636_, lean_object* v_00_u03b2_1637_, lean_object* v_00_u03c3_1638_, lean_object* v_descr_1639_, lean_object* v_s_1640_, lean_object* v_e_1641_){
_start:
{
lean_object* v___x_1642_; 
v___x_1642_ = l_Lean_ScopedEnvExtension_addEntryFn___redArg(v_descr_1639_, v_s_1640_, v_e_1641_);
return v___x_1642_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0(lean_object* v_00_u03c3_1643_, lean_object* v_00_u03b2_1644_, lean_object* v_00_u03b1_1645_, lean_object* v_descr_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_){
_start:
{
lean_object* v___x_1650_; 
v___x_1650_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg(v_descr_1646_, v_a_1647_, v_a_1648_, v_a_1649_);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1(lean_object* v_00_u03c3_1651_, lean_object* v_a_1652_, lean_object* v_00_u03b2_1653_, lean_object* v_00_u03b1_1654_, lean_object* v_descr_1655_, lean_object* v_a_1656_, lean_object* v_a_1657_, lean_object* v_a_1658_){
_start:
{
lean_object* v___x_1659_; 
v___x_1659_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(v_a_1652_, v_descr_1655_, v_a_1656_, v_a_1657_, v_a_1658_);
return v___x_1659_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___boxed(lean_object* v_00_u03c3_1660_, lean_object* v_a_1661_, lean_object* v_00_u03b2_1662_, lean_object* v_00_u03b1_1663_, lean_object* v_descr_1664_, lean_object* v_a_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_){
_start:
{
lean_object* v_res_1668_; 
v_res_1668_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1(v_00_u03c3_1660_, v_a_1661_, v_00_u03b2_1662_, v_00_u03b1_1663_, v_descr_1664_, v_a_1665_, v_a_1666_, v_a_1667_);
lean_dec(v_a_1661_);
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(lean_object* v_descr_1669_, lean_object* v_env_1670_, lean_object* v_as_1671_, size_t v_sz_1672_, size_t v_i_1673_, lean_object* v_b_1674_){
_start:
{
lean_object* v_a_1676_; uint8_t v___x_1680_; 
v___x_1680_ = lean_usize_dec_lt(v_i_1673_, v_sz_1672_);
if (v___x_1680_ == 0)
{
lean_dec_ref(v_env_1670_);
lean_dec_ref(v_descr_1669_);
return v_b_1674_;
}
else
{
lean_object* v_snd_1681_; lean_object* v_fst_1682_; lean_object* v___x_1684_; uint8_t v_isShared_1685_; uint8_t v_isSharedCheck_1782_; 
v_snd_1681_ = lean_ctor_get(v_b_1674_, 1);
v_fst_1682_ = lean_ctor_get(v_b_1674_, 0);
v_isSharedCheck_1782_ = !lean_is_exclusive(v_b_1674_);
if (v_isSharedCheck_1782_ == 0)
{
v___x_1684_ = v_b_1674_;
v_isShared_1685_ = v_isSharedCheck_1782_;
goto v_resetjp_1683_;
}
else
{
lean_inc(v_snd_1681_);
lean_inc(v_fst_1682_);
lean_dec(v_b_1674_);
v___x_1684_ = lean_box(0);
v_isShared_1685_ = v_isSharedCheck_1782_;
goto v_resetjp_1683_;
}
v_resetjp_1683_:
{
lean_object* v_fst_1686_; lean_object* v_snd_1687_; lean_object* v___x_1689_; uint8_t v_isShared_1690_; uint8_t v_isSharedCheck_1781_; 
v_fst_1686_ = lean_ctor_get(v_snd_1681_, 0);
v_snd_1687_ = lean_ctor_get(v_snd_1681_, 1);
v_isSharedCheck_1781_ = !lean_is_exclusive(v_snd_1681_);
if (v_isSharedCheck_1781_ == 0)
{
v___x_1689_ = v_snd_1681_;
v_isShared_1690_ = v_isSharedCheck_1781_;
goto v_resetjp_1688_;
}
else
{
lean_inc(v_snd_1687_);
lean_inc(v_fst_1686_);
lean_dec(v_snd_1681_);
v___x_1689_ = lean_box(0);
v_isShared_1690_ = v_isSharedCheck_1781_;
goto v_resetjp_1688_;
}
v_resetjp_1688_:
{
lean_object* v_a_1691_; 
v_a_1691_ = lean_array_uget(v_as_1671_, v_i_1673_);
if (lean_obj_tag(v_a_1691_) == 0)
{
lean_object* v_a_1692_; lean_object* v___x_1694_; uint8_t v_isShared_1695_; uint8_t v_isSharedCheck_1741_; 
v_a_1692_ = lean_ctor_get(v_a_1691_, 0);
v_isSharedCheck_1741_ = !lean_is_exclusive(v_a_1691_);
if (v_isSharedCheck_1741_ == 0)
{
v___x_1694_ = v_a_1691_;
v_isShared_1695_ = v_isSharedCheck_1741_;
goto v_resetjp_1693_;
}
else
{
lean_inc(v_a_1692_);
lean_dec(v_a_1691_);
v___x_1694_ = lean_box(0);
v_isShared_1695_ = v_isSharedCheck_1741_;
goto v_resetjp_1693_;
}
v_resetjp_1693_:
{
lean_object* v_exportEntry_x3f_1696_; lean_object* v___x_1697_; lean_object* v_exported_1698_; lean_object* v_server_1699_; lean_object* v_private_1700_; lean_object* v___y_1702_; lean_object* v_server_1703_; lean_object* v_exported_1722_; 
v_exportEntry_x3f_1696_ = lean_ctor_get(v_descr_1669_, 7);
lean_inc_ref(v_exportEntry_x3f_1696_);
lean_inc_ref(v_env_1670_);
v___x_1697_ = lean_apply_2(v_exportEntry_x3f_1696_, v_env_1670_, v_a_1692_);
v_exported_1698_ = lean_ctor_get(v___x_1697_, 0);
lean_inc(v_exported_1698_);
v_server_1699_ = lean_ctor_get(v___x_1697_, 1);
lean_inc(v_server_1699_);
v_private_1700_ = lean_ctor_get(v___x_1697_, 2);
lean_inc(v_private_1700_);
lean_dec_ref(v___x_1697_);
if (lean_obj_tag(v_exported_1698_) == 1)
{
lean_object* v_val_1732_; lean_object* v___x_1734_; uint8_t v_isShared_1735_; uint8_t v_isSharedCheck_1740_; 
v_val_1732_ = lean_ctor_get(v_exported_1698_, 0);
v_isSharedCheck_1740_ = !lean_is_exclusive(v_exported_1698_);
if (v_isSharedCheck_1740_ == 0)
{
v___x_1734_ = v_exported_1698_;
v_isShared_1735_ = v_isSharedCheck_1740_;
goto v_resetjp_1733_;
}
else
{
lean_inc(v_val_1732_);
lean_dec(v_exported_1698_);
v___x_1734_ = lean_box(0);
v_isShared_1735_ = v_isSharedCheck_1740_;
goto v_resetjp_1733_;
}
v_resetjp_1733_:
{
lean_object* v___x_1737_; 
if (v_isShared_1735_ == 0)
{
lean_ctor_set_tag(v___x_1734_, 0);
v___x_1737_ = v___x_1734_;
goto v_reusejp_1736_;
}
else
{
lean_object* v_reuseFailAlloc_1739_; 
v_reuseFailAlloc_1739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1739_, 0, v_val_1732_);
v___x_1737_ = v_reuseFailAlloc_1739_;
goto v_reusejp_1736_;
}
v_reusejp_1736_:
{
lean_object* v___x_1738_; 
v___x_1738_ = lean_array_push(v_fst_1682_, v___x_1737_);
v_exported_1722_ = v___x_1738_;
goto v___jp_1721_;
}
}
}
else
{
lean_dec(v_exported_1698_);
v_exported_1722_ = v_fst_1682_;
goto v___jp_1721_;
}
v___jp_1701_:
{
if (lean_obj_tag(v_private_1700_) == 1)
{
lean_object* v_val_1704_; lean_object* v___x_1706_; 
v_val_1704_ = lean_ctor_get(v_private_1700_, 0);
lean_inc(v_val_1704_);
lean_dec_ref_known(v_private_1700_, 1);
if (v_isShared_1695_ == 0)
{
lean_ctor_set(v___x_1694_, 0, v_val_1704_);
v___x_1706_ = v___x_1694_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v_val_1704_);
v___x_1706_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
lean_object* v___x_1707_; lean_object* v___x_1709_; 
v___x_1707_ = lean_array_push(v_snd_1687_, v___x_1706_);
if (v_isShared_1690_ == 0)
{
lean_ctor_set(v___x_1689_, 1, v___x_1707_);
lean_ctor_set(v___x_1689_, 0, v_server_1703_);
v___x_1709_ = v___x_1689_;
goto v_reusejp_1708_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v_server_1703_);
lean_ctor_set(v_reuseFailAlloc_1713_, 1, v___x_1707_);
v___x_1709_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1708_;
}
v_reusejp_1708_:
{
lean_object* v___x_1711_; 
if (v_isShared_1685_ == 0)
{
lean_ctor_set(v___x_1684_, 1, v___x_1709_);
lean_ctor_set(v___x_1684_, 0, v___y_1702_);
v___x_1711_ = v___x_1684_;
goto v_reusejp_1710_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v___y_1702_);
lean_ctor_set(v_reuseFailAlloc_1712_, 1, v___x_1709_);
v___x_1711_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1710_;
}
v_reusejp_1710_:
{
v_a_1676_ = v___x_1711_;
goto v___jp_1675_;
}
}
}
}
else
{
lean_object* v___x_1716_; 
lean_dec(v_private_1700_);
lean_del_object(v___x_1694_);
if (v_isShared_1690_ == 0)
{
lean_ctor_set(v___x_1689_, 0, v_server_1703_);
v___x_1716_ = v___x_1689_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v_server_1703_);
lean_ctor_set(v_reuseFailAlloc_1720_, 1, v_snd_1687_);
v___x_1716_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
lean_object* v___x_1718_; 
if (v_isShared_1685_ == 0)
{
lean_ctor_set(v___x_1684_, 1, v___x_1716_);
lean_ctor_set(v___x_1684_, 0, v___y_1702_);
v___x_1718_ = v___x_1684_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1719_; 
v_reuseFailAlloc_1719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1719_, 0, v___y_1702_);
lean_ctor_set(v_reuseFailAlloc_1719_, 1, v___x_1716_);
v___x_1718_ = v_reuseFailAlloc_1719_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
v_a_1676_ = v___x_1718_;
goto v___jp_1675_;
}
}
}
}
v___jp_1721_:
{
if (lean_obj_tag(v_server_1699_) == 1)
{
lean_object* v_val_1723_; lean_object* v___x_1725_; uint8_t v_isShared_1726_; uint8_t v_isSharedCheck_1731_; 
v_val_1723_ = lean_ctor_get(v_server_1699_, 0);
v_isSharedCheck_1731_ = !lean_is_exclusive(v_server_1699_);
if (v_isSharedCheck_1731_ == 0)
{
v___x_1725_ = v_server_1699_;
v_isShared_1726_ = v_isSharedCheck_1731_;
goto v_resetjp_1724_;
}
else
{
lean_inc(v_val_1723_);
lean_dec(v_server_1699_);
v___x_1725_ = lean_box(0);
v_isShared_1726_ = v_isSharedCheck_1731_;
goto v_resetjp_1724_;
}
v_resetjp_1724_:
{
lean_object* v___x_1728_; 
if (v_isShared_1726_ == 0)
{
lean_ctor_set_tag(v___x_1725_, 0);
v___x_1728_ = v___x_1725_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v_val_1723_);
v___x_1728_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
lean_object* v___x_1729_; 
v___x_1729_ = lean_array_push(v_fst_1686_, v___x_1728_);
v___y_1702_ = v_exported_1722_;
v_server_1703_ = v___x_1729_;
goto v___jp_1701_;
}
}
}
else
{
lean_dec(v_server_1699_);
v___y_1702_ = v_exported_1722_;
v_server_1703_ = v_fst_1686_;
goto v___jp_1701_;
}
}
}
}
else
{
lean_object* v_a_1742_; lean_object* v_a_1743_; lean_object* v___x_1745_; uint8_t v_isShared_1746_; uint8_t v_isSharedCheck_1780_; 
v_a_1742_ = lean_ctor_get(v_a_1691_, 0);
v_a_1743_ = lean_ctor_get(v_a_1691_, 1);
v_isSharedCheck_1780_ = !lean_is_exclusive(v_a_1691_);
if (v_isSharedCheck_1780_ == 0)
{
v___x_1745_ = v_a_1691_;
v_isShared_1746_ = v_isSharedCheck_1780_;
goto v_resetjp_1744_;
}
else
{
lean_inc(v_a_1743_);
lean_inc(v_a_1742_);
lean_dec(v_a_1691_);
v___x_1745_ = lean_box(0);
v_isShared_1746_ = v_isSharedCheck_1780_;
goto v_resetjp_1744_;
}
v_resetjp_1744_:
{
lean_object* v_exportEntry_x3f_1747_; lean_object* v___x_1748_; lean_object* v_exported_1749_; lean_object* v_server_1750_; lean_object* v_private_1751_; lean_object* v___y_1753_; lean_object* v_server_1754_; lean_object* v_exported_1773_; 
v_exportEntry_x3f_1747_ = lean_ctor_get(v_descr_1669_, 7);
lean_inc_ref(v_exportEntry_x3f_1747_);
lean_inc_ref(v_env_1670_);
v___x_1748_ = lean_apply_2(v_exportEntry_x3f_1747_, v_env_1670_, v_a_1743_);
v_exported_1749_ = lean_ctor_get(v___x_1748_, 0);
lean_inc(v_exported_1749_);
v_server_1750_ = lean_ctor_get(v___x_1748_, 1);
lean_inc(v_server_1750_);
v_private_1751_ = lean_ctor_get(v___x_1748_, 2);
lean_inc(v_private_1751_);
lean_dec_ref(v___x_1748_);
if (lean_obj_tag(v_exported_1749_) == 1)
{
lean_object* v_val_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; 
v_val_1777_ = lean_ctor_get(v_exported_1749_, 0);
lean_inc(v_val_1777_);
lean_dec_ref_known(v_exported_1749_, 1);
lean_inc(v_a_1742_);
v___x_1778_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1778_, 0, v_a_1742_);
lean_ctor_set(v___x_1778_, 1, v_val_1777_);
v___x_1779_ = lean_array_push(v_fst_1682_, v___x_1778_);
v_exported_1773_ = v___x_1779_;
goto v___jp_1772_;
}
else
{
lean_dec(v_exported_1749_);
v_exported_1773_ = v_fst_1682_;
goto v___jp_1772_;
}
v___jp_1752_:
{
if (lean_obj_tag(v_private_1751_) == 1)
{
lean_object* v_val_1755_; lean_object* v___x_1757_; 
v_val_1755_ = lean_ctor_get(v_private_1751_, 0);
lean_inc(v_val_1755_);
lean_dec_ref_known(v_private_1751_, 1);
if (v_isShared_1746_ == 0)
{
lean_ctor_set(v___x_1745_, 1, v_val_1755_);
v___x_1757_ = v___x_1745_;
goto v_reusejp_1756_;
}
else
{
lean_object* v_reuseFailAlloc_1765_; 
v_reuseFailAlloc_1765_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1765_, 0, v_a_1742_);
lean_ctor_set(v_reuseFailAlloc_1765_, 1, v_val_1755_);
v___x_1757_ = v_reuseFailAlloc_1765_;
goto v_reusejp_1756_;
}
v_reusejp_1756_:
{
lean_object* v___x_1758_; lean_object* v___x_1760_; 
v___x_1758_ = lean_array_push(v_snd_1687_, v___x_1757_);
if (v_isShared_1690_ == 0)
{
lean_ctor_set(v___x_1689_, 1, v___x_1758_);
lean_ctor_set(v___x_1689_, 0, v_server_1754_);
v___x_1760_ = v___x_1689_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1764_; 
v_reuseFailAlloc_1764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1764_, 0, v_server_1754_);
lean_ctor_set(v_reuseFailAlloc_1764_, 1, v___x_1758_);
v___x_1760_ = v_reuseFailAlloc_1764_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
lean_object* v___x_1762_; 
if (v_isShared_1685_ == 0)
{
lean_ctor_set(v___x_1684_, 1, v___x_1760_);
lean_ctor_set(v___x_1684_, 0, v___y_1753_);
v___x_1762_ = v___x_1684_;
goto v_reusejp_1761_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v___y_1753_);
lean_ctor_set(v_reuseFailAlloc_1763_, 1, v___x_1760_);
v___x_1762_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1761_;
}
v_reusejp_1761_:
{
v_a_1676_ = v___x_1762_;
goto v___jp_1675_;
}
}
}
}
else
{
lean_object* v___x_1767_; 
lean_dec(v_private_1751_);
lean_del_object(v___x_1745_);
lean_dec(v_a_1742_);
if (v_isShared_1690_ == 0)
{
lean_ctor_set(v___x_1689_, 0, v_server_1754_);
v___x_1767_ = v___x_1689_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v_server_1754_);
lean_ctor_set(v_reuseFailAlloc_1771_, 1, v_snd_1687_);
v___x_1767_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
lean_object* v___x_1769_; 
if (v_isShared_1685_ == 0)
{
lean_ctor_set(v___x_1684_, 1, v___x_1767_);
lean_ctor_set(v___x_1684_, 0, v___y_1753_);
v___x_1769_ = v___x_1684_;
goto v_reusejp_1768_;
}
else
{
lean_object* v_reuseFailAlloc_1770_; 
v_reuseFailAlloc_1770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1770_, 0, v___y_1753_);
lean_ctor_set(v_reuseFailAlloc_1770_, 1, v___x_1767_);
v___x_1769_ = v_reuseFailAlloc_1770_;
goto v_reusejp_1768_;
}
v_reusejp_1768_:
{
v_a_1676_ = v___x_1769_;
goto v___jp_1675_;
}
}
}
}
v___jp_1772_:
{
if (lean_obj_tag(v_server_1750_) == 1)
{
lean_object* v_val_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; 
v_val_1774_ = lean_ctor_get(v_server_1750_, 0);
lean_inc(v_val_1774_);
lean_dec_ref_known(v_server_1750_, 1);
lean_inc(v_a_1742_);
v___x_1775_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1775_, 0, v_a_1742_);
lean_ctor_set(v___x_1775_, 1, v_val_1774_);
v___x_1776_ = lean_array_push(v_fst_1686_, v___x_1775_);
v___y_1753_ = v_exported_1773_;
v_server_1754_ = v___x_1776_;
goto v___jp_1752_;
}
else
{
lean_dec(v_server_1750_);
v___y_1753_ = v_exported_1773_;
v_server_1754_ = v_fst_1686_;
goto v___jp_1752_;
}
}
}
}
}
}
}
v___jp_1675_:
{
size_t v___x_1677_; size_t v___x_1678_; 
v___x_1677_ = ((size_t)1ULL);
v___x_1678_ = lean_usize_add(v_i_1673_, v___x_1677_);
v_i_1673_ = v___x_1678_;
v_b_1674_ = v_a_1676_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg___boxed(lean_object* v_descr_1783_, lean_object* v_env_1784_, lean_object* v_as_1785_, lean_object* v_sz_1786_, lean_object* v_i_1787_, lean_object* v_b_1788_){
_start:
{
size_t v_sz_boxed_1789_; size_t v_i_boxed_1790_; lean_object* v_res_1791_; 
v_sz_boxed_1789_ = lean_unbox_usize(v_sz_1786_);
lean_dec(v_sz_1786_);
v_i_boxed_1790_ = lean_unbox_usize(v_i_1787_);
lean_dec(v_i_1787_);
v_res_1791_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(v_descr_1783_, v_env_1784_, v_as_1785_, v_sz_boxed_1789_, v_i_boxed_1790_, v_b_1788_);
lean_dec_ref(v_as_1785_);
return v_res_1791_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(lean_object* v_descr_1799_, lean_object* v_env_1800_, lean_object* v_s_1801_){
_start:
{
lean_object* v_newEntries_1802_; lean_object* v___x_1804_; uint8_t v_isShared_1805_; uint8_t v_isSharedCheck_1819_; 
v_newEntries_1802_ = lean_ctor_get(v_s_1801_, 2);
v_isSharedCheck_1819_ = !lean_is_exclusive(v_s_1801_);
if (v_isSharedCheck_1819_ == 0)
{
lean_object* v_unused_1820_; lean_object* v_unused_1821_; 
v_unused_1820_ = lean_ctor_get(v_s_1801_, 1);
lean_dec(v_unused_1820_);
v_unused_1821_ = lean_ctor_get(v_s_1801_, 0);
lean_dec(v_unused_1821_);
v___x_1804_ = v_s_1801_;
v_isShared_1805_ = v_isSharedCheck_1819_;
goto v_resetjp_1803_;
}
else
{
lean_inc(v_newEntries_1802_);
lean_dec(v_s_1801_);
v___x_1804_ = lean_box(0);
v_isShared_1805_ = v_isSharedCheck_1819_;
goto v_resetjp_1803_;
}
v_resetjp_1803_:
{
lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; size_t v_sz_1809_; size_t v___x_1810_; lean_object* v___x_1811_; lean_object* v_snd_1812_; lean_object* v_fst_1813_; lean_object* v_fst_1814_; lean_object* v_snd_1815_; lean_object* v___x_1817_; 
v___x_1806_ = lean_array_mk(v_newEntries_1802_);
v___x_1807_ = l_Array_reverse___redArg(v___x_1806_);
v___x_1808_ = ((lean_object*)(l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__2));
v_sz_1809_ = lean_array_size(v___x_1807_);
v___x_1810_ = ((size_t)0ULL);
v___x_1811_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(v_descr_1799_, v_env_1800_, v___x_1807_, v_sz_1809_, v___x_1810_, v___x_1808_);
lean_dec_ref(v___x_1807_);
v_snd_1812_ = lean_ctor_get(v___x_1811_, 1);
lean_inc(v_snd_1812_);
v_fst_1813_ = lean_ctor_get(v___x_1811_, 0);
lean_inc(v_fst_1813_);
lean_dec_ref(v___x_1811_);
v_fst_1814_ = lean_ctor_get(v_snd_1812_, 0);
lean_inc(v_fst_1814_);
v_snd_1815_ = lean_ctor_get(v_snd_1812_, 1);
lean_inc(v_snd_1815_);
lean_dec(v_snd_1812_);
if (v_isShared_1805_ == 0)
{
lean_ctor_set(v___x_1804_, 2, v_snd_1815_);
lean_ctor_set(v___x_1804_, 1, v_fst_1814_);
lean_ctor_set(v___x_1804_, 0, v_fst_1813_);
v___x_1817_ = v___x_1804_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v_fst_1813_);
lean_ctor_set(v_reuseFailAlloc_1818_, 1, v_fst_1814_);
lean_ctor_set(v_reuseFailAlloc_1818_, 2, v_snd_1815_);
v___x_1817_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
return v___x_1817_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_exportEntriesFn(lean_object* v_00_u03b1_1822_, lean_object* v_00_u03b2_1823_, lean_object* v_00_u03c3_1824_, lean_object* v_descr_1825_, lean_object* v_env_1826_, lean_object* v_s_1827_){
_start:
{
lean_object* v___x_1828_; 
v___x_1828_ = l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(v_descr_1825_, v_env_1826_, v_s_1827_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0(lean_object* v_00_u03b1_1829_, lean_object* v_00_u03b2_1830_, lean_object* v_00_u03c3_1831_, lean_object* v_descr_1832_, lean_object* v_env_1833_, lean_object* v_as_1834_, size_t v_sz_1835_, size_t v_i_1836_, lean_object* v_b_1837_){
_start:
{
lean_object* v___x_1838_; 
v___x_1838_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(v_descr_1832_, v_env_1833_, v_as_1834_, v_sz_1835_, v_i_1836_, v_b_1837_);
return v___x_1838_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___boxed(lean_object* v_00_u03b1_1839_, lean_object* v_00_u03b2_1840_, lean_object* v_00_u03c3_1841_, lean_object* v_descr_1842_, lean_object* v_env_1843_, lean_object* v_as_1844_, lean_object* v_sz_1845_, lean_object* v_i_1846_, lean_object* v_b_1847_){
_start:
{
size_t v_sz_boxed_1848_; size_t v_i_boxed_1849_; lean_object* v_res_1850_; 
v_sz_boxed_1848_ = lean_unbox_usize(v_sz_1845_);
lean_dec(v_sz_1845_);
v_i_boxed_1849_ = lean_unbox_usize(v_i_1846_);
lean_dec(v_i_1846_);
v_res_1850_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0(v_00_u03b1_1839_, v_00_u03b2_1840_, v_00_u03c3_1841_, v_descr_1842_, v_env_1843_, v_as_1844_, v_sz_boxed_1848_, v_i_boxed_1849_, v_b_1847_);
lean_dec_ref(v_as_1844_);
return v_res_1850_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4(lean_object* v_x_1851_, lean_object* v___y_1852_){
_start:
{
lean_object* v___x_1854_; lean_object* v___x_1855_; 
v___x_1854_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__1));
v___x_1855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1855_, 0, v___x_1854_);
return v___x_1855_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4___boxed(lean_object* v_x_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_){
_start:
{
lean_object* v_res_1859_; 
v_res_1859_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4(v_x_1856_, v___y_1857_);
lean_dec_ref(v___y_1857_);
lean_dec_ref(v_x_1856_);
return v_res_1859_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0(lean_object* v_s_1860_, lean_object* v_x_1861_){
_start:
{
lean_inc_ref(v_s_1860_);
return v_s_1860_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0___boxed(lean_object* v_s_1862_, lean_object* v_x_1863_){
_start:
{
lean_object* v_res_1864_; 
v_res_1864_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0(v_s_1862_, v_x_1863_);
lean_dec_ref(v_x_1863_);
lean_dec_ref(v_s_1862_);
return v_res_1864_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1(lean_object* v_x_1867_, lean_object* v_x_1868_){
_start:
{
lean_object* v___x_1869_; 
v___x_1869_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___closed__0));
return v___x_1869_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___boxed(lean_object* v_x_1870_, lean_object* v_x_1871_){
_start:
{
lean_object* v_res_1872_; 
v_res_1872_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1(v_x_1870_, v_x_1871_);
lean_dec_ref(v_x_1871_);
lean_dec_ref(v_x_1870_);
return v_res_1872_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2(lean_object* v_x_1873_){
_start:
{
lean_object* v___x_1874_; 
v___x_1874_ = lean_box(0);
return v___x_1874_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2___boxed(lean_object* v_x_1875_){
_start:
{
lean_object* v_res_1876_; 
v_res_1876_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2(v_x_1875_);
lean_dec_ref(v_x_1875_);
return v_res_1876_;
}
}
static lean_object* _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_1881_; 
v___x_1881_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_1881_;
}
}
static lean_object* _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5(void){
_start:
{
lean_object* v___f_1882_; lean_object* v___f_1883_; lean_object* v___f_1884_; lean_object* v___f_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___f_1882_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__3));
v___f_1883_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__2));
v___f_1884_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__1));
v___f_1885_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__0));
v___x_1886_ = lean_box(0);
v___x_1887_ = lean_obj_once(&l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4, &l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4_once, _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4);
v___x_1888_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1888_, 0, v___x_1887_);
lean_ctor_set(v___x_1888_, 1, v___x_1886_);
lean_ctor_set(v___x_1888_, 2, v___f_1885_);
lean_ctor_set(v___x_1888_, 3, v___f_1884_);
lean_ctor_set(v___x_1888_, 4, v___f_1883_);
lean_ctor_set(v___x_1888_, 5, v___f_1882_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg(lean_object* v_inst_1889_){
_start:
{
lean_object* v___f_1890_; lean_object* v___f_1891_; lean_object* v___f_1892_; lean_object* v___f_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; uint8_t v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; 
v___f_1890_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__0));
v___f_1891_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1891_, 0, v_inst_1889_);
v___f_1892_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__1));
v___f_1893_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__2));
v___x_1894_ = lean_box(0);
v___x_1895_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3);
v___x_1896_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__4));
v___x_1897_ = 0;
v___x_1898_ = lean_box(0);
v___x_1899_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5);
v___x_1900_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1900_, 0, v___x_1894_);
lean_ctor_set(v___x_1900_, 1, v___x_1895_);
lean_ctor_set(v___x_1900_, 2, v___f_1890_);
lean_ctor_set(v___x_1900_, 3, v___f_1891_);
lean_ctor_set(v___x_1900_, 4, v___f_1892_);
lean_ctor_set(v___x_1900_, 5, v___f_1892_);
lean_ctor_set(v___x_1900_, 6, v___x_1896_);
lean_ctor_set(v___x_1900_, 7, v___f_1893_);
lean_ctor_set(v___x_1900_, 8, v___x_1898_);
lean_ctor_set(v___x_1900_, 9, v___x_1899_);
lean_ctor_set_uint8(v___x_1900_, sizeof(void*)*10, v___x_1897_);
lean_ctor_set_uint8(v___x_1900_, sizeof(void*)*10 + 1, v___x_1897_);
v___x_1901_ = lean_obj_once(&l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5, &l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5_once, _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5);
v___x_1902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1902_, 0, v___x_1900_);
lean_ctor_set(v___x_1902_, 1, v___x_1901_);
return v___x_1902_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default(lean_object* v_00_u03b1_1903_, lean_object* v_00_u03b2_1904_, lean_object* v_00_u03c3_1905_, lean_object* v_inst_1906_){
_start:
{
lean_object* v___x_1907_; 
v___x_1907_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg(v_inst_1906_);
return v___x_1907_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension___redArg(lean_object* v_inst_1908_){
_start:
{
lean_object* v___x_1909_; 
v___x_1909_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg(v_inst_1908_);
return v___x_1909_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension(lean_object* v_a_1910_, lean_object* v_inst_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_){
_start:
{
lean_object* v___x_1914_; 
v___x_1914_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg(v_inst_1911_);
return v___x_1914_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; 
v___x_1918_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_initFn___closed__0_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_));
v___x_1919_ = lean_st_mk_ref(v___x_1918_);
v___x_1920_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1919_);
return v___x_1920_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2____boxed(lean_object* v_a_1921_){
_start:
{
lean_object* v_res_1922_; 
v_res_1922_ = l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_();
return v_res_1922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0(lean_object* v_x_1923_){
_start:
{
lean_object* v___x_1924_; 
v___x_1924_ = ((lean_object*)(l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0));
return v___x_1924_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0___boxed(lean_object* v_x_1925_){
_start:
{
lean_object* v_res_1926_; 
v_res_1926_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0(v_x_1925_);
lean_dec_ref(v_x_1925_);
return v_res_1926_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1(lean_object* v_s_1930_){
_start:
{
lean_object* v_newEntries_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; 
v_newEntries_1931_ = lean_ctor_get(v_s_1930_, 2);
v___x_1932_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___closed__1));
v___x_1933_ = l_List_lengthTR___redArg(v_newEntries_1931_);
v___x_1934_ = l_Nat_reprFast(v___x_1933_);
lean_dec(v___x_1933_);
v___x_1935_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1935_, 0, v___x_1934_);
v___x_1936_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1936_, 0, v___x_1932_);
lean_ctor_set(v___x_1936_, 1, v___x_1935_);
return v___x_1936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___boxed(lean_object* v_s_1937_){
_start:
{
lean_object* v_res_1938_; 
v_res_1938_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1(v_s_1937_);
lean_dec_ref(v_s_1937_);
return v_res_1938_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(lean_object* v_descr_1943_, lean_object* v_addImported_1944_){
_start:
{
lean_object* v_name_1946_; uint8_t v_trackGen_1947_; uint8_t v_logWrites_1948_; lean_object* v_entryDecl_x3f_1949_; lean_object* v___f_1950_; lean_object* v___f_1951_; 
v_name_1946_ = lean_ctor_get(v_descr_1943_, 0);
v_trackGen_1947_ = lean_ctor_get_uint8(v_descr_1943_, sizeof(void*)*10);
v_logWrites_1948_ = lean_ctor_get_uint8(v_descr_1943_, sizeof(void*)*10 + 1);
v_entryDecl_x3f_1949_ = lean_ctor_get(v_descr_1943_, 8);
v___f_1950_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__0));
v___f_1951_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__1));
if (v_logWrites_1948_ == 0)
{
goto v___jp_1952_;
}
else
{
if (!lean_is_scalar(v_entryDecl_x3f_1949_))
{
goto v___jp_1952_;
}
else
{
lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; 
lean_inc(v_name_1946_);
lean_dec_ref(v_addImported_1944_);
lean_dec_ref(v_descr_1943_);
v___x_1982_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__2));
v___x_1983_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1946_, v_logWrites_1948_);
v___x_1984_ = lean_string_append(v___x_1982_, v___x_1983_);
lean_dec_ref(v___x_1983_);
v___x_1985_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__3));
v___x_1986_ = lean_string_append(v___x_1984_, v___x_1985_);
v___x_1987_ = lean_mk_io_user_error(v___x_1986_);
v___x_1988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1988_, 0, v___x_1987_);
return v___x_1988_;
}
}
v___jp_1952_:
{
lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; 
lean_inc_ref_n(v_descr_1943_, 3);
v___x_1953_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_mkInitial___boxed), 5, 4);
lean_closure_set(v___x_1953_, 0, lean_box(0));
lean_closure_set(v___x_1953_, 1, lean_box(0));
lean_closure_set(v___x_1953_, 2, lean_box(0));
lean_closure_set(v___x_1953_, 3, v_descr_1943_);
v___x_1954_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addEntryFn), 6, 4);
lean_closure_set(v___x_1954_, 0, lean_box(0));
lean_closure_set(v___x_1954_, 1, lean_box(0));
lean_closure_set(v___x_1954_, 2, lean_box(0));
lean_closure_set(v___x_1954_, 3, v_descr_1943_);
v___x_1955_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_exportEntriesFn), 6, 4);
lean_closure_set(v___x_1955_, 0, lean_box(0));
lean_closure_set(v___x_1955_, 1, lean_box(0));
lean_closure_set(v___x_1955_, 2, lean_box(0));
lean_closure_set(v___x_1955_, 3, v_descr_1943_);
v___x_1956_ = lean_box(2);
v___x_1957_ = lean_box(0);
lean_inc(v_name_1946_);
v___x_1958_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_1958_, 0, v_name_1946_);
lean_ctor_set(v___x_1958_, 1, v___x_1953_);
lean_ctor_set(v___x_1958_, 2, v_addImported_1944_);
lean_ctor_set(v___x_1958_, 3, v___x_1954_);
lean_ctor_set(v___x_1958_, 4, v___x_1955_);
lean_ctor_set(v___x_1958_, 5, v___f_1951_);
lean_ctor_set(v___x_1958_, 6, v___x_1956_);
lean_ctor_set(v___x_1958_, 7, v___x_1957_);
lean_ctor_set_uint8(v___x_1958_, sizeof(void*)*8, v_trackGen_1947_);
lean_ctor_set_uint8(v___x_1958_, sizeof(void*)*8 + 1, v_logWrites_1948_);
v___x_1959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1959_, 0, v___x_1958_);
lean_ctor_set(v___x_1959_, 1, v___f_1950_);
v___x_1960_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_1959_);
if (lean_ptr_tag(v___x_1960_) == 0)
{
lean_object* v_a_1961_; lean_object* v___x_1963_; uint8_t v_isShared_1964_; uint8_t v_isSharedCheck_1973_; 
v_a_1961_ = lean_ctor_get(v___x_1960_, 0);
v_isSharedCheck_1973_ = !lean_is_exclusive(v___x_1960_);
if (v_isSharedCheck_1973_ == 0)
{
v___x_1963_ = v___x_1960_;
v_isShared_1964_ = v_isSharedCheck_1973_;
goto v_resetjp_1962_;
}
else
{
lean_inc(v_a_1961_);
lean_dec(v___x_1960_);
v___x_1963_ = lean_box(0);
v_isShared_1964_ = v_isSharedCheck_1973_;
goto v_resetjp_1962_;
}
v_resetjp_1962_:
{
lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1971_; 
v___x_1965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1965_, 0, v_descr_1943_);
lean_ctor_set(v___x_1965_, 1, v_a_1961_);
v___x_1966_ = l_Lean_scopedEnvExtensionsRef;
v___x_1967_ = lean_st_ref_take(v___x_1966_);
lean_inc_ref(v___x_1965_);
v___x_1968_ = lean_array_push(v___x_1967_, v___x_1965_);
v___x_1969_ = lean_st_ref_put(v___x_1966_, v___x_1968_);
if (v_isShared_1964_ == 0)
{
lean_ctor_set(v___x_1963_, 0, v___x_1965_);
v___x_1971_ = v___x_1963_;
goto v_reusejp_1970_;
}
else
{
lean_object* v_reuseFailAlloc_1972_; 
v_reuseFailAlloc_1972_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1972_, 0, v___x_1965_);
v___x_1971_ = v_reuseFailAlloc_1972_;
goto v_reusejp_1970_;
}
v_reusejp_1970_:
{
return v___x_1971_;
}
}
}
else
{
lean_object* v_a_1974_; lean_object* v___x_1976_; uint8_t v_isShared_1977_; uint8_t v_isSharedCheck_1981_; 
lean_dec_ref(v_descr_1943_);
v_a_1974_ = lean_ctor_get(v___x_1960_, 0);
v_isSharedCheck_1981_ = !lean_is_exclusive(v___x_1960_);
if (v_isSharedCheck_1981_ == 0)
{
v___x_1976_ = v___x_1960_;
v_isShared_1977_ = v_isSharedCheck_1981_;
goto v_resetjp_1975_;
}
else
{
lean_inc(v_a_1974_);
lean_dec(v___x_1960_);
v___x_1976_ = lean_box(0);
v_isShared_1977_ = v_isSharedCheck_1981_;
goto v_resetjp_1975_;
}
v_resetjp_1975_:
{
lean_object* v___x_1979_; 
if (v_isShared_1977_ == 0)
{
v___x_1979_ = v___x_1976_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v_a_1974_);
v___x_1979_ = v_reuseFailAlloc_1980_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
return v___x_1979_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___boxed(lean_object* v_descr_1989_, lean_object* v_addImported_1990_, lean_object* v_a_1991_){
_start:
{
lean_object* v_res_1992_; 
v_res_1992_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_descr_1989_, v_addImported_1990_);
return v_res_1992_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe(lean_object* v_00_u03b1_1993_, lean_object* v_00_u03b2_1994_, lean_object* v_00_u03c3_1995_, lean_object* v_descr_1996_, lean_object* v_addImported_1997_){
_start:
{
lean_object* v___x_1999_; 
v___x_1999_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_descr_1996_, v_addImported_1997_);
return v___x_1999_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___boxed(lean_object* v_00_u03b1_2000_, lean_object* v_00_u03b2_2001_, lean_object* v_00_u03c3_2002_, lean_object* v_descr_2003_, lean_object* v_addImported_2004_, lean_object* v_a_2005_){
_start:
{
lean_object* v_res_2006_; 
v_res_2006_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe(v_00_u03b1_2000_, v_00_u03b2_2001_, v_00_u03c3_2002_, v_descr_2003_, v_addImported_2004_);
return v_res_2006_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___redArg(lean_object* v_descr_2007_){
_start:
{
lean_object* v___x_2009_; lean_object* v___x_2010_; 
lean_inc_ref(v_descr_2007_);
v___x_2009_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addImportedFn___boxed), 7, 4);
lean_closure_set(v___x_2009_, 0, lean_box(0));
lean_closure_set(v___x_2009_, 1, lean_box(0));
lean_closure_set(v___x_2009_, 2, lean_box(0));
lean_closure_set(v___x_2009_, 3, v_descr_2007_);
v___x_2010_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_descr_2007_, v___x_2009_);
return v___x_2010_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___redArg___boxed(lean_object* v_descr_2011_, lean_object* v_a_2012_){
_start:
{
lean_object* v_res_2013_; 
v_res_2013_ = l_Lean_registerScopedEnvExtension___redArg(v_descr_2011_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension(lean_object* v_00_u03b1_2014_, lean_object* v_00_u03b2_2015_, lean_object* v_00_u03c3_2016_, lean_object* v_descr_2017_){
_start:
{
lean_object* v___x_2019_; 
v___x_2019_ = l_Lean_registerScopedEnvExtension___redArg(v_descr_2017_);
return v___x_2019_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___boxed(lean_object* v_00_u03b1_2020_, lean_object* v_00_u03b2_2021_, lean_object* v_00_u03c3_2022_, lean_object* v_descr_2023_, lean_object* v_a_2024_){
_start:
{
lean_object* v_res_2025_; 
v_res_2025_ = l_Lean_registerScopedEnvExtension(v_00_u03b1_2020_, v_00_u03b2_2021_, v_00_u03c3_2022_, v_descr_2023_);
return v_res_2025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___lam__0(lean_object* v_f_2026_, lean_object* v_ps_2027_){
_start:
{
lean_object* v_importedEntries_2028_; lean_object* v_state_2029_; lean_object* v___x_2031_; uint8_t v_isShared_2032_; uint8_t v_isSharedCheck_2037_; 
v_importedEntries_2028_ = lean_ctor_get(v_ps_2027_, 0);
v_state_2029_ = lean_ctor_get(v_ps_2027_, 1);
v_isSharedCheck_2037_ = !lean_is_exclusive(v_ps_2027_);
if (v_isSharedCheck_2037_ == 0)
{
v___x_2031_ = v_ps_2027_;
v_isShared_2032_ = v_isSharedCheck_2037_;
goto v_resetjp_2030_;
}
else
{
lean_inc(v_state_2029_);
lean_inc(v_importedEntries_2028_);
lean_dec(v_ps_2027_);
v___x_2031_ = lean_box(0);
v_isShared_2032_ = v_isSharedCheck_2037_;
goto v_resetjp_2030_;
}
v_resetjp_2030_:
{
lean_object* v___x_2033_; lean_object* v___x_2035_; 
v___x_2033_ = lean_apply_1(v_f_2026_, v_state_2029_);
if (v_isShared_2032_ == 0)
{
lean_ctor_set(v___x_2031_, 1, v___x_2033_);
v___x_2035_ = v___x_2031_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2036_; 
v_reuseFailAlloc_2036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2036_, 0, v_importedEntries_2028_);
lean_ctor_set(v_reuseFailAlloc_2036_, 1, v___x_2033_);
v___x_2035_ = v_reuseFailAlloc_2036_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
return v___x_2035_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0(lean_object* v_as_2038_, size_t v_i_2039_, size_t v_stop_2040_, lean_object* v_b_2041_){
_start:
{
uint8_t v___x_2042_; 
v___x_2042_ = lean_usize_dec_eq(v_i_2039_, v_stop_2040_);
if (v___x_2042_ == 0)
{
lean_object* v___x_2043_; lean_object* v___x_2044_; size_t v___x_2045_; size_t v___x_2046_; 
v___x_2043_ = lean_array_uget_borrowed(v_as_2038_, v_i_2039_);
lean_inc(v___x_2043_);
v___x_2044_ = l_Lean_Environment_logDeclChange(v_b_2041_, v___x_2043_);
v___x_2045_ = ((size_t)1ULL);
v___x_2046_ = lean_usize_add(v_i_2039_, v___x_2045_);
v_i_2039_ = v___x_2046_;
v_b_2041_ = v___x_2044_;
goto _start;
}
else
{
return v_b_2041_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0___boxed(lean_object* v_as_2048_, lean_object* v_i_2049_, lean_object* v_stop_2050_, lean_object* v_b_2051_){
_start:
{
size_t v_i_boxed_2052_; size_t v_stop_boxed_2053_; lean_object* v_res_2054_; 
v_i_boxed_2052_ = lean_unbox_usize(v_i_2049_);
lean_dec(v_i_2049_);
v_stop_boxed_2053_ = lean_unbox_usize(v_stop_2050_);
lean_dec(v_stop_2050_);
v_res_2054_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0(v_as_2048_, v_i_boxed_2052_, v_stop_boxed_2053_, v_b_2051_);
lean_dec_ref(v_as_2048_);
return v_res_2054_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(lean_object* v_ext_2055_, lean_object* v_env_2056_, uint8_t v_changed_2057_, lean_object* v_f_2058_, lean_object* v_changedDecls_2059_){
_start:
{
lean_object* v___f_2060_; uint8_t v___y_2062_; lean_object* v___y_2063_; 
v___f_2060_ = lean_alloc_closure((void*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2060_, 0, v_f_2058_);
if (v_changed_2057_ == 0)
{
v___y_2062_ = v_changed_2057_;
v___y_2063_ = v_env_2056_;
goto v___jp_2061_;
}
else
{
lean_object* v_descr_2069_; uint8_t v___x_2070_; 
v_descr_2069_ = lean_ctor_get(v_ext_2055_, 0);
v___x_2070_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_2069_);
if (v___x_2070_ == 0)
{
v___y_2062_ = v___x_2070_;
v___y_2063_ = v_env_2056_;
goto v___jp_2061_;
}
else
{
uint8_t v_logWrites_2071_; 
v_logWrites_2071_ = lean_ctor_get_uint8(v_descr_2069_, sizeof(void*)*10 + 1);
if (v_logWrites_2071_ == 0)
{
v___y_2062_ = v___x_2070_;
v___y_2063_ = v_env_2056_;
goto v___jp_2061_;
}
else
{
lean_object* v___x_2072_; lean_object* v___x_2073_; uint8_t v___x_2074_; 
v___x_2072_ = lean_unsigned_to_nat(0u);
v___x_2073_ = lean_array_get_size(v_changedDecls_2059_);
v___x_2074_ = lean_nat_dec_lt(v___x_2072_, v___x_2073_);
if (v___x_2074_ == 0)
{
v___y_2062_ = v___x_2070_;
v___y_2063_ = v_env_2056_;
goto v___jp_2061_;
}
else
{
size_t v___x_2075_; size_t v___x_2076_; lean_object* v___x_2077_; 
v___x_2075_ = ((size_t)0ULL);
v___x_2076_ = lean_usize_of_nat(v___x_2073_);
v___x_2077_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0(v_changedDecls_2059_, v___x_2075_, v___x_2076_, v_env_2056_);
v___y_2062_ = v___x_2070_;
v___y_2063_ = v___x_2077_;
goto v___jp_2061_;
}
}
}
}
v___jp_2061_:
{
lean_object* v_ext_2064_; lean_object* v_toEnvExtension_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; 
v_ext_2064_ = lean_ctor_get(v_ext_2055_, 1);
lean_inc_ref(v_ext_2064_);
lean_dec_ref(v_ext_2055_);
v_toEnvExtension_2065_ = lean_ctor_get(v_ext_2064_, 0);
lean_inc_ref(v_toEnvExtension_2065_);
lean_dec_ref(v_ext_2064_);
v___x_2066_ = lean_box(1);
v___x_2067_ = lean_box(0);
v___x_2068_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2065_, v___y_2063_, v___f_2060_, v___x_2066_, v___x_2067_, v___y_2062_);
return v___x_2068_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___boxed(lean_object* v_ext_2078_, lean_object* v_env_2079_, lean_object* v_changed_2080_, lean_object* v_f_2081_, lean_object* v_changedDecls_2082_){
_start:
{
uint8_t v_changed_boxed_2083_; lean_object* v_res_2084_; 
v_changed_boxed_2083_ = lean_unbox(v_changed_2080_);
v_res_2084_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2078_, v_env_2079_, v_changed_boxed_2083_, v_f_2081_, v_changedDecls_2082_);
lean_dec_ref(v_changedDecls_2082_);
return v_res_2084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes(lean_object* v_00_u03b1_2085_, lean_object* v_00_u03b2_2086_, lean_object* v_00_u03c3_2087_, lean_object* v_ext_2088_, lean_object* v_env_2089_, uint8_t v_changed_2090_, lean_object* v_f_2091_, lean_object* v_changedDecls_2092_){
_start:
{
lean_object* v___x_2093_; 
v___x_2093_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2088_, v_env_2089_, v_changed_2090_, v_f_2091_, v_changedDecls_2092_);
return v___x_2093_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___boxed(lean_object* v_00_u03b1_2094_, lean_object* v_00_u03b2_2095_, lean_object* v_00_u03c3_2096_, lean_object* v_ext_2097_, lean_object* v_env_2098_, lean_object* v_changed_2099_, lean_object* v_f_2100_, lean_object* v_changedDecls_2101_){
_start:
{
uint8_t v_changed_boxed_2102_; lean_object* v_res_2103_; 
v_changed_boxed_2102_ = lean_unbox(v_changed_2099_);
v_res_2103_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes(v_00_u03b1_2094_, v_00_u03b2_2095_, v_00_u03c3_2096_, v_ext_2097_, v_env_2098_, v_changed_boxed_2102_, v_f_2100_, v_changedDecls_2101_);
lean_dec_ref(v_changedDecls_2101_);
return v_res_2103_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0(uint8_t v___x_2104_, lean_object* v_s_2105_){
_start:
{
lean_object* v_stateStack_2106_; 
v_stateStack_2106_ = lean_ctor_get(v_s_2105_, 0);
if (!lean_is_scalar(v_stateStack_2106_))
{
lean_object* v_head_2107_; lean_object* v_scopedEntries_2108_; lean_object* v_newEntries_2109_; lean_object* v___x_2111_; uint8_t v_isShared_2112_; uint8_t v_isSharedCheck_2129_; 
lean_inc_ref(v_stateStack_2106_);
v_head_2107_ = lean_ctor_get(v_stateStack_2106_, 0);
lean_inc(v_head_2107_);
v_scopedEntries_2108_ = lean_ctor_get(v_s_2105_, 1);
v_newEntries_2109_ = lean_ctor_get(v_s_2105_, 2);
v_isSharedCheck_2129_ = !lean_is_exclusive(v_s_2105_);
if (v_isSharedCheck_2129_ == 0)
{
lean_object* v_unused_2130_; 
v_unused_2130_ = lean_ctor_get(v_s_2105_, 0);
lean_dec(v_unused_2130_);
v___x_2111_ = v_s_2105_;
v_isShared_2112_ = v_isSharedCheck_2129_;
goto v_resetjp_2110_;
}
else
{
lean_inc(v_newEntries_2109_);
lean_inc(v_scopedEntries_2108_);
lean_dec(v_s_2105_);
v___x_2111_ = lean_box(0);
v_isShared_2112_ = v_isSharedCheck_2129_;
goto v_resetjp_2110_;
}
v_resetjp_2110_:
{
lean_object* v_state_2113_; lean_object* v_activeScopes_2114_; lean_object* v___x_2116_; uint8_t v_isShared_2117_; uint8_t v_isSharedCheck_2127_; 
v_state_2113_ = lean_ctor_get(v_head_2107_, 0);
v_activeScopes_2114_ = lean_ctor_get(v_head_2107_, 1);
v_isSharedCheck_2127_ = !lean_is_exclusive(v_head_2107_);
if (v_isSharedCheck_2127_ == 0)
{
lean_object* v_unused_2128_; 
v_unused_2128_ = lean_ctor_get(v_head_2107_, 2);
lean_dec(v_unused_2128_);
v___x_2116_ = v_head_2107_;
v_isShared_2117_ = v_isSharedCheck_2127_;
goto v_resetjp_2115_;
}
else
{
lean_inc(v_activeScopes_2114_);
lean_inc(v_state_2113_);
lean_dec(v_head_2107_);
v___x_2116_ = lean_box(0);
v_isShared_2117_ = v_isSharedCheck_2127_;
goto v_resetjp_2115_;
}
v_resetjp_2115_:
{
uint8_t v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2121_; 
v___x_2118_ = 1;
v___x_2119_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
if (v_isShared_2117_ == 0)
{
lean_ctor_set(v___x_2116_, 2, v___x_2119_);
v___x_2121_ = v___x_2116_;
goto v_reusejp_2120_;
}
else
{
lean_object* v_reuseFailAlloc_2126_; 
v_reuseFailAlloc_2126_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2126_, 0, v_state_2113_);
lean_ctor_set(v_reuseFailAlloc_2126_, 1, v_activeScopes_2114_);
lean_ctor_set(v_reuseFailAlloc_2126_, 2, v___x_2119_);
v___x_2121_ = v_reuseFailAlloc_2126_;
goto v_reusejp_2120_;
}
v_reusejp_2120_:
{
lean_object* v___x_2122_; lean_object* v___x_2124_; 
lean_ctor_set_uint8(v___x_2121_, sizeof(void*)*3, v___x_2118_);
lean_ctor_set_uint8(v___x_2121_, sizeof(void*)*3 + 1, v___x_2104_);
v___x_2122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2122_, 0, v___x_2121_);
lean_ctor_set(v___x_2122_, 1, v_stateStack_2106_);
if (v_isShared_2112_ == 0)
{
lean_ctor_set(v___x_2111_, 0, v___x_2122_);
v___x_2124_ = v___x_2111_;
goto v_reusejp_2123_;
}
else
{
lean_object* v_reuseFailAlloc_2125_; 
v_reuseFailAlloc_2125_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2125_, 0, v___x_2122_);
lean_ctor_set(v_reuseFailAlloc_2125_, 1, v_scopedEntries_2108_);
lean_ctor_set(v_reuseFailAlloc_2125_, 2, v_newEntries_2109_);
v___x_2124_ = v_reuseFailAlloc_2125_;
goto v_reusejp_2123_;
}
v_reusejp_2123_:
{
return v___x_2124_;
}
}
}
}
}
else
{
return v_s_2105_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0___boxed(lean_object* v___x_2131_, lean_object* v_s_2132_){
_start:
{
uint8_t v___x_59__boxed_2133_; lean_object* v_res_2134_; 
v___x_59__boxed_2133_ = lean_unbox(v___x_2131_);
v_res_2134_ = l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0(v___x_59__boxed_2133_, v_s_2132_);
return v_res_2134_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg(lean_object* v_ext_2138_, lean_object* v_env_2139_){
_start:
{
uint8_t v___x_2140_; lean_object* v___f_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; 
v___x_2140_ = 0;
v___f_2141_ = ((lean_object*)(l_Lean_ScopedEnvExtension_pushScope___redArg___closed__0));
v___x_2142_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_2143_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2138_, v_env_2139_, v___x_2140_, v___f_2141_, v___x_2142_);
return v___x_2143_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope(lean_object* v_00_u03b1_2144_, lean_object* v_00_u03b2_2145_, lean_object* v_00_u03c3_2146_, lean_object* v_ext_2147_, lean_object* v_env_2148_){
_start:
{
lean_object* v___x_2149_; 
v___x_2149_ = l_Lean_ScopedEnvExtension_pushScope___redArg(v_ext_2147_, v_env_2148_);
return v___x_2149_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope___redArg___lam__0(lean_object* v_tail_2150_, lean_object* v_s_2151_){
_start:
{
lean_object* v_scopedEntries_2152_; lean_object* v_newEntries_2153_; lean_object* v___x_2155_; uint8_t v_isShared_2156_; uint8_t v_isSharedCheck_2160_; 
v_scopedEntries_2152_ = lean_ctor_get(v_s_2151_, 1);
v_newEntries_2153_ = lean_ctor_get(v_s_2151_, 2);
v_isSharedCheck_2160_ = !lean_is_exclusive(v_s_2151_);
if (v_isSharedCheck_2160_ == 0)
{
lean_object* v_unused_2161_; 
v_unused_2161_ = lean_ctor_get(v_s_2151_, 0);
lean_dec(v_unused_2161_);
v___x_2155_ = v_s_2151_;
v_isShared_2156_ = v_isSharedCheck_2160_;
goto v_resetjp_2154_;
}
else
{
lean_inc(v_newEntries_2153_);
lean_inc(v_scopedEntries_2152_);
lean_dec(v_s_2151_);
v___x_2155_ = lean_box(0);
v_isShared_2156_ = v_isSharedCheck_2160_;
goto v_resetjp_2154_;
}
v_resetjp_2154_:
{
lean_object* v___x_2158_; 
if (v_isShared_2156_ == 0)
{
lean_ctor_set(v___x_2155_, 0, v_tail_2150_);
v___x_2158_ = v___x_2155_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v_tail_2150_);
lean_ctor_set(v_reuseFailAlloc_2159_, 1, v_scopedEntries_2152_);
lean_ctor_set(v_reuseFailAlloc_2159_, 2, v_newEntries_2153_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0(void){
_start:
{
lean_object* v___x_2162_; lean_object* v___x_2163_; 
v___x_2162_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0);
v___x_2163_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2162_);
return v___x_2163_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope___redArg(lean_object* v_ext_2164_, lean_object* v_env_2165_){
_start:
{
lean_object* v_ext_2166_; lean_object* v_toEnvExtension_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; uint8_t v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v_state_2173_; lean_object* v_stateStack_2174_; 
v_ext_2166_ = lean_ctor_get(v_ext_2164_, 1);
v_toEnvExtension_2167_ = lean_ctor_get(v_ext_2166_, 0);
v___x_2168_ = lean_box(1);
v___x_2169_ = lean_box(0);
v___x_2170_ = 0;
v___x_2171_ = lean_obj_once(&l_Lean_ScopedEnvExtension_popScope___redArg___closed__0, &l_Lean_ScopedEnvExtension_popScope___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0);
v___x_2172_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2171_, v_toEnvExtension_2167_, v_env_2165_, v___x_2168_, v___x_2169_, v___x_2170_);
v_state_2173_ = lean_ctor_get(v___x_2172_, 1);
lean_inc(v_state_2173_);
lean_dec(v___x_2172_);
v_stateStack_2174_ = lean_ctor_get(v_state_2173_, 0);
lean_inc(v_stateStack_2174_);
lean_dec(v_state_2173_);
if (lean_obj_tag(v_stateStack_2174_) == 1)
{
lean_object* v_tail_2175_; 
v_tail_2175_ = lean_ctor_get(v_stateStack_2174_, 1);
lean_inc(v_tail_2175_);
if (lean_obj_tag(v_tail_2175_) == 1)
{
lean_object* v_head_2176_; uint8_t v_scopeChanged_2177_; lean_object* v_scopeChangedDecls_2178_; lean_object* v___f_2179_; lean_object* v___x_2180_; 
v_head_2176_ = lean_ctor_get(v_stateStack_2174_, 0);
lean_inc(v_head_2176_);
lean_dec_ref_known(v_stateStack_2174_, 2);
v_scopeChanged_2177_ = lean_ctor_get_uint8(v_head_2176_, sizeof(void*)*3 + 1);
v_scopeChangedDecls_2178_ = lean_ctor_get(v_head_2176_, 2);
lean_inc_ref(v_scopeChangedDecls_2178_);
lean_dec(v_head_2176_);
v___f_2179_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_popScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2179_, 0, v_tail_2175_);
v___x_2180_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2164_, v_env_2165_, v_scopeChanged_2177_, v___f_2179_, v_scopeChangedDecls_2178_);
lean_dec_ref(v_scopeChangedDecls_2178_);
return v___x_2180_;
}
else
{
lean_dec_ref_known(v_stateStack_2174_, 2);
lean_dec(v_tail_2175_);
lean_dec_ref(v_ext_2164_);
return v_env_2165_;
}
}
else
{
lean_dec(v_stateStack_2174_);
lean_dec_ref(v_ext_2164_);
return v_env_2165_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope(lean_object* v_00_u03b1_2181_, lean_object* v_00_u03b2_2182_, lean_object* v_00_u03c3_2183_, lean_object* v_ext_2184_, lean_object* v_env_2185_){
_start:
{
lean_object* v___x_2186_; 
v___x_2186_ = l_Lean_ScopedEnvExtension_popScope___redArg(v_ext_2184_, v_env_2185_);
return v___x_2186_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(lean_object* v_a_2187_, lean_object* v_a_2188_){
_start:
{
lean_object* v_zero_2189_; uint8_t v_isZero_2190_; 
v_zero_2189_ = lean_unsigned_to_nat(0u);
v_isZero_2190_ = lean_nat_dec_eq(v_a_2187_, v_zero_2189_);
if (v_isZero_2190_ == 1)
{
return v_a_2188_;
}
else
{
if (!lean_is_scalar(v_a_2188_))
{
lean_object* v_head_2191_; lean_object* v_tail_2192_; lean_object* v___x_2194_; uint8_t v_isShared_2195_; uint8_t v_isSharedCheck_2213_; 
v_head_2191_ = lean_ctor_get(v_a_2188_, 0);
v_tail_2192_ = lean_ctor_get(v_a_2188_, 1);
v_isSharedCheck_2213_ = !lean_is_exclusive(v_a_2188_);
if (v_isSharedCheck_2213_ == 0)
{
v___x_2194_ = v_a_2188_;
v_isShared_2195_ = v_isSharedCheck_2213_;
goto v_resetjp_2193_;
}
else
{
lean_inc(v_tail_2192_);
lean_inc(v_head_2191_);
lean_dec(v_a_2188_);
v___x_2194_ = lean_box(0);
v_isShared_2195_ = v_isSharedCheck_2213_;
goto v_resetjp_2193_;
}
v_resetjp_2193_:
{
lean_object* v_state_2196_; lean_object* v_activeScopes_2197_; uint8_t v_scopeChanged_2198_; lean_object* v_scopeChangedDecls_2199_; lean_object* v___x_2201_; uint8_t v_isShared_2202_; uint8_t v_isSharedCheck_2212_; 
v_state_2196_ = lean_ctor_get(v_head_2191_, 0);
v_activeScopes_2197_ = lean_ctor_get(v_head_2191_, 1);
v_scopeChanged_2198_ = lean_ctor_get_uint8(v_head_2191_, sizeof(void*)*3 + 1);
v_scopeChangedDecls_2199_ = lean_ctor_get(v_head_2191_, 2);
v_isSharedCheck_2212_ = !lean_is_exclusive(v_head_2191_);
if (v_isSharedCheck_2212_ == 0)
{
v___x_2201_ = v_head_2191_;
v_isShared_2202_ = v_isSharedCheck_2212_;
goto v_resetjp_2200_;
}
else
{
lean_inc(v_scopeChangedDecls_2199_);
lean_inc(v_activeScopes_2197_);
lean_inc(v_state_2196_);
lean_dec(v_head_2191_);
v___x_2201_ = lean_box(0);
v_isShared_2202_ = v_isSharedCheck_2212_;
goto v_resetjp_2200_;
}
v_resetjp_2200_:
{
lean_object* v_one_2203_; lean_object* v_n_2204_; lean_object* v___x_2206_; 
v_one_2203_ = lean_unsigned_to_nat(1u);
v_n_2204_ = lean_nat_sub(v_a_2187_, v_one_2203_);
if (v_isShared_2202_ == 0)
{
v___x_2206_ = v___x_2201_;
goto v_reusejp_2205_;
}
else
{
lean_object* v_reuseFailAlloc_2211_; 
v_reuseFailAlloc_2211_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2211_, 0, v_state_2196_);
lean_ctor_set(v_reuseFailAlloc_2211_, 1, v_activeScopes_2197_);
lean_ctor_set(v_reuseFailAlloc_2211_, 2, v_scopeChangedDecls_2199_);
lean_ctor_set_uint8(v_reuseFailAlloc_2211_, sizeof(void*)*3 + 1, v_scopeChanged_2198_);
v___x_2206_ = v_reuseFailAlloc_2211_;
goto v_reusejp_2205_;
}
v_reusejp_2205_:
{
lean_object* v___x_2207_; lean_object* v___x_2209_; 
lean_ctor_set_uint8(v___x_2206_, sizeof(void*)*3, v_isZero_2190_);
v___x_2207_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_n_2204_, v_tail_2192_);
lean_dec(v_n_2204_);
if (v_isShared_2195_ == 0)
{
lean_ctor_set(v___x_2194_, 1, v___x_2207_);
lean_ctor_set(v___x_2194_, 0, v___x_2206_);
v___x_2209_ = v___x_2194_;
goto v_reusejp_2208_;
}
else
{
lean_object* v_reuseFailAlloc_2210_; 
v_reuseFailAlloc_2210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2210_, 0, v___x_2206_);
lean_ctor_set(v_reuseFailAlloc_2210_, 1, v___x_2207_);
v___x_2209_ = v_reuseFailAlloc_2210_;
goto v_reusejp_2208_;
}
v_reusejp_2208_:
{
return v___x_2209_;
}
}
}
}
}
else
{
return v_a_2188_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg___boxed(lean_object* v_a_2214_, lean_object* v_a_2215_){
_start:
{
lean_object* v_res_2216_; 
v_res_2216_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_a_2214_, v_a_2215_);
lean_dec(v_a_2214_);
return v_res_2216_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go(lean_object* v_00_u03c3_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_){
_start:
{
lean_object* v___x_2220_; 
v___x_2220_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_a_2218_, v_a_2219_);
return v___x_2220_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___boxed(lean_object* v_00_u03c3_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_){
_start:
{
lean_object* v_res_2224_; 
v_res_2224_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go(v_00_u03c3_2221_, v_a_2222_, v_a_2223_);
lean_dec(v_a_2222_);
return v_res_2224_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0(lean_object* v_depth_2225_, lean_object* v_s_2226_){
_start:
{
lean_object* v_stateStack_2227_; lean_object* v_scopedEntries_2228_; lean_object* v_newEntries_2229_; lean_object* v___x_2231_; uint8_t v_isShared_2232_; uint8_t v_isSharedCheck_2237_; 
v_stateStack_2227_ = lean_ctor_get(v_s_2226_, 0);
v_scopedEntries_2228_ = lean_ctor_get(v_s_2226_, 1);
v_newEntries_2229_ = lean_ctor_get(v_s_2226_, 2);
v_isSharedCheck_2237_ = !lean_is_exclusive(v_s_2226_);
if (v_isSharedCheck_2237_ == 0)
{
v___x_2231_ = v_s_2226_;
v_isShared_2232_ = v_isSharedCheck_2237_;
goto v_resetjp_2230_;
}
else
{
lean_inc(v_newEntries_2229_);
lean_inc(v_scopedEntries_2228_);
lean_inc(v_stateStack_2227_);
lean_dec(v_s_2226_);
v___x_2231_ = lean_box(0);
v_isShared_2232_ = v_isSharedCheck_2237_;
goto v_resetjp_2230_;
}
v_resetjp_2230_:
{
lean_object* v___x_2233_; lean_object* v___x_2235_; 
v___x_2233_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_depth_2225_, v_stateStack_2227_);
if (v_isShared_2232_ == 0)
{
lean_ctor_set(v___x_2231_, 0, v___x_2233_);
v___x_2235_ = v___x_2231_;
goto v_reusejp_2234_;
}
else
{
lean_object* v_reuseFailAlloc_2236_; 
v_reuseFailAlloc_2236_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2236_, 0, v___x_2233_);
lean_ctor_set(v_reuseFailAlloc_2236_, 1, v_scopedEntries_2228_);
lean_ctor_set(v_reuseFailAlloc_2236_, 2, v_newEntries_2229_);
v___x_2235_ = v_reuseFailAlloc_2236_;
goto v_reusejp_2234_;
}
v_reusejp_2234_:
{
return v___x_2235_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0___boxed(lean_object* v_depth_2238_, lean_object* v_s_2239_){
_start:
{
lean_object* v_res_2240_; 
v_res_2240_ = l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0(v_depth_2238_, v_s_2239_);
lean_dec(v_depth_2238_);
return v_res_2240_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(lean_object* v_ext_2241_, lean_object* v_env_2242_, lean_object* v_depth_2243_){
_start:
{
lean_object* v___f_2244_; uint8_t v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; 
v___f_2244_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2244_, 0, v_depth_2243_);
v___x_2245_ = 0;
v___x_2246_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_2247_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2241_, v_env_2242_, v___x_2245_, v___f_2244_, v___x_2246_);
return v___x_2247_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal(lean_object* v_00_u03b1_2248_, lean_object* v_00_u03b2_2249_, lean_object* v_00_u03c3_2250_, lean_object* v_ext_2251_, lean_object* v_env_2252_, lean_object* v_depth_2253_){
_start:
{
lean_object* v___x_2254_; 
v___x_2254_ = l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(v_ext_2251_, v_env_2252_, v_depth_2253_);
return v___x_2254_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg(lean_object* v_ext_2257_, lean_object* v_b_2258_){
_start:
{
lean_object* v_descr_2259_; lean_object* v_entryDecl_x3f_2260_; 
v_descr_2259_ = lean_ctor_get(v_ext_2257_, 0);
lean_inc_ref(v_descr_2259_);
lean_dec_ref(v_ext_2257_);
v_entryDecl_x3f_2260_ = lean_ctor_get(v_descr_2259_, 8);
lean_inc(v_entryDecl_x3f_2260_);
lean_dec_ref(v_descr_2259_);
if (lean_obj_tag(v_entryDecl_x3f_2260_) == 1)
{
lean_object* v_val_2261_; lean_object* v___x_2263_; uint8_t v_isShared_2264_; uint8_t v_isSharedCheck_2269_; 
v_val_2261_ = lean_ctor_get(v_entryDecl_x3f_2260_, 0);
v_isSharedCheck_2269_ = !lean_is_exclusive(v_entryDecl_x3f_2260_);
if (v_isSharedCheck_2269_ == 0)
{
v___x_2263_ = v_entryDecl_x3f_2260_;
v_isShared_2264_ = v_isSharedCheck_2269_;
goto v_resetjp_2262_;
}
else
{
lean_inc(v_val_2261_);
lean_dec(v_entryDecl_x3f_2260_);
v___x_2263_ = lean_box(0);
v_isShared_2264_ = v_isSharedCheck_2269_;
goto v_resetjp_2262_;
}
v_resetjp_2262_:
{
lean_object* v___x_2265_; lean_object* v___x_2267_; 
v___x_2265_ = lean_apply_1(v_val_2261_, v_b_2258_);
if (v_isShared_2264_ == 0)
{
lean_ctor_set(v___x_2263_, 0, v___x_2265_);
v___x_2267_ = v___x_2263_;
goto v_reusejp_2266_;
}
else
{
lean_object* v_reuseFailAlloc_2268_; 
v_reuseFailAlloc_2268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2268_, 0, v___x_2265_);
v___x_2267_ = v_reuseFailAlloc_2268_;
goto v_reusejp_2266_;
}
v_reusejp_2266_:
{
return v___x_2267_;
}
}
}
else
{
lean_object* v___x_2270_; 
lean_dec(v_entryDecl_x3f_2260_);
lean_dec(v_b_2258_);
v___x_2270_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg___closed__0));
return v___x_2270_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog(lean_object* v_00_u03b1_2271_, lean_object* v_00_u03b2_2272_, lean_object* v_00_u03c3_2273_, lean_object* v_ext_2274_, lean_object* v_b_2275_){
_start:
{
lean_object* v_descr_2276_; lean_object* v_entryDecl_x3f_2277_; 
v_descr_2276_ = lean_ctor_get(v_ext_2274_, 0);
lean_inc_ref(v_descr_2276_);
lean_dec_ref(v_ext_2274_);
v_entryDecl_x3f_2277_ = lean_ctor_get(v_descr_2276_, 8);
lean_inc(v_entryDecl_x3f_2277_);
lean_dec_ref(v_descr_2276_);
if (lean_obj_tag(v_entryDecl_x3f_2277_) == 1)
{
lean_object* v_val_2278_; lean_object* v___x_2280_; uint8_t v_isShared_2281_; uint8_t v_isSharedCheck_2286_; 
v_val_2278_ = lean_ctor_get(v_entryDecl_x3f_2277_, 0);
v_isSharedCheck_2286_ = !lean_is_exclusive(v_entryDecl_x3f_2277_);
if (v_isSharedCheck_2286_ == 0)
{
v___x_2280_ = v_entryDecl_x3f_2277_;
v_isShared_2281_ = v_isSharedCheck_2286_;
goto v_resetjp_2279_;
}
else
{
lean_inc(v_val_2278_);
lean_dec(v_entryDecl_x3f_2277_);
v___x_2280_ = lean_box(0);
v_isShared_2281_ = v_isSharedCheck_2286_;
goto v_resetjp_2279_;
}
v_resetjp_2279_:
{
lean_object* v___x_2282_; lean_object* v___x_2284_; 
v___x_2282_ = lean_apply_1(v_val_2278_, v_b_2275_);
if (v_isShared_2281_ == 0)
{
lean_ctor_set(v___x_2280_, 0, v___x_2282_);
v___x_2284_ = v___x_2280_;
goto v_reusejp_2283_;
}
else
{
lean_object* v_reuseFailAlloc_2285_; 
v_reuseFailAlloc_2285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2285_, 0, v___x_2282_);
v___x_2284_ = v_reuseFailAlloc_2285_;
goto v_reusejp_2283_;
}
v_reusejp_2283_:
{
return v___x_2284_;
}
}
}
else
{
lean_object* v___x_2287_; 
lean_dec(v_entryDecl_x3f_2277_);
lean_dec(v_b_2275_);
v___x_2287_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg___closed__0));
return v___x_2287_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry___redArg___lam__0(lean_object* v_addEntryFn_2288_, lean_object* v___x_2289_, lean_object* v_s_2290_){
_start:
{
lean_object* v_importedEntries_2291_; lean_object* v_state_2292_; lean_object* v___x_2294_; uint8_t v_isShared_2295_; uint8_t v_isSharedCheck_2300_; 
v_importedEntries_2291_ = lean_ctor_get(v_s_2290_, 0);
v_state_2292_ = lean_ctor_get(v_s_2290_, 1);
v_isSharedCheck_2300_ = !lean_is_exclusive(v_s_2290_);
if (v_isSharedCheck_2300_ == 0)
{
v___x_2294_ = v_s_2290_;
v_isShared_2295_ = v_isSharedCheck_2300_;
goto v_resetjp_2293_;
}
else
{
lean_inc(v_state_2292_);
lean_inc(v_importedEntries_2291_);
lean_dec(v_s_2290_);
v___x_2294_ = lean_box(0);
v_isShared_2295_ = v_isSharedCheck_2300_;
goto v_resetjp_2293_;
}
v_resetjp_2293_:
{
lean_object* v_state_2296_; lean_object* v___x_2298_; 
v_state_2296_ = lean_apply_2(v_addEntryFn_2288_, v_state_2292_, v___x_2289_);
if (v_isShared_2295_ == 0)
{
lean_ctor_set(v___x_2294_, 1, v_state_2296_);
v___x_2298_ = v___x_2294_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2299_; 
v_reuseFailAlloc_2299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2299_, 0, v_importedEntries_2291_);
lean_ctor_set(v_reuseFailAlloc_2299_, 1, v_state_2296_);
v___x_2298_ = v_reuseFailAlloc_2299_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
return v___x_2298_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry___redArg(lean_object* v_ext_2301_, lean_object* v_env_2302_, lean_object* v_b_2303_){
_start:
{
lean_object* v_ext_2304_; lean_object* v_toEnvExtension_2305_; lean_object* v_descr_2306_; lean_object* v_addEntryFn_2307_; lean_object* v_asyncMode_2308_; uint8_t v_logWrites_2309_; lean_object* v_entryDecl_x3f_2310_; lean_object* v___x_2311_; lean_object* v___f_2312_; lean_object* v___x_2313_; lean_object* v_declName_2315_; 
v_ext_2304_ = lean_ctor_get(v_ext_2301_, 1);
lean_inc_ref(v_ext_2304_);
v_toEnvExtension_2305_ = lean_ctor_get(v_ext_2304_, 0);
lean_inc_ref(v_toEnvExtension_2305_);
v_descr_2306_ = lean_ctor_get(v_ext_2301_, 0);
lean_inc_ref(v_descr_2306_);
lean_dec_ref(v_ext_2301_);
v_addEntryFn_2307_ = lean_ctor_get(v_ext_2304_, 3);
lean_inc(v_addEntryFn_2307_);
lean_dec_ref(v_ext_2304_);
v_asyncMode_2308_ = lean_ctor_get(v_toEnvExtension_2305_, 2);
lean_inc(v_asyncMode_2308_);
v_logWrites_2309_ = lean_ctor_get_uint8(v_toEnvExtension_2305_, sizeof(void*)*6);
v_entryDecl_x3f_2310_ = lean_ctor_get(v_descr_2306_, 8);
lean_inc(v_entryDecl_x3f_2310_);
lean_dec_ref(v_descr_2306_);
lean_inc(v_b_2303_);
v___x_2311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2311_, 0, v_b_2303_);
v___f_2312_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addEntry___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2312_, 0, v_addEntryFn_2307_);
lean_closure_set(v___f_2312_, 1, v___x_2311_);
v___x_2313_ = lean_box(0);
if (lean_obj_tag(v_entryDecl_x3f_2310_) == 1)
{
lean_object* v_val_2320_; lean_object* v___x_2321_; 
v_val_2320_ = lean_ctor_get(v_entryDecl_x3f_2310_, 0);
lean_inc(v_val_2320_);
lean_dec_ref_known(v_entryDecl_x3f_2310_, 1);
v___x_2321_ = lean_apply_1(v_val_2320_, v_b_2303_);
v_declName_2315_ = v___x_2321_;
goto v___jp_2314_;
}
else
{
lean_dec(v_entryDecl_x3f_2310_);
lean_dec(v_b_2303_);
v_declName_2315_ = v___x_2313_;
goto v___jp_2314_;
}
v___jp_2314_:
{
uint8_t v___x_2316_; 
v___x_2316_ = 1;
if (v_logWrites_2309_ == 0)
{
lean_object* v___x_2317_; 
lean_dec(v_declName_2315_);
v___x_2317_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2305_, v_env_2302_, v___f_2312_, v_asyncMode_2308_, v___x_2313_, v___x_2316_);
lean_dec(v_asyncMode_2308_);
return v___x_2317_;
}
else
{
lean_object* v___x_2318_; lean_object* v___x_2319_; 
v___x_2318_ = l_Lean_Environment_logDeclChange(v_env_2302_, v_declName_2315_);
v___x_2319_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2305_, v___x_2318_, v___f_2312_, v_asyncMode_2308_, v___x_2313_, v___x_2316_);
lean_dec(v_asyncMode_2308_);
return v___x_2319_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry(lean_object* v_00_u03b1_2322_, lean_object* v_00_u03b2_2323_, lean_object* v_00_u03c3_2324_, lean_object* v_ext_2325_, lean_object* v_env_2326_, lean_object* v_b_2327_){
_start:
{
lean_object* v___x_2328_; 
v___x_2328_ = l_Lean_ScopedEnvExtension_addEntry___redArg(v_ext_2325_, v_env_2326_, v_b_2327_);
return v___x_2328_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addScopedEntry___redArg(lean_object* v_ext_2329_, lean_object* v_env_2330_, lean_object* v_namespaceName_2331_, lean_object* v_b_2332_){
_start:
{
lean_object* v_ext_2333_; lean_object* v_toEnvExtension_2334_; lean_object* v_descr_2335_; lean_object* v___x_2337_; uint8_t v_isShared_2338_; uint8_t v_isSharedCheck_2356_; 
v_ext_2333_ = lean_ctor_get(v_ext_2329_, 1);
lean_inc_ref(v_ext_2333_);
v_toEnvExtension_2334_ = lean_ctor_get(v_ext_2333_, 0);
lean_inc_ref(v_toEnvExtension_2334_);
v_descr_2335_ = lean_ctor_get(v_ext_2329_, 0);
v_isSharedCheck_2356_ = !lean_is_exclusive(v_ext_2329_);
if (v_isSharedCheck_2356_ == 0)
{
lean_object* v_unused_2357_; 
v_unused_2357_ = lean_ctor_get(v_ext_2329_, 1);
lean_dec(v_unused_2357_);
v___x_2337_ = v_ext_2329_;
v_isShared_2338_ = v_isSharedCheck_2356_;
goto v_resetjp_2336_;
}
else
{
lean_inc(v_descr_2335_);
lean_dec(v_ext_2329_);
v___x_2337_ = lean_box(0);
v_isShared_2338_ = v_isSharedCheck_2356_;
goto v_resetjp_2336_;
}
v_resetjp_2336_:
{
lean_object* v_addEntryFn_2339_; lean_object* v_asyncMode_2340_; uint8_t v_logWrites_2341_; lean_object* v_entryDecl_x3f_2342_; lean_object* v___x_2344_; 
v_addEntryFn_2339_ = lean_ctor_get(v_ext_2333_, 3);
lean_inc(v_addEntryFn_2339_);
lean_dec_ref(v_ext_2333_);
v_asyncMode_2340_ = lean_ctor_get(v_toEnvExtension_2334_, 2);
lean_inc(v_asyncMode_2340_);
v_logWrites_2341_ = lean_ctor_get_uint8(v_toEnvExtension_2334_, sizeof(void*)*6);
v_entryDecl_x3f_2342_ = lean_ctor_get(v_descr_2335_, 8);
lean_inc(v_entryDecl_x3f_2342_);
lean_dec_ref(v_descr_2335_);
lean_inc(v_b_2332_);
if (v_isShared_2338_ == 0)
{
lean_ctor_set_tag(v___x_2337_, 1);
lean_ctor_set(v___x_2337_, 1, v_b_2332_);
lean_ctor_set(v___x_2337_, 0, v_namespaceName_2331_);
v___x_2344_ = v___x_2337_;
goto v_reusejp_2343_;
}
else
{
lean_object* v_reuseFailAlloc_2355_; 
v_reuseFailAlloc_2355_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2355_, 0, v_namespaceName_2331_);
lean_ctor_set(v_reuseFailAlloc_2355_, 1, v_b_2332_);
v___x_2344_ = v_reuseFailAlloc_2355_;
goto v_reusejp_2343_;
}
v_reusejp_2343_:
{
lean_object* v___f_2345_; lean_object* v___x_2346_; lean_object* v_declName_2348_; 
v___f_2345_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addEntry___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2345_, 0, v_addEntryFn_2339_);
lean_closure_set(v___f_2345_, 1, v___x_2344_);
v___x_2346_ = lean_box(0);
if (lean_obj_tag(v_entryDecl_x3f_2342_) == 1)
{
lean_object* v_val_2353_; lean_object* v___x_2354_; 
v_val_2353_ = lean_ctor_get(v_entryDecl_x3f_2342_, 0);
lean_inc(v_val_2353_);
lean_dec_ref_known(v_entryDecl_x3f_2342_, 1);
v___x_2354_ = lean_apply_1(v_val_2353_, v_b_2332_);
v_declName_2348_ = v___x_2354_;
goto v___jp_2347_;
}
else
{
lean_dec(v_entryDecl_x3f_2342_);
lean_dec(v_b_2332_);
v_declName_2348_ = v___x_2346_;
goto v___jp_2347_;
}
v___jp_2347_:
{
uint8_t v___x_2349_; 
v___x_2349_ = 1;
if (v_logWrites_2341_ == 0)
{
lean_object* v___x_2350_; 
lean_dec(v_declName_2348_);
v___x_2350_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2334_, v_env_2330_, v___f_2345_, v_asyncMode_2340_, v___x_2346_, v___x_2349_);
lean_dec(v_asyncMode_2340_);
return v___x_2350_;
}
else
{
lean_object* v___x_2351_; lean_object* v___x_2352_; 
v___x_2351_ = l_Lean_Environment_logDeclChange(v_env_2330_, v_declName_2348_);
v___x_2352_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2334_, v___x_2351_, v___f_2345_, v_asyncMode_2340_, v___x_2346_, v___x_2349_);
lean_dec(v_asyncMode_2340_);
return v___x_2352_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addScopedEntry(lean_object* v_00_u03b1_2358_, lean_object* v_00_u03b2_2359_, lean_object* v_00_u03c3_2360_, lean_object* v_ext_2361_, lean_object* v_env_2362_, lean_object* v_namespaceName_2363_, lean_object* v_b_2364_){
_start:
{
lean_object* v___x_2365_; 
v___x_2365_ = l_Lean_ScopedEnvExtension_addScopedEntry___redArg(v_ext_2361_, v_env_2362_, v_namespaceName_2363_, v_b_2364_);
return v___x_2365_;
}
}
LEAN_EXPORT lean_object* l_Lean_stateStackModify___redArg___lam__0(lean_object* v_descr_2366_, lean_object* v_b_2367_, lean_object* v_x_2368_){
_start:
{
lean_object* v_addEntry_2369_; lean_object* v___x_2370_; 
v_addEntry_2369_ = lean_ctor_get(v_descr_2366_, 4);
lean_inc(v_addEntry_2369_);
lean_dec_ref(v_descr_2366_);
v___x_2370_ = lean_apply_2(v_addEntry_2369_, v_x_2368_, v_b_2367_);
return v___x_2370_;
}
}
LEAN_EXPORT lean_object* l_Lean_stateStackModify___redArg(lean_object* v_ext_2371_, lean_object* v_states_2372_, lean_object* v_b_2373_){
_start:
{
if (!lean_is_scalar(v_states_2372_))
{
lean_object* v_head_2374_; lean_object* v_tail_2375_; lean_object* v___x_2377_; uint8_t v_isShared_2378_; uint8_t v_isSharedCheck_2391_; 
v_head_2374_ = lean_ctor_get(v_states_2372_, 0);
v_tail_2375_ = lean_ctor_get(v_states_2372_, 1);
v_isSharedCheck_2391_ = !lean_is_exclusive(v_states_2372_);
if (v_isSharedCheck_2391_ == 0)
{
v___x_2377_ = v_states_2372_;
v_isShared_2378_ = v_isSharedCheck_2391_;
goto v_resetjp_2376_;
}
else
{
lean_inc(v_tail_2375_);
lean_inc(v_head_2374_);
lean_dec(v_states_2372_);
v___x_2377_ = lean_box(0);
v_isShared_2378_ = v_isSharedCheck_2391_;
goto v_resetjp_2376_;
}
v_resetjp_2376_:
{
lean_object* v_descr_2379_; lean_object* v___f_2380_; lean_object* v___x_2381_; lean_object* v_top_2382_; uint8_t v_delimitsLocal_2383_; 
v_descr_2379_ = lean_ctor_get(v_ext_2371_, 0);
lean_inc_n(v_b_2373_, 2);
lean_inc_ref_n(v_descr_2379_, 2);
v___f_2380_ = lean_alloc_closure((void*)(l_Lean_stateStackModify___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2380_, 0, v_descr_2379_);
lean_closure_set(v___f_2380_, 1, v_b_2373_);
v___x_2381_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_2374_, v___f_2380_);
v_top_2382_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_2379_, v___x_2381_, v_b_2373_);
v_delimitsLocal_2383_ = lean_ctor_get_uint8(v_top_2382_, sizeof(void*)*3);
if (v_delimitsLocal_2383_ == 0)
{
lean_object* v___x_2384_; lean_object* v___x_2386_; 
v___x_2384_ = l_Lean_stateStackModify___redArg(v_ext_2371_, v_tail_2375_, v_b_2373_);
if (v_isShared_2378_ == 0)
{
lean_ctor_set(v___x_2377_, 1, v___x_2384_);
lean_ctor_set(v___x_2377_, 0, v_top_2382_);
v___x_2386_ = v___x_2377_;
goto v_reusejp_2385_;
}
else
{
lean_object* v_reuseFailAlloc_2387_; 
v_reuseFailAlloc_2387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2387_, 0, v_top_2382_);
lean_ctor_set(v_reuseFailAlloc_2387_, 1, v___x_2384_);
v___x_2386_ = v_reuseFailAlloc_2387_;
goto v_reusejp_2385_;
}
v_reusejp_2385_:
{
return v___x_2386_;
}
}
else
{
lean_object* v___x_2389_; 
lean_dec(v_b_2373_);
lean_dec_ref(v_ext_2371_);
if (v_isShared_2378_ == 0)
{
lean_ctor_set(v___x_2377_, 0, v_top_2382_);
v___x_2389_ = v___x_2377_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v_top_2382_);
lean_ctor_set(v_reuseFailAlloc_2390_, 1, v_tail_2375_);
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
else
{
lean_dec(v_b_2373_);
lean_dec_ref(v_ext_2371_);
return v_states_2372_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_stateStackModify(lean_object* v_00_u03b1_2392_, lean_object* v_00_u03b2_2393_, lean_object* v_00_u03c3_2394_, lean_object* v_ext_2395_, lean_object* v_states_2396_, lean_object* v_b_2397_){
_start:
{
lean_object* v___x_2398_; 
v___x_2398_ = l_Lean_stateStackModify___redArg(v_ext_2395_, v_states_2396_, v_b_2397_);
return v___x_2398_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry___redArg___lam__0(lean_object* v_ext_2399_, lean_object* v_b_2400_, lean_object* v_ps_2401_){
_start:
{
lean_object* v_state_2402_; lean_object* v_importedEntries_2403_; lean_object* v___x_2405_; uint8_t v_isShared_2406_; uint8_t v_isSharedCheck_2421_; 
v_state_2402_ = lean_ctor_get(v_ps_2401_, 1);
v_importedEntries_2403_ = lean_ctor_get(v_ps_2401_, 0);
v_isSharedCheck_2421_ = !lean_is_exclusive(v_ps_2401_);
if (v_isSharedCheck_2421_ == 0)
{
v___x_2405_ = v_ps_2401_;
v_isShared_2406_ = v_isSharedCheck_2421_;
goto v_resetjp_2404_;
}
else
{
lean_inc(v_state_2402_);
lean_inc(v_importedEntries_2403_);
lean_dec(v_ps_2401_);
v___x_2405_ = lean_box(0);
v_isShared_2406_ = v_isSharedCheck_2421_;
goto v_resetjp_2404_;
}
v_resetjp_2404_:
{
lean_object* v_stateStack_2407_; lean_object* v_scopedEntries_2408_; lean_object* v_newEntries_2409_; lean_object* v___x_2411_; uint8_t v_isShared_2412_; uint8_t v_isSharedCheck_2420_; 
v_stateStack_2407_ = lean_ctor_get(v_state_2402_, 0);
v_scopedEntries_2408_ = lean_ctor_get(v_state_2402_, 1);
v_newEntries_2409_ = lean_ctor_get(v_state_2402_, 2);
v_isSharedCheck_2420_ = !lean_is_exclusive(v_state_2402_);
if (v_isSharedCheck_2420_ == 0)
{
v___x_2411_ = v_state_2402_;
v_isShared_2412_ = v_isSharedCheck_2420_;
goto v_resetjp_2410_;
}
else
{
lean_inc(v_newEntries_2409_);
lean_inc(v_scopedEntries_2408_);
lean_inc(v_stateStack_2407_);
lean_dec(v_state_2402_);
v___x_2411_ = lean_box(0);
v_isShared_2412_ = v_isSharedCheck_2420_;
goto v_resetjp_2410_;
}
v_resetjp_2410_:
{
lean_object* v___x_2413_; lean_object* v___x_2415_; 
v___x_2413_ = l_Lean_stateStackModify___redArg(v_ext_2399_, v_stateStack_2407_, v_b_2400_);
if (v_isShared_2412_ == 0)
{
lean_ctor_set(v___x_2411_, 0, v___x_2413_);
v___x_2415_ = v___x_2411_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2419_; 
v_reuseFailAlloc_2419_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2419_, 0, v___x_2413_);
lean_ctor_set(v_reuseFailAlloc_2419_, 1, v_scopedEntries_2408_);
lean_ctor_set(v_reuseFailAlloc_2419_, 2, v_newEntries_2409_);
v___x_2415_ = v_reuseFailAlloc_2419_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
lean_object* v___x_2417_; 
if (v_isShared_2406_ == 0)
{
lean_ctor_set(v___x_2405_, 1, v___x_2415_);
v___x_2417_ = v___x_2405_;
goto v_reusejp_2416_;
}
else
{
lean_object* v_reuseFailAlloc_2418_; 
v_reuseFailAlloc_2418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2418_, 0, v_importedEntries_2403_);
lean_ctor_set(v_reuseFailAlloc_2418_, 1, v___x_2415_);
v___x_2417_ = v_reuseFailAlloc_2418_;
goto v_reusejp_2416_;
}
v_reusejp_2416_:
{
return v___x_2417_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry___redArg(lean_object* v_ext_2422_, lean_object* v_env_2423_, lean_object* v_b_2424_){
_start:
{
lean_object* v_descr_2425_; lean_object* v_ext_2426_; lean_object* v_entryDecl_x3f_2427_; lean_object* v___f_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; uint8_t v___x_2431_; lean_object* v_declName_2433_; 
v_descr_2425_ = lean_ctor_get(v_ext_2422_, 0);
v_ext_2426_ = lean_ctor_get(v_ext_2422_, 1);
lean_inc_ref(v_ext_2426_);
v_entryDecl_x3f_2427_ = lean_ctor_get(v_descr_2425_, 8);
lean_inc(v_entryDecl_x3f_2427_);
lean_inc(v_b_2424_);
v___f_2428_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addLocalEntry___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2428_, 0, v_ext_2422_);
lean_closure_set(v___f_2428_, 1, v_b_2424_);
v___x_2429_ = lean_box(1);
v___x_2430_ = lean_box(0);
v___x_2431_ = 1;
if (lean_obj_tag(v_entryDecl_x3f_2427_) == 1)
{
lean_object* v_val_2439_; lean_object* v___x_2440_; 
v_val_2439_ = lean_ctor_get(v_entryDecl_x3f_2427_, 0);
lean_inc(v_val_2439_);
lean_dec_ref_known(v_entryDecl_x3f_2427_, 1);
v___x_2440_ = lean_apply_1(v_val_2439_, v_b_2424_);
v_declName_2433_ = v___x_2440_;
goto v___jp_2432_;
}
else
{
lean_dec(v_entryDecl_x3f_2427_);
lean_dec(v_b_2424_);
v_declName_2433_ = v___x_2430_;
goto v___jp_2432_;
}
v___jp_2432_:
{
lean_object* v_toEnvExtension_2434_; uint8_t v_logWrites_2435_; 
v_toEnvExtension_2434_ = lean_ctor_get(v_ext_2426_, 0);
lean_inc_ref(v_toEnvExtension_2434_);
lean_dec_ref(v_ext_2426_);
v_logWrites_2435_ = lean_ctor_get_uint8(v_toEnvExtension_2434_, sizeof(void*)*6);
if (v_logWrites_2435_ == 0)
{
lean_object* v___x_2436_; 
lean_dec(v_declName_2433_);
v___x_2436_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2434_, v_env_2423_, v___f_2428_, v___x_2429_, v___x_2430_, v___x_2431_);
return v___x_2436_;
}
else
{
lean_object* v___x_2437_; lean_object* v___x_2438_; 
v___x_2437_ = l_Lean_Environment_logDeclChange(v_env_2423_, v_declName_2433_);
v___x_2438_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2434_, v___x_2437_, v___f_2428_, v___x_2429_, v___x_2430_, v___x_2431_);
return v___x_2438_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry(lean_object* v_00_u03b1_2441_, lean_object* v_00_u03b2_2442_, lean_object* v_00_u03c3_2443_, lean_object* v_ext_2444_, lean_object* v_env_2445_, lean_object* v_b_2446_){
_start:
{
lean_object* v___x_2447_; 
v___x_2447_ = l_Lean_ScopedEnvExtension_addLocalEntry___redArg(v_ext_2444_, v_env_2445_, v_b_2446_);
return v___x_2447_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___redArg(lean_object* v_env_2448_, lean_object* v_ext_2449_, lean_object* v_b_2450_, uint8_t v_kind_2451_, lean_object* v_namespaceName_2452_){
_start:
{
switch(v_kind_2451_)
{
case 0:
{
lean_object* v___x_2453_; 
lean_dec(v_namespaceName_2452_);
v___x_2453_ = l_Lean_ScopedEnvExtension_addEntry___redArg(v_ext_2449_, v_env_2448_, v_b_2450_);
return v___x_2453_;
}
case 1:
{
lean_object* v___x_2454_; 
lean_dec(v_namespaceName_2452_);
v___x_2454_ = l_Lean_ScopedEnvExtension_addLocalEntry___redArg(v_ext_2449_, v_env_2448_, v_b_2450_);
return v___x_2454_;
}
default: 
{
lean_object* v___x_2455_; 
v___x_2455_ = l_Lean_ScopedEnvExtension_addScopedEntry___redArg(v_ext_2449_, v_env_2448_, v_namespaceName_2452_, v_b_2450_);
return v___x_2455_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___redArg___boxed(lean_object* v_env_2456_, lean_object* v_ext_2457_, lean_object* v_b_2458_, lean_object* v_kind_2459_, lean_object* v_namespaceName_2460_){
_start:
{
uint8_t v_kind_boxed_2461_; lean_object* v_res_2462_; 
v_kind_boxed_2461_ = lean_unbox(v_kind_2459_);
v_res_2462_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_2456_, v_ext_2457_, v_b_2458_, v_kind_boxed_2461_, v_namespaceName_2460_);
return v_res_2462_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore(lean_object* v_00_u03b1_2463_, lean_object* v_00_u03b2_2464_, lean_object* v_00_u03c3_2465_, lean_object* v_env_2466_, lean_object* v_ext_2467_, lean_object* v_b_2468_, uint8_t v_kind_2469_, lean_object* v_namespaceName_2470_){
_start:
{
lean_object* v___x_2471_; 
v___x_2471_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_2466_, v_ext_2467_, v_b_2468_, v_kind_2469_, v_namespaceName_2470_);
return v___x_2471_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___boxed(lean_object* v_00_u03b1_2472_, lean_object* v_00_u03b2_2473_, lean_object* v_00_u03c3_2474_, lean_object* v_env_2475_, lean_object* v_ext_2476_, lean_object* v_b_2477_, lean_object* v_kind_2478_, lean_object* v_namespaceName_2479_){
_start:
{
uint8_t v_kind_boxed_2480_; lean_object* v_res_2481_; 
v_kind_boxed_2480_ = lean_unbox(v_kind_2478_);
v_res_2481_ = l_Lean_ScopedEnvExtension_addCore(v_00_u03b1_2472_, v_00_u03b2_2473_, v_00_u03c3_2474_, v_env_2475_, v_ext_2476_, v_b_2477_, v_kind_boxed_2480_, v_namespaceName_2479_);
return v_res_2481_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__0(lean_object* v_ext_2482_, lean_object* v_b_2483_, uint8_t v_kind_2484_, lean_object* v_ns_2485_, lean_object* v_x_2486_){
_start:
{
lean_object* v___x_2487_; 
v___x_2487_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_x_2486_, v_ext_2482_, v_b_2483_, v_kind_2484_, v_ns_2485_);
return v___x_2487_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__0___boxed(lean_object* v_ext_2488_, lean_object* v_b_2489_, lean_object* v_kind_2490_, lean_object* v_ns_2491_, lean_object* v_x_2492_){
_start:
{
uint8_t v_kind_boxed_2493_; lean_object* v_res_2494_; 
v_kind_boxed_2493_ = lean_unbox(v_kind_2490_);
v_res_2494_ = l_Lean_ScopedEnvExtension_add___redArg___lam__0(v_ext_2488_, v_b_2489_, v_kind_boxed_2493_, v_ns_2491_, v_x_2492_);
return v_res_2494_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__1(lean_object* v_inst_2495_, lean_object* v_ext_2496_, lean_object* v_b_2497_, uint8_t v_kind_2498_, lean_object* v_ns_2499_){
_start:
{
lean_object* v_modifyEnv_2500_; lean_object* v___x_2501_; lean_object* v___f_2502_; lean_object* v___x_2503_; 
v_modifyEnv_2500_ = lean_ctor_get(v_inst_2495_, 1);
lean_inc(v_modifyEnv_2500_);
lean_dec_ref(v_inst_2495_);
v___x_2501_ = lean_box(v_kind_2498_);
v___f_2502_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_add___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2502_, 0, v_ext_2496_);
lean_closure_set(v___f_2502_, 1, v_b_2497_);
lean_closure_set(v___f_2502_, 2, v___x_2501_);
lean_closure_set(v___f_2502_, 3, v_ns_2499_);
v___x_2503_ = lean_apply_1(v_modifyEnv_2500_, v___f_2502_);
return v___x_2503_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__1___boxed(lean_object* v_inst_2504_, lean_object* v_ext_2505_, lean_object* v_b_2506_, lean_object* v_kind_2507_, lean_object* v_ns_2508_){
_start:
{
uint8_t v_kind_boxed_2509_; lean_object* v_res_2510_; 
v_kind_boxed_2509_ = lean_unbox(v_kind_2507_);
v_res_2510_ = l_Lean_ScopedEnvExtension_add___redArg___lam__1(v_inst_2504_, v_ext_2505_, v_b_2506_, v_kind_boxed_2509_, v_ns_2508_);
return v_res_2510_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg(lean_object* v_inst_2511_, lean_object* v_inst_2512_, lean_object* v_inst_2513_, lean_object* v_ext_2514_, lean_object* v_b_2515_, uint8_t v_kind_2516_){
_start:
{
lean_object* v_toBind_2517_; lean_object* v_getCurrNamespace_2518_; lean_object* v___x_2519_; lean_object* v___f_2520_; lean_object* v___x_2521_; 
v_toBind_2517_ = lean_ctor_get(v_inst_2511_, 1);
lean_inc(v_toBind_2517_);
lean_dec_ref(v_inst_2511_);
v_getCurrNamespace_2518_ = lean_ctor_get(v_inst_2512_, 0);
lean_inc(v_getCurrNamespace_2518_);
lean_dec_ref(v_inst_2512_);
v___x_2519_ = lean_box(v_kind_2516_);
v___f_2520_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_add___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_2520_, 0, v_inst_2513_);
lean_closure_set(v___f_2520_, 1, v_ext_2514_);
lean_closure_set(v___f_2520_, 2, v_b_2515_);
lean_closure_set(v___f_2520_, 3, v___x_2519_);
v___x_2521_ = lean_apply_4(v_toBind_2517_, lean_box(0), lean_box(0), v_getCurrNamespace_2518_, v___f_2520_);
return v___x_2521_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___boxed(lean_object* v_inst_2522_, lean_object* v_inst_2523_, lean_object* v_inst_2524_, lean_object* v_ext_2525_, lean_object* v_b_2526_, lean_object* v_kind_2527_){
_start:
{
uint8_t v_kind_boxed_2528_; lean_object* v_res_2529_; 
v_kind_boxed_2528_ = lean_unbox(v_kind_2527_);
v_res_2529_ = l_Lean_ScopedEnvExtension_add___redArg(v_inst_2522_, v_inst_2523_, v_inst_2524_, v_ext_2525_, v_b_2526_, v_kind_boxed_2528_);
return v_res_2529_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add(lean_object* v_m_2530_, lean_object* v_00_u03b1_2531_, lean_object* v_00_u03b2_2532_, lean_object* v_00_u03c3_2533_, lean_object* v_inst_2534_, lean_object* v_inst_2535_, lean_object* v_inst_2536_, lean_object* v_ext_2537_, lean_object* v_b_2538_, uint8_t v_kind_2539_){
_start:
{
lean_object* v___x_2540_; 
v___x_2540_ = l_Lean_ScopedEnvExtension_add___redArg(v_inst_2534_, v_inst_2535_, v_inst_2536_, v_ext_2537_, v_b_2538_, v_kind_2539_);
return v___x_2540_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___boxed(lean_object* v_m_2541_, lean_object* v_00_u03b1_2542_, lean_object* v_00_u03b2_2543_, lean_object* v_00_u03c3_2544_, lean_object* v_inst_2545_, lean_object* v_inst_2546_, lean_object* v_inst_2547_, lean_object* v_ext_2548_, lean_object* v_b_2549_, lean_object* v_kind_2550_){
_start:
{
uint8_t v_kind_boxed_2551_; lean_object* v_res_2552_; 
v_kind_boxed_2551_ = lean_unbox(v_kind_2550_);
v_res_2552_ = l_Lean_ScopedEnvExtension_add(v_m_2541_, v_00_u03b1_2542_, v_00_u03b2_2543_, v_00_u03c3_2544_, v_inst_2545_, v_inst_2546_, v_inst_2547_, v_ext_2548_, v_b_2549_, v_kind_boxed_2551_);
return v_res_2552_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_getState___redArg___closed__3(void){
_start:
{
lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; 
v___x_2556_ = ((lean_object*)(l_Lean_ScopedEnvExtension_getState___redArg___closed__2));
v___x_2557_ = lean_unsigned_to_nat(16u);
v___x_2558_ = lean_unsigned_to_nat(337u);
v___x_2559_ = ((lean_object*)(l_Lean_ScopedEnvExtension_getState___redArg___closed__1));
v___x_2560_ = ((lean_object*)(l_Lean_ScopedEnvExtension_getState___redArg___closed__0));
v___x_2561_ = l_mkPanicMessageWithDecl(v___x_2560_, v___x_2559_, v___x_2558_, v___x_2557_, v___x_2556_);
return v___x_2561_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___redArg(lean_object* v_inst_2562_, lean_object* v_ext_2563_, lean_object* v_env_2564_, lean_object* v_asyncMode_2565_, uint8_t v_genRecorded_2566_){
_start:
{
lean_object* v_ext_2567_; lean_object* v_toEnvExtension_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v_state_2572_; lean_object* v_stateStack_2573_; 
v_ext_2567_ = lean_ctor_get(v_ext_2563_, 1);
v_toEnvExtension_2568_ = lean_ctor_get(v_ext_2567_, 0);
v___x_2569_ = lean_box(0);
v___x_2570_ = lean_obj_once(&l_Lean_ScopedEnvExtension_popScope___redArg___closed__0, &l_Lean_ScopedEnvExtension_popScope___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0);
v___x_2571_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2570_, v_toEnvExtension_2568_, v_env_2564_, v_asyncMode_2565_, v___x_2569_, v_genRecorded_2566_);
v_state_2572_ = lean_ctor_get(v___x_2571_, 1);
lean_inc(v_state_2572_);
lean_dec(v___x_2571_);
v_stateStack_2573_ = lean_ctor_get(v_state_2572_, 0);
lean_inc(v_stateStack_2573_);
lean_dec(v_state_2572_);
if (lean_obj_tag(v_stateStack_2573_) == 1)
{
lean_object* v_head_2574_; lean_object* v_state_2575_; lean_object* v___x_2576_; 
v_head_2574_ = lean_ctor_get(v_stateStack_2573_, 0);
lean_inc(v_head_2574_);
lean_dec_ref_known(v_stateStack_2573_, 2);
v_state_2575_ = lean_ctor_get(v_head_2574_, 0);
lean_inc_ref(v_state_2575_);
lean_dec(v_head_2574_);
v___x_2576_ = lean_thunk_get_own(v_state_2575_);
lean_dec_ref(v_state_2575_);
return v___x_2576_;
}
else
{
lean_object* v___x_2577_; lean_object* v___x_2578_; 
lean_dec(v_stateStack_2573_);
v___x_2577_ = lean_obj_once(&l_Lean_ScopedEnvExtension_getState___redArg___closed__3, &l_Lean_ScopedEnvExtension_getState___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_getState___redArg___closed__3);
v___x_2578_ = l_panic___redArg(v_inst_2562_, v___x_2577_);
return v___x_2578_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___redArg___boxed(lean_object* v_inst_2579_, lean_object* v_ext_2580_, lean_object* v_env_2581_, lean_object* v_asyncMode_2582_, lean_object* v_genRecorded_2583_){
_start:
{
uint8_t v_genRecorded_boxed_2584_; lean_object* v_res_2585_; 
v_genRecorded_boxed_2584_ = lean_unbox(v_genRecorded_2583_);
v_res_2585_ = l_Lean_ScopedEnvExtension_getState___redArg(v_inst_2579_, v_ext_2580_, v_env_2581_, v_asyncMode_2582_, v_genRecorded_boxed_2584_);
lean_dec(v_asyncMode_2582_);
lean_dec_ref(v_env_2581_);
lean_dec_ref(v_ext_2580_);
lean_dec(v_inst_2579_);
return v_res_2585_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState(lean_object* v_00_u03c3_2586_, lean_object* v_00_u03b1_2587_, lean_object* v_00_u03b2_2588_, lean_object* v_inst_2589_, lean_object* v_ext_2590_, lean_object* v_env_2591_, lean_object* v_asyncMode_2592_, uint8_t v_genRecorded_2593_){
_start:
{
lean_object* v___x_2594_; 
v___x_2594_ = l_Lean_ScopedEnvExtension_getState___redArg(v_inst_2589_, v_ext_2590_, v_env_2591_, v_asyncMode_2592_, v_genRecorded_2593_);
return v___x_2594_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___boxed(lean_object* v_00_u03c3_2595_, lean_object* v_00_u03b1_2596_, lean_object* v_00_u03b2_2597_, lean_object* v_inst_2598_, lean_object* v_ext_2599_, lean_object* v_env_2600_, lean_object* v_asyncMode_2601_, lean_object* v_genRecorded_2602_){
_start:
{
uint8_t v_genRecorded_boxed_2603_; lean_object* v_res_2604_; 
v_genRecorded_boxed_2603_ = lean_unbox(v_genRecorded_2602_);
v_res_2604_ = l_Lean_ScopedEnvExtension_getState(v_00_u03c3_2595_, v_00_u03b1_2596_, v_00_u03b2_2597_, v_inst_2598_, v_ext_2599_, v_env_2600_, v_asyncMode_2601_, v_genRecorded_boxed_2603_);
lean_dec(v_asyncMode_2601_);
lean_dec_ref(v_env_2600_);
lean_dec_ref(v_ext_2599_);
lean_dec(v_inst_2598_);
return v_res_2604_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped___redArg___lam__0(lean_object* v___y_2605_, lean_object* v_tail_2606_, lean_object* v_s_2607_){
_start:
{
lean_object* v_scopedEntries_2608_; lean_object* v_newEntries_2609_; lean_object* v___x_2611_; uint8_t v_isShared_2612_; uint8_t v_isSharedCheck_2617_; 
v_scopedEntries_2608_ = lean_ctor_get(v_s_2607_, 1);
v_newEntries_2609_ = lean_ctor_get(v_s_2607_, 2);
v_isSharedCheck_2617_ = !lean_is_exclusive(v_s_2607_);
if (v_isSharedCheck_2617_ == 0)
{
lean_object* v_unused_2618_; 
v_unused_2618_ = lean_ctor_get(v_s_2607_, 0);
lean_dec(v_unused_2618_);
v___x_2611_ = v_s_2607_;
v_isShared_2612_ = v_isSharedCheck_2617_;
goto v_resetjp_2610_;
}
else
{
lean_inc(v_newEntries_2609_);
lean_inc(v_scopedEntries_2608_);
lean_dec(v_s_2607_);
v___x_2611_ = lean_box(0);
v_isShared_2612_ = v_isSharedCheck_2617_;
goto v_resetjp_2610_;
}
v_resetjp_2610_:
{
lean_object* v___x_2613_; lean_object* v___x_2615_; 
v___x_2613_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2613_, 0, v___y_2605_);
lean_ctor_set(v___x_2613_, 1, v_tail_2606_);
if (v_isShared_2612_ == 0)
{
lean_ctor_set(v___x_2611_, 0, v___x_2613_);
v___x_2615_ = v___x_2611_;
goto v_reusejp_2614_;
}
else
{
lean_object* v_reuseFailAlloc_2616_; 
v_reuseFailAlloc_2616_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2616_, 0, v___x_2613_);
lean_ctor_set(v_reuseFailAlloc_2616_, 1, v_scopedEntries_2608_);
lean_ctor_set(v_reuseFailAlloc_2616_, 2, v_newEntries_2609_);
v___x_2615_ = v_reuseFailAlloc_2616_;
goto v_reusejp_2614_;
}
v_reusejp_2614_:
{
return v___x_2615_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___lam__0(lean_object* v_descr_2619_, lean_object* v___x_2620_, lean_object* v_x_2621_){
_start:
{
lean_object* v_addEntry_2622_; lean_object* v___x_2623_; 
v_addEntry_2622_ = lean_ctor_get(v_descr_2619_, 4);
lean_inc(v_addEntry_2622_);
lean_dec_ref(v_descr_2619_);
v___x_2623_ = lean_apply_2(v_addEntry_2622_, v_x_2621_, v___x_2620_);
return v___x_2623_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(lean_object* v_ext_2624_, lean_object* v_as_2625_, size_t v_i_2626_, size_t v_stop_2627_, lean_object* v_b_2628_){
_start:
{
uint8_t v___x_2629_; 
v___x_2629_ = lean_usize_dec_eq(v_i_2626_, v_stop_2627_);
if (v___x_2629_ == 0)
{
lean_object* v_descr_2630_; lean_object* v___x_2631_; lean_object* v___f_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; size_t v___x_2635_; size_t v___x_2636_; 
v_descr_2630_ = lean_ctor_get(v_ext_2624_, 0);
v___x_2631_ = lean_array_uget_borrowed(v_as_2625_, v_i_2626_);
lean_inc_n(v___x_2631_, 2);
lean_inc_ref_n(v_descr_2630_, 2);
v___f_2632_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2632_, 0, v_descr_2630_);
lean_closure_set(v___f_2632_, 1, v___x_2631_);
v___x_2633_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_b_2628_, v___f_2632_);
v___x_2634_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_2630_, v___x_2633_, v___x_2631_);
v___x_2635_ = ((size_t)1ULL);
v___x_2636_ = lean_usize_add(v_i_2626_, v___x_2635_);
v_i_2626_ = v___x_2636_;
v_b_2628_ = v___x_2634_;
goto _start;
}
else
{
lean_dec_ref(v_ext_2624_);
return v_b_2628_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___boxed(lean_object* v_ext_2638_, lean_object* v_as_2639_, lean_object* v_i_2640_, lean_object* v_stop_2641_, lean_object* v_b_2642_){
_start:
{
size_t v_i_boxed_2643_; size_t v_stop_boxed_2644_; lean_object* v_res_2645_; 
v_i_boxed_2643_ = lean_unbox_usize(v_i_2640_);
lean_dec(v_i_2640_);
v_stop_boxed_2644_ = lean_unbox_usize(v_stop_2641_);
lean_dec(v_stop_2641_);
v_res_2645_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2638_, v_as_2639_, v_i_boxed_2643_, v_stop_boxed_2644_, v_b_2642_);
lean_dec_ref(v_as_2639_);
return v_res_2645_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(lean_object* v_ext_2646_, lean_object* v_x_2647_, lean_object* v_x_2648_){
_start:
{
if (lean_ptr_tag(v_x_2647_) == 0)
{
lean_object* v_cs_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; uint8_t v___x_2652_; 
v_cs_2649_ = lean_ctor_get(v_x_2647_, 0);
v___x_2650_ = lean_unsigned_to_nat(0u);
v___x_2651_ = lean_array_get_size(v_cs_2649_);
v___x_2652_ = lean_nat_dec_lt(v___x_2650_, v___x_2651_);
if (v___x_2652_ == 0)
{
lean_dec_ref(v_ext_2646_);
return v_x_2648_;
}
else
{
size_t v___x_2653_; size_t v___x_2654_; lean_object* v___x_2655_; 
v___x_2653_ = ((size_t)0ULL);
v___x_2654_ = lean_usize_of_nat(v___x_2651_);
v___x_2655_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_2646_, v_cs_2649_, v___x_2653_, v___x_2654_, v_x_2648_);
return v___x_2655_;
}
}
else
{
lean_object* v_vs_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; uint8_t v___x_2659_; 
v_vs_2656_ = lean_ctor_get(v_x_2647_, 0);
v___x_2657_ = lean_unsigned_to_nat(0u);
v___x_2658_ = lean_array_get_size(v_vs_2656_);
v___x_2659_ = lean_nat_dec_lt(v___x_2657_, v___x_2658_);
if (v___x_2659_ == 0)
{
lean_dec_ref(v_ext_2646_);
return v_x_2648_;
}
else
{
size_t v___x_2660_; size_t v___x_2661_; lean_object* v___x_2662_; 
v___x_2660_ = ((size_t)0ULL);
v___x_2661_ = lean_usize_of_nat(v___x_2658_);
v___x_2662_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2646_, v_vs_2656_, v___x_2660_, v___x_2661_, v_x_2648_);
return v___x_2662_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(lean_object* v_ext_2663_, lean_object* v_as_2664_, size_t v_i_2665_, size_t v_stop_2666_, lean_object* v_b_2667_){
_start:
{
uint8_t v___x_2668_; 
v___x_2668_ = lean_usize_dec_eq(v_i_2665_, v_stop_2666_);
if (v___x_2668_ == 0)
{
lean_object* v___x_2669_; lean_object* v___x_2670_; size_t v___x_2671_; size_t v___x_2672_; 
v___x_2669_ = lean_array_uget_borrowed(v_as_2664_, v_i_2665_);
lean_inc_ref(v_ext_2663_);
v___x_2670_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_2663_, v___x_2669_, v_b_2667_);
v___x_2671_ = ((size_t)1ULL);
v___x_2672_ = lean_usize_add(v_i_2665_, v___x_2671_);
v_i_2665_ = v___x_2672_;
v_b_2667_ = v___x_2670_;
goto _start;
}
else
{
lean_dec_ref(v_ext_2663_);
return v_b_2667_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg___boxed(lean_object* v_ext_2674_, lean_object* v_as_2675_, lean_object* v_i_2676_, lean_object* v_stop_2677_, lean_object* v_b_2678_){
_start:
{
size_t v_i_boxed_2679_; size_t v_stop_boxed_2680_; lean_object* v_res_2681_; 
v_i_boxed_2679_ = lean_unbox_usize(v_i_2676_);
lean_dec(v_i_2676_);
v_stop_boxed_2680_ = lean_unbox_usize(v_stop_2677_);
lean_dec(v_stop_2677_);
v_res_2681_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_2674_, v_as_2675_, v_i_boxed_2679_, v_stop_boxed_2680_, v_b_2678_);
lean_dec_ref(v_as_2675_);
return v_res_2681_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg___boxed(lean_object* v_ext_2682_, lean_object* v_x_2683_, lean_object* v_x_2684_){
_start:
{
lean_object* v_res_2685_; 
v_res_2685_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_2682_, v_x_2683_, v_x_2684_);
lean_dec_ref(v_x_2683_);
return v_res_2685_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_2686_; 
v___x_2686_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_2686_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(lean_object* v_ext_2687_, lean_object* v_x_2688_, size_t v_x_2689_, size_t v_x_2690_, lean_object* v_x_2691_){
_start:
{
if (lean_ptr_tag(v_x_2688_) == 0)
{
lean_object* v_cs_2692_; lean_object* v___x_2693_; size_t v___x_2694_; lean_object* v_j_2695_; lean_object* v___x_2696_; size_t v___x_2697_; size_t v___x_2698_; size_t v___x_2699_; size_t v___x_2700_; size_t v___x_2701_; size_t v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; uint8_t v___x_2707_; 
v_cs_2692_ = lean_ctor_get(v_x_2688_, 0);
v___x_2693_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0);
v___x_2694_ = lean_usize_shift_right(v_x_2689_, v_x_2690_);
v_j_2695_ = lean_usize_to_nat(v___x_2694_);
v___x_2696_ = lean_array_get_borrowed(v___x_2693_, v_cs_2692_, v_j_2695_);
v___x_2697_ = ((size_t)1ULL);
v___x_2698_ = lean_usize_shift_left(v___x_2697_, v_x_2690_);
v___x_2699_ = lean_usize_sub(v___x_2698_, v___x_2697_);
v___x_2700_ = lean_usize_land(v_x_2689_, v___x_2699_);
v___x_2701_ = ((size_t)5ULL);
v___x_2702_ = lean_usize_sub(v_x_2690_, v___x_2701_);
lean_inc_ref(v_ext_2687_);
v___x_2703_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_2687_, v___x_2696_, v___x_2700_, v___x_2702_, v_x_2691_);
v___x_2704_ = lean_unsigned_to_nat(1u);
v___x_2705_ = lean_nat_add(v_j_2695_, v___x_2704_);
lean_dec(v_j_2695_);
v___x_2706_ = lean_array_get_size(v_cs_2692_);
v___x_2707_ = lean_nat_dec_lt(v___x_2705_, v___x_2706_);
if (v___x_2707_ == 0)
{
lean_dec(v___x_2705_);
lean_dec_ref(v_ext_2687_);
return v___x_2703_;
}
else
{
size_t v___x_2708_; size_t v___x_2709_; lean_object* v___x_2710_; 
v___x_2708_ = lean_usize_of_nat(v___x_2705_);
lean_dec(v___x_2705_);
v___x_2709_ = lean_usize_of_nat(v___x_2706_);
v___x_2710_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_2687_, v_cs_2692_, v___x_2708_, v___x_2709_, v___x_2703_);
return v___x_2710_;
}
}
else
{
lean_object* v_vs_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; uint8_t v___x_2714_; 
v_vs_2711_ = lean_ctor_get(v_x_2688_, 0);
v___x_2712_ = lean_usize_to_nat(v_x_2689_);
v___x_2713_ = lean_array_get_size(v_vs_2711_);
v___x_2714_ = lean_nat_dec_lt(v___x_2712_, v___x_2713_);
if (v___x_2714_ == 0)
{
lean_dec(v___x_2712_);
lean_dec_ref(v_ext_2687_);
return v_x_2691_;
}
else
{
size_t v___x_2715_; size_t v___x_2716_; lean_object* v___x_2717_; 
v___x_2715_ = lean_usize_of_nat(v___x_2712_);
lean_dec(v___x_2712_);
v___x_2716_ = lean_usize_of_nat(v___x_2713_);
v___x_2717_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2687_, v_vs_2711_, v___x_2715_, v___x_2716_, v_x_2691_);
return v___x_2717_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___boxed(lean_object* v_ext_2718_, lean_object* v_x_2719_, lean_object* v_x_2720_, lean_object* v_x_2721_, lean_object* v_x_2722_){
_start:
{
size_t v_x_1659__boxed_2723_; size_t v_x_1660__boxed_2724_; lean_object* v_res_2725_; 
v_x_1659__boxed_2723_ = lean_unbox_usize(v_x_2720_);
lean_dec(v_x_2720_);
v_x_1660__boxed_2724_ = lean_unbox_usize(v_x_2721_);
lean_dec(v_x_2721_);
v_res_2725_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_2718_, v_x_2719_, v_x_1659__boxed_2723_, v_x_1660__boxed_2724_, v_x_2722_);
lean_dec_ref(v_x_2719_);
return v_res_2725_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(lean_object* v_ext_2726_, lean_object* v_t_2727_, lean_object* v_init_2728_, lean_object* v_start_2729_){
_start:
{
lean_object* v___x_2730_; uint8_t v___x_2731_; 
v___x_2730_ = lean_unsigned_to_nat(0u);
v___x_2731_ = lean_nat_dec_eq(v_start_2729_, v___x_2730_);
if (v___x_2731_ == 0)
{
lean_object* v_root_2732_; lean_object* v_tail_2733_; size_t v_shift_2734_; lean_object* v_tailOff_2735_; uint8_t v___x_2736_; 
v_root_2732_ = lean_ctor_get(v_t_2727_, 0);
v_tail_2733_ = lean_ctor_get(v_t_2727_, 1);
v_shift_2734_ = lean_ctor_get_usize(v_t_2727_, 4);
v_tailOff_2735_ = lean_ctor_get(v_t_2727_, 3);
v___x_2736_ = lean_nat_dec_le(v_tailOff_2735_, v_start_2729_);
if (v___x_2736_ == 0)
{
size_t v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; uint8_t v___x_2740_; 
v___x_2737_ = lean_usize_of_nat(v_start_2729_);
lean_inc_ref(v_ext_2726_);
v___x_2738_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_2726_, v_root_2732_, v___x_2737_, v_shift_2734_, v_init_2728_);
v___x_2739_ = lean_array_get_size(v_tail_2733_);
v___x_2740_ = lean_nat_dec_lt(v___x_2730_, v___x_2739_);
if (v___x_2740_ == 0)
{
lean_dec_ref(v_ext_2726_);
return v___x_2738_;
}
else
{
size_t v___x_2741_; size_t v___x_2742_; lean_object* v___x_2743_; 
v___x_2741_ = ((size_t)0ULL);
v___x_2742_ = lean_usize_of_nat(v___x_2739_);
v___x_2743_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2726_, v_tail_2733_, v___x_2741_, v___x_2742_, v___x_2738_);
return v___x_2743_;
}
}
else
{
lean_object* v___x_2744_; lean_object* v___x_2745_; uint8_t v___x_2746_; 
v___x_2744_ = lean_nat_sub(v_start_2729_, v_tailOff_2735_);
v___x_2745_ = lean_array_get_size(v_tail_2733_);
v___x_2746_ = lean_nat_dec_lt(v___x_2744_, v___x_2745_);
if (v___x_2746_ == 0)
{
lean_dec(v___x_2744_);
lean_dec_ref(v_ext_2726_);
return v_init_2728_;
}
else
{
size_t v___x_2747_; size_t v___x_2748_; lean_object* v___x_2749_; 
v___x_2747_ = lean_usize_of_nat(v___x_2744_);
lean_dec(v___x_2744_);
v___x_2748_ = lean_usize_of_nat(v___x_2745_);
v___x_2749_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2726_, v_tail_2733_, v___x_2747_, v___x_2748_, v_init_2728_);
return v___x_2749_;
}
}
}
else
{
lean_object* v_root_2750_; lean_object* v_tail_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; uint8_t v___x_2754_; 
v_root_2750_ = lean_ctor_get(v_t_2727_, 0);
v_tail_2751_ = lean_ctor_get(v_t_2727_, 1);
lean_inc_ref(v_ext_2726_);
v___x_2752_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_2726_, v_root_2750_, v_init_2728_);
v___x_2753_ = lean_array_get_size(v_tail_2751_);
v___x_2754_ = lean_nat_dec_lt(v___x_2730_, v___x_2753_);
if (v___x_2754_ == 0)
{
lean_dec_ref(v_ext_2726_);
return v___x_2752_;
}
else
{
size_t v___x_2755_; size_t v___x_2756_; lean_object* v___x_2757_; 
v___x_2755_ = ((size_t)0ULL);
v___x_2756_ = lean_usize_of_nat(v___x_2753_);
v___x_2757_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2726_, v_tail_2751_, v___x_2755_, v___x_2756_, v___x_2752_);
return v___x_2757_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg___boxed(lean_object* v_ext_2758_, lean_object* v_t_2759_, lean_object* v_init_2760_, lean_object* v_start_2761_){
_start:
{
lean_object* v_res_2762_; 
v_res_2762_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(v_ext_2758_, v_t_2759_, v_init_2760_, v_start_2761_);
lean_dec(v_start_2761_);
lean_dec_ref(v_t_2759_);
return v_res_2762_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(lean_object* v_val_2763_, lean_object* v_as_2764_, size_t v_i_2765_, size_t v_stop_2766_, lean_object* v_b_2767_){
_start:
{
uint8_t v___x_2768_; 
v___x_2768_ = lean_usize_dec_eq(v_i_2765_, v_stop_2766_);
if (v___x_2768_ == 0)
{
lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; size_t v___x_2772_; size_t v___x_2773_; 
v___x_2769_ = lean_array_uget_borrowed(v_as_2764_, v_i_2765_);
lean_inc_ref(v_val_2763_);
lean_inc(v___x_2769_);
v___x_2770_ = lean_apply_1(v_val_2763_, v___x_2769_);
v___x_2771_ = lean_array_push(v_b_2767_, v___x_2770_);
v___x_2772_ = ((size_t)1ULL);
v___x_2773_ = lean_usize_add(v_i_2765_, v___x_2772_);
v_i_2765_ = v___x_2773_;
v_b_2767_ = v___x_2771_;
goto _start;
}
else
{
lean_dec_ref(v_val_2763_);
return v_b_2767_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg___boxed(lean_object* v_val_2775_, lean_object* v_as_2776_, lean_object* v_i_2777_, lean_object* v_stop_2778_, lean_object* v_b_2779_){
_start:
{
size_t v_i_boxed_2780_; size_t v_stop_boxed_2781_; lean_object* v_res_2782_; 
v_i_boxed_2780_ = lean_unbox_usize(v_i_2777_);
lean_dec(v_i_2777_);
v_stop_boxed_2781_ = lean_unbox_usize(v_stop_2778_);
lean_dec(v_stop_2778_);
v_res_2782_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2775_, v_as_2776_, v_i_boxed_2780_, v_stop_boxed_2781_, v_b_2779_);
lean_dec_ref(v_as_2776_);
return v_res_2782_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(lean_object* v_val_2783_, lean_object* v_x_2784_, lean_object* v_x_2785_){
_start:
{
if (lean_ptr_tag(v_x_2784_) == 0)
{
lean_object* v_cs_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; uint8_t v___x_2789_; 
v_cs_2786_ = lean_ctor_get(v_x_2784_, 0);
v___x_2787_ = lean_unsigned_to_nat(0u);
v___x_2788_ = lean_array_get_size(v_cs_2786_);
v___x_2789_ = lean_nat_dec_lt(v___x_2787_, v___x_2788_);
if (v___x_2789_ == 0)
{
lean_dec_ref(v_val_2783_);
return v_x_2785_;
}
else
{
size_t v___x_2790_; size_t v___x_2791_; lean_object* v___x_2792_; 
v___x_2790_ = ((size_t)0ULL);
v___x_2791_ = lean_usize_of_nat(v___x_2788_);
v___x_2792_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_2783_, v_cs_2786_, v___x_2790_, v___x_2791_, v_x_2785_);
return v___x_2792_;
}
}
else
{
lean_object* v_vs_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; uint8_t v___x_2796_; 
v_vs_2793_ = lean_ctor_get(v_x_2784_, 0);
v___x_2794_ = lean_unsigned_to_nat(0u);
v___x_2795_ = lean_array_get_size(v_vs_2793_);
v___x_2796_ = lean_nat_dec_lt(v___x_2794_, v___x_2795_);
if (v___x_2796_ == 0)
{
lean_dec_ref(v_val_2783_);
return v_x_2785_;
}
else
{
size_t v___x_2797_; size_t v___x_2798_; lean_object* v___x_2799_; 
v___x_2797_ = ((size_t)0ULL);
v___x_2798_ = lean_usize_of_nat(v___x_2795_);
v___x_2799_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2783_, v_vs_2793_, v___x_2797_, v___x_2798_, v_x_2785_);
return v___x_2799_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(lean_object* v_val_2800_, lean_object* v_as_2801_, size_t v_i_2802_, size_t v_stop_2803_, lean_object* v_b_2804_){
_start:
{
uint8_t v___x_2805_; 
v___x_2805_ = lean_usize_dec_eq(v_i_2802_, v_stop_2803_);
if (v___x_2805_ == 0)
{
lean_object* v___x_2806_; lean_object* v___x_2807_; size_t v___x_2808_; size_t v___x_2809_; 
v___x_2806_ = lean_array_uget_borrowed(v_as_2801_, v_i_2802_);
lean_inc_ref(v_val_2800_);
v___x_2807_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_2800_, v___x_2806_, v_b_2804_);
v___x_2808_ = ((size_t)1ULL);
v___x_2809_ = lean_usize_add(v_i_2802_, v___x_2808_);
v_i_2802_ = v___x_2809_;
v_b_2804_ = v___x_2807_;
goto _start;
}
else
{
lean_dec_ref(v_val_2800_);
return v_b_2804_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_val_2811_, lean_object* v_as_2812_, lean_object* v_i_2813_, lean_object* v_stop_2814_, lean_object* v_b_2815_){
_start:
{
size_t v_i_boxed_2816_; size_t v_stop_boxed_2817_; lean_object* v_res_2818_; 
v_i_boxed_2816_ = lean_unbox_usize(v_i_2813_);
lean_dec(v_i_2813_);
v_stop_boxed_2817_ = lean_unbox_usize(v_stop_2814_);
lean_dec(v_stop_2814_);
v_res_2818_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_2811_, v_as_2812_, v_i_boxed_2816_, v_stop_boxed_2817_, v_b_2815_);
lean_dec_ref(v_as_2812_);
return v_res_2818_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg___boxed(lean_object* v_val_2819_, lean_object* v_x_2820_, lean_object* v_x_2821_){
_start:
{
lean_object* v_res_2822_; 
v_res_2822_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_2819_, v_x_2820_, v_x_2821_);
lean_dec_ref(v_x_2820_);
return v_res_2822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(lean_object* v_val_2823_, lean_object* v_x_2824_, size_t v_x_2825_, size_t v_x_2826_, lean_object* v_x_2827_){
_start:
{
if (lean_ptr_tag(v_x_2824_) == 0)
{
lean_object* v_cs_2828_; lean_object* v___x_2829_; size_t v___x_2830_; lean_object* v_j_2831_; lean_object* v___x_2832_; size_t v___x_2833_; size_t v___x_2834_; size_t v___x_2835_; size_t v___x_2836_; size_t v___x_2837_; size_t v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; uint8_t v___x_2843_; 
v_cs_2828_ = lean_ctor_get(v_x_2824_, 0);
v___x_2829_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0);
v___x_2830_ = lean_usize_shift_right(v_x_2825_, v_x_2826_);
v_j_2831_ = lean_usize_to_nat(v___x_2830_);
v___x_2832_ = lean_array_get_borrowed(v___x_2829_, v_cs_2828_, v_j_2831_);
v___x_2833_ = ((size_t)1ULL);
v___x_2834_ = lean_usize_shift_left(v___x_2833_, v_x_2826_);
v___x_2835_ = lean_usize_sub(v___x_2834_, v___x_2833_);
v___x_2836_ = lean_usize_land(v_x_2825_, v___x_2835_);
v___x_2837_ = ((size_t)5ULL);
v___x_2838_ = lean_usize_sub(v_x_2826_, v___x_2837_);
lean_inc_ref(v_val_2823_);
v___x_2839_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2823_, v___x_2832_, v___x_2836_, v___x_2838_, v_x_2827_);
v___x_2840_ = lean_unsigned_to_nat(1u);
v___x_2841_ = lean_nat_add(v_j_2831_, v___x_2840_);
lean_dec(v_j_2831_);
v___x_2842_ = lean_array_get_size(v_cs_2828_);
v___x_2843_ = lean_nat_dec_lt(v___x_2841_, v___x_2842_);
if (v___x_2843_ == 0)
{
lean_dec(v___x_2841_);
lean_dec_ref(v_val_2823_);
return v___x_2839_;
}
else
{
size_t v___x_2844_; size_t v___x_2845_; lean_object* v___x_2846_; 
v___x_2844_ = lean_usize_of_nat(v___x_2841_);
lean_dec(v___x_2841_);
v___x_2845_ = lean_usize_of_nat(v___x_2842_);
v___x_2846_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_2823_, v_cs_2828_, v___x_2844_, v___x_2845_, v___x_2839_);
return v___x_2846_;
}
}
else
{
lean_object* v_vs_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; uint8_t v___x_2850_; 
v_vs_2847_ = lean_ctor_get(v_x_2824_, 0);
v___x_2848_ = lean_usize_to_nat(v_x_2825_);
v___x_2849_ = lean_array_get_size(v_vs_2847_);
v___x_2850_ = lean_nat_dec_lt(v___x_2848_, v___x_2849_);
if (v___x_2850_ == 0)
{
lean_dec(v___x_2848_);
lean_dec_ref(v_val_2823_);
return v_x_2827_;
}
else
{
size_t v___x_2851_; size_t v___x_2852_; lean_object* v___x_2853_; 
v___x_2851_ = lean_usize_of_nat(v___x_2848_);
lean_dec(v___x_2848_);
v___x_2852_ = lean_usize_of_nat(v___x_2849_);
v___x_2853_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2823_, v_vs_2847_, v___x_2851_, v___x_2852_, v_x_2827_);
return v___x_2853_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg___boxed(lean_object* v_val_2854_, lean_object* v_x_2855_, lean_object* v_x_2856_, lean_object* v_x_2857_, lean_object* v_x_2858_){
_start:
{
size_t v_x_1837__boxed_2859_; size_t v_x_1838__boxed_2860_; lean_object* v_res_2861_; 
v_x_1837__boxed_2859_ = lean_unbox_usize(v_x_2856_);
lean_dec(v_x_2856_);
v_x_1838__boxed_2860_ = lean_unbox_usize(v_x_2857_);
lean_dec(v_x_2857_);
v_res_2861_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2854_, v_x_2855_, v_x_1837__boxed_2859_, v_x_1838__boxed_2860_, v_x_2858_);
lean_dec_ref(v_x_2855_);
return v_res_2861_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(lean_object* v_val_2862_, lean_object* v_t_2863_, lean_object* v_init_2864_, lean_object* v_start_2865_){
_start:
{
lean_object* v___x_2866_; uint8_t v___x_2867_; 
v___x_2866_ = lean_unsigned_to_nat(0u);
v___x_2867_ = lean_nat_dec_eq(v_start_2865_, v___x_2866_);
if (v___x_2867_ == 0)
{
lean_object* v_root_2868_; lean_object* v_tail_2869_; size_t v_shift_2870_; lean_object* v_tailOff_2871_; uint8_t v___x_2872_; 
v_root_2868_ = lean_ctor_get(v_t_2863_, 0);
v_tail_2869_ = lean_ctor_get(v_t_2863_, 1);
v_shift_2870_ = lean_ctor_get_usize(v_t_2863_, 4);
v_tailOff_2871_ = lean_ctor_get(v_t_2863_, 3);
v___x_2872_ = lean_nat_dec_le(v_tailOff_2871_, v_start_2865_);
if (v___x_2872_ == 0)
{
size_t v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; uint8_t v___x_2876_; 
v___x_2873_ = lean_usize_of_nat(v_start_2865_);
lean_inc_ref(v_val_2862_);
v___x_2874_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2862_, v_root_2868_, v___x_2873_, v_shift_2870_, v_init_2864_);
v___x_2875_ = lean_array_get_size(v_tail_2869_);
v___x_2876_ = lean_nat_dec_lt(v___x_2866_, v___x_2875_);
if (v___x_2876_ == 0)
{
lean_dec_ref(v_val_2862_);
return v___x_2874_;
}
else
{
size_t v___x_2877_; size_t v___x_2878_; lean_object* v___x_2879_; 
v___x_2877_ = ((size_t)0ULL);
v___x_2878_ = lean_usize_of_nat(v___x_2875_);
v___x_2879_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2862_, v_tail_2869_, v___x_2877_, v___x_2878_, v___x_2874_);
return v___x_2879_;
}
}
else
{
lean_object* v___x_2880_; lean_object* v___x_2881_; uint8_t v___x_2882_; 
v___x_2880_ = lean_nat_sub(v_start_2865_, v_tailOff_2871_);
v___x_2881_ = lean_array_get_size(v_tail_2869_);
v___x_2882_ = lean_nat_dec_lt(v___x_2880_, v___x_2881_);
if (v___x_2882_ == 0)
{
lean_dec(v___x_2880_);
lean_dec_ref(v_val_2862_);
return v_init_2864_;
}
else
{
size_t v___x_2883_; size_t v___x_2884_; lean_object* v___x_2885_; 
v___x_2883_ = lean_usize_of_nat(v___x_2880_);
lean_dec(v___x_2880_);
v___x_2884_ = lean_usize_of_nat(v___x_2881_);
v___x_2885_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2862_, v_tail_2869_, v___x_2883_, v___x_2884_, v_init_2864_);
return v___x_2885_;
}
}
}
else
{
lean_object* v_root_2886_; lean_object* v_tail_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; uint8_t v___x_2890_; 
v_root_2886_ = lean_ctor_get(v_t_2863_, 0);
v_tail_2887_ = lean_ctor_get(v_t_2863_, 1);
lean_inc_ref(v_val_2862_);
v___x_2888_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_2862_, v_root_2886_, v_init_2864_);
v___x_2889_ = lean_array_get_size(v_tail_2887_);
v___x_2890_ = lean_nat_dec_lt(v___x_2866_, v___x_2889_);
if (v___x_2890_ == 0)
{
lean_dec_ref(v_val_2862_);
return v___x_2888_;
}
else
{
size_t v___x_2891_; size_t v___x_2892_; lean_object* v___x_2893_; 
v___x_2891_ = ((size_t)0ULL);
v___x_2892_ = lean_usize_of_nat(v___x_2889_);
v___x_2893_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2862_, v_tail_2887_, v___x_2891_, v___x_2892_, v___x_2888_);
return v___x_2893_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg___boxed(lean_object* v_val_2894_, lean_object* v_t_2895_, lean_object* v_init_2896_, lean_object* v_start_2897_){
_start:
{
lean_object* v_res_2898_; 
v_res_2898_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(v_val_2894_, v_t_2895_, v_init_2896_, v_start_2897_);
lean_dec(v_start_2897_);
lean_dec_ref(v_t_2895_);
return v_res_2898_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped___redArg(lean_object* v_ext_2899_, lean_object* v_env_2900_, lean_object* v_namespaceName_2901_){
_start:
{
lean_object* v_ext_2902_; lean_object* v_descr_2903_; lean_object* v_toEnvExtension_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; uint8_t v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v_state_2910_; lean_object* v_stateStack_2911_; 
v_ext_2902_ = lean_ctor_get(v_ext_2899_, 1);
v_descr_2903_ = lean_ctor_get(v_ext_2899_, 0);
v_toEnvExtension_2904_ = lean_ctor_get(v_ext_2902_, 0);
v___x_2905_ = lean_box(1);
v___x_2906_ = lean_box(0);
v___x_2907_ = 0;
v___x_2908_ = lean_obj_once(&l_Lean_ScopedEnvExtension_popScope___redArg___closed__0, &l_Lean_ScopedEnvExtension_popScope___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0);
v___x_2909_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2908_, v_toEnvExtension_2904_, v_env_2900_, v___x_2905_, v___x_2906_, v___x_2907_);
v_state_2910_ = lean_ctor_get(v___x_2909_, 1);
lean_inc(v_state_2910_);
lean_dec(v___x_2909_);
v_stateStack_2911_ = lean_ctor_get(v_state_2910_, 0);
lean_inc(v_stateStack_2911_);
if (lean_obj_tag(v_stateStack_2911_) == 1)
{
lean_object* v_head_2912_; lean_object* v_scopedEntries_2913_; lean_object* v_tail_2914_; lean_object* v_state_2915_; lean_object* v_activeScopes_2916_; uint8_t v_delimitsLocal_2917_; uint8_t v_scopeChanged_2918_; lean_object* v_scopeChangedDecls_2919_; lean_object* v___x_2921_; uint8_t v_isShared_2922_; uint8_t v_isSharedCheck_2954_; 
v_head_2912_ = lean_ctor_get(v_stateStack_2911_, 0);
lean_inc(v_head_2912_);
v_scopedEntries_2913_ = lean_ctor_get(v_state_2910_, 1);
lean_inc_ref(v_scopedEntries_2913_);
lean_dec(v_state_2910_);
v_tail_2914_ = lean_ctor_get(v_stateStack_2911_, 1);
lean_inc(v_tail_2914_);
lean_dec_ref_known(v_stateStack_2911_, 2);
v_state_2915_ = lean_ctor_get(v_head_2912_, 0);
v_activeScopes_2916_ = lean_ctor_get(v_head_2912_, 1);
v_delimitsLocal_2917_ = lean_ctor_get_uint8(v_head_2912_, sizeof(void*)*3);
v_scopeChanged_2918_ = lean_ctor_get_uint8(v_head_2912_, sizeof(void*)*3 + 1);
v_scopeChangedDecls_2919_ = lean_ctor_get(v_head_2912_, 2);
v_isSharedCheck_2954_ = !lean_is_exclusive(v_head_2912_);
if (v_isSharedCheck_2954_ == 0)
{
v___x_2921_ = v_head_2912_;
v_isShared_2922_ = v_isSharedCheck_2954_;
goto v_resetjp_2920_;
}
else
{
lean_inc(v_scopeChangedDecls_2919_);
lean_inc(v_activeScopes_2916_);
lean_inc(v_state_2915_);
lean_dec(v_head_2912_);
v___x_2921_ = lean_box(0);
v_isShared_2922_ = v_isSharedCheck_2954_;
goto v_resetjp_2920_;
}
v_resetjp_2920_:
{
uint8_t v___x_2923_; 
v___x_2923_ = l_Lean_NameSet_contains(v_activeScopes_2916_, v_namespaceName_2901_);
if (v___x_2923_ == 0)
{
lean_object* v_activeScopes_2924_; lean_object* v_bs_x3f_2925_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2933_; lean_object* v___y_2936_; 
lean_inc(v_namespaceName_2901_);
v_activeScopes_2924_ = l_Lean_NameSet_insert(v_activeScopes_2916_, v_namespaceName_2901_);
v_bs_x3f_2925_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_scopedEntries_2913_, v_namespaceName_2901_);
lean_dec(v_namespaceName_2901_);
lean_dec_ref(v_scopedEntries_2913_);
if (lean_obj_tag(v_bs_x3f_2925_) == 1)
{
lean_object* v_val_2944_; uint8_t v___x_2945_; lean_object* v___x_2947_; 
v_val_2944_ = lean_ctor_get(v_bs_x3f_2925_, 0);
v___x_2945_ = 1;
if (v_isShared_2922_ == 0)
{
lean_ctor_set(v___x_2921_, 1, v_activeScopes_2924_);
v___x_2947_ = v___x_2921_;
goto v_reusejp_2946_;
}
else
{
lean_object* v_reuseFailAlloc_2950_; 
v_reuseFailAlloc_2950_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2950_, 0, v_state_2915_);
lean_ctor_set(v_reuseFailAlloc_2950_, 1, v_activeScopes_2924_);
lean_ctor_set(v_reuseFailAlloc_2950_, 2, v_scopeChangedDecls_2919_);
lean_ctor_set_uint8(v_reuseFailAlloc_2950_, sizeof(void*)*3 + 1, v_scopeChanged_2918_);
v___x_2947_ = v_reuseFailAlloc_2950_;
goto v_reusejp_2946_;
}
v_reusejp_2946_:
{
lean_object* v___x_2948_; lean_object* v___x_2949_; 
lean_ctor_set_uint8(v___x_2947_, sizeof(void*)*3, v___x_2945_);
v___x_2948_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_ext_2899_);
v___x_2949_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(v_ext_2899_, v_val_2944_, v___x_2947_, v___x_2948_);
v___y_2936_ = v___x_2949_;
goto v___jp_2935_;
}
}
else
{
lean_object* v___x_2952_; 
if (v_isShared_2922_ == 0)
{
lean_ctor_set(v___x_2921_, 1, v_activeScopes_2924_);
v___x_2952_ = v___x_2921_;
goto v_reusejp_2951_;
}
else
{
lean_object* v_reuseFailAlloc_2953_; 
v_reuseFailAlloc_2953_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2953_, 0, v_state_2915_);
lean_ctor_set(v_reuseFailAlloc_2953_, 1, v_activeScopes_2924_);
lean_ctor_set(v_reuseFailAlloc_2953_, 2, v_scopeChangedDecls_2919_);
lean_ctor_set_uint8(v_reuseFailAlloc_2953_, sizeof(void*)*3, v_delimitsLocal_2917_);
lean_ctor_set_uint8(v_reuseFailAlloc_2953_, sizeof(void*)*3 + 1, v_scopeChanged_2918_);
v___x_2952_ = v_reuseFailAlloc_2953_;
goto v_reusejp_2951_;
}
v_reusejp_2951_:
{
v___y_2936_ = v___x_2952_;
goto v___jp_2935_;
}
}
v___jp_2926_:
{
if (!lean_is_scalar(v_bs_x3f_2925_))
{
uint8_t v___x_2930_; lean_object* v___x_2931_; 
lean_dec_ref_known(v_bs_x3f_2925_, 1);
v___x_2930_ = 1;
v___x_2931_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2899_, v_env_2900_, v___x_2930_, v___y_2927_, v___y_2928_);
lean_dec_ref(v___y_2928_);
return v___x_2931_;
}
else
{
lean_object* v___x_2929_; 
v___x_2929_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2899_, v_env_2900_, v___x_2923_, v___y_2927_, v___y_2928_);
lean_dec_ref(v___y_2928_);
return v___x_2929_;
}
}
v___jp_2932_:
{
lean_object* v___x_2934_; 
v___x_2934_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___y_2927_ = v___y_2933_;
v___y_2928_ = v___x_2934_;
goto v___jp_2926_;
}
v___jp_2935_:
{
lean_object* v___f_2937_; 
v___f_2937_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_activateScoped___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2937_, 0, v___y_2936_);
lean_closure_set(v___f_2937_, 1, v_tail_2914_);
if (lean_obj_tag(v_bs_x3f_2925_) == 1)
{
lean_object* v_entryDecl_x3f_2938_; 
v_entryDecl_x3f_2938_ = lean_ctor_get(v_descr_2903_, 8);
if (lean_obj_tag(v_entryDecl_x3f_2938_) == 1)
{
lean_object* v_val_2939_; lean_object* v_val_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; 
v_val_2939_ = lean_ctor_get(v_bs_x3f_2925_, 0);
v_val_2940_ = lean_ctor_get(v_entryDecl_x3f_2938_, 0);
v___x_2941_ = lean_unsigned_to_nat(0u);
v___x_2942_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
lean_inc(v_val_2940_);
v___x_2943_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(v_val_2940_, v_val_2939_, v___x_2942_, v___x_2941_);
v___y_2927_ = v___f_2937_;
v___y_2928_ = v___x_2943_;
goto v___jp_2926_;
}
else
{
v___y_2933_ = v___f_2937_;
goto v___jp_2932_;
}
}
else
{
v___y_2933_ = v___f_2937_;
goto v___jp_2932_;
}
}
}
else
{
lean_del_object(v___x_2921_);
lean_dec_ref(v_scopeChangedDecls_2919_);
lean_dec(v_activeScopes_2916_);
lean_dec_ref(v_state_2915_);
lean_dec(v_tail_2914_);
lean_dec_ref(v_scopedEntries_2913_);
lean_dec(v_namespaceName_2901_);
lean_dec_ref(v_ext_2899_);
return v_env_2900_;
}
}
}
else
{
lean_dec(v_stateStack_2911_);
lean_dec(v_state_2910_);
lean_dec(v_namespaceName_2901_);
lean_dec_ref(v_ext_2899_);
return v_env_2900_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped(lean_object* v_00_u03b1_2955_, lean_object* v_00_u03b2_2956_, lean_object* v_00_u03c3_2957_, lean_object* v_ext_2958_, lean_object* v_env_2959_, lean_object* v_namespaceName_2960_){
_start:
{
lean_object* v___x_2961_; 
v___x_2961_ = l_Lean_ScopedEnvExtension_activateScoped___redArg(v_ext_2958_, v_env_2959_, v_namespaceName_2960_);
return v___x_2961_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0(lean_object* v_00_u03b2_2962_, lean_object* v_val_2963_, lean_object* v_t_2964_, lean_object* v_init_2965_, lean_object* v_start_2966_){
_start:
{
lean_object* v___x_2967_; 
v___x_2967_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(v_val_2963_, v_t_2964_, v_init_2965_, v_start_2966_);
return v___x_2967_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___boxed(lean_object* v_00_u03b2_2968_, lean_object* v_val_2969_, lean_object* v_t_2970_, lean_object* v_init_2971_, lean_object* v_start_2972_){
_start:
{
lean_object* v_res_2973_; 
v_res_2973_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0(v_00_u03b2_2968_, v_val_2969_, v_t_2970_, v_init_2971_, v_start_2972_);
lean_dec(v_start_2972_);
lean_dec_ref(v_t_2970_);
return v_res_2973_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1(lean_object* v_00_u03b2_2974_, lean_object* v_00_u03c3_2975_, lean_object* v_00_u03b1_2976_, lean_object* v_ext_2977_, lean_object* v_t_2978_, lean_object* v_init_2979_, lean_object* v_start_2980_){
_start:
{
lean_object* v___x_2981_; 
v___x_2981_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(v_ext_2977_, v_t_2978_, v_init_2979_, v_start_2980_);
return v___x_2981_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___boxed(lean_object* v_00_u03b2_2982_, lean_object* v_00_u03c3_2983_, lean_object* v_00_u03b1_2984_, lean_object* v_ext_2985_, lean_object* v_t_2986_, lean_object* v_init_2987_, lean_object* v_start_2988_){
_start:
{
lean_object* v_res_2989_; 
v_res_2989_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1(v_00_u03b2_2982_, v_00_u03c3_2983_, v_00_u03b1_2984_, v_ext_2985_, v_t_2986_, v_init_2987_, v_start_2988_);
lean_dec(v_start_2988_);
lean_dec_ref(v_t_2986_);
return v_res_2989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0(lean_object* v_00_u03b2_2990_, lean_object* v_val_2991_, lean_object* v_x_2992_, size_t v_x_2993_, size_t v_x_2994_, lean_object* v_x_2995_){
_start:
{
lean_object* v___x_2996_; 
v___x_2996_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2991_, v_x_2992_, v_x_2993_, v_x_2994_, v_x_2995_);
return v___x_2996_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2997_, lean_object* v_val_2998_, lean_object* v_x_2999_, lean_object* v_x_3000_, lean_object* v_x_3001_, lean_object* v_x_3002_){
_start:
{
size_t v_x_2046__boxed_3003_; size_t v_x_2047__boxed_3004_; lean_object* v_res_3005_; 
v_x_2046__boxed_3003_ = lean_unbox_usize(v_x_3000_);
lean_dec(v_x_3000_);
v_x_2047__boxed_3004_ = lean_unbox_usize(v_x_3001_);
lean_dec(v_x_3001_);
v_res_3005_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0(v_00_u03b2_2997_, v_val_2998_, v_x_2999_, v_x_2046__boxed_3003_, v_x_2047__boxed_3004_, v_x_3002_);
lean_dec_ref(v_x_2999_);
return v_res_3005_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1(lean_object* v_00_u03b2_3006_, lean_object* v_val_3007_, lean_object* v_as_3008_, size_t v_i_3009_, size_t v_stop_3010_, lean_object* v_b_3011_){
_start:
{
lean_object* v___x_3012_; 
v___x_3012_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_3007_, v_as_3008_, v_i_3009_, v_stop_3010_, v_b_3011_);
return v___x_3012_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3013_, lean_object* v_val_3014_, lean_object* v_as_3015_, lean_object* v_i_3016_, lean_object* v_stop_3017_, lean_object* v_b_3018_){
_start:
{
size_t v_i_boxed_3019_; size_t v_stop_boxed_3020_; lean_object* v_res_3021_; 
v_i_boxed_3019_ = lean_unbox_usize(v_i_3016_);
lean_dec(v_i_3016_);
v_stop_boxed_3020_ = lean_unbox_usize(v_stop_3017_);
lean_dec(v_stop_3017_);
v_res_3021_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1(v_00_u03b2_3013_, v_val_3014_, v_as_3015_, v_i_boxed_3019_, v_stop_boxed_3020_, v_b_3018_);
lean_dec_ref(v_as_3015_);
return v_res_3021_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2(lean_object* v_00_u03b2_3022_, lean_object* v_val_3023_, lean_object* v_x_3024_, lean_object* v_x_3025_){
_start:
{
lean_object* v___x_3026_; 
v___x_3026_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_3023_, v_x_3024_, v_x_3025_);
return v___x_3026_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___boxed(lean_object* v_00_u03b2_3027_, lean_object* v_val_3028_, lean_object* v_x_3029_, lean_object* v_x_3030_){
_start:
{
lean_object* v_res_3031_; 
v_res_3031_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2(v_00_u03b2_3027_, v_val_3028_, v_x_3029_, v_x_3030_);
lean_dec_ref(v_x_3029_);
return v_res_3031_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4(lean_object* v_00_u03b2_3032_, lean_object* v_00_u03c3_3033_, lean_object* v_00_u03b1_3034_, lean_object* v_ext_3035_, lean_object* v_x_3036_, size_t v_x_3037_, size_t v_x_3038_, lean_object* v_x_3039_){
_start:
{
lean_object* v___x_3040_; 
v___x_3040_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_3035_, v_x_3036_, v_x_3037_, v_x_3038_, v_x_3039_);
return v___x_3040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___boxed(lean_object* v_00_u03b2_3041_, lean_object* v_00_u03c3_3042_, lean_object* v_00_u03b1_3043_, lean_object* v_ext_3044_, lean_object* v_x_3045_, lean_object* v_x_3046_, lean_object* v_x_3047_, lean_object* v_x_3048_){
_start:
{
size_t v_x_2078__boxed_3049_; size_t v_x_2079__boxed_3050_; lean_object* v_res_3051_; 
v_x_2078__boxed_3049_ = lean_unbox_usize(v_x_3046_);
lean_dec(v_x_3046_);
v_x_2079__boxed_3050_ = lean_unbox_usize(v_x_3047_);
lean_dec(v_x_3047_);
v_res_3051_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4(v_00_u03b2_3041_, v_00_u03c3_3042_, v_00_u03b1_3043_, v_ext_3044_, v_x_3045_, v_x_2078__boxed_3049_, v_x_2079__boxed_3050_, v_x_3048_);
lean_dec_ref(v_x_3045_);
return v_res_3051_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5(lean_object* v_00_u03b2_3052_, lean_object* v_00_u03c3_3053_, lean_object* v_00_u03b1_3054_, lean_object* v_ext_3055_, lean_object* v_as_3056_, size_t v_i_3057_, size_t v_stop_3058_, lean_object* v_b_3059_){
_start:
{
lean_object* v___x_3060_; 
v___x_3060_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_3055_, v_as_3056_, v_i_3057_, v_stop_3058_, v_b_3059_);
return v___x_3060_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___boxed(lean_object* v_00_u03b2_3061_, lean_object* v_00_u03c3_3062_, lean_object* v_00_u03b1_3063_, lean_object* v_ext_3064_, lean_object* v_as_3065_, lean_object* v_i_3066_, lean_object* v_stop_3067_, lean_object* v_b_3068_){
_start:
{
size_t v_i_boxed_3069_; size_t v_stop_boxed_3070_; lean_object* v_res_3071_; 
v_i_boxed_3069_ = lean_unbox_usize(v_i_3066_);
lean_dec(v_i_3066_);
v_stop_boxed_3070_ = lean_unbox_usize(v_stop_3067_);
lean_dec(v_stop_3067_);
v_res_3071_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5(v_00_u03b2_3061_, v_00_u03c3_3062_, v_00_u03b1_3063_, v_ext_3064_, v_as_3065_, v_i_boxed_3069_, v_stop_boxed_3070_, v_b_3068_);
lean_dec_ref(v_as_3065_);
return v_res_3071_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6(lean_object* v_00_u03b2_3072_, lean_object* v_00_u03c3_3073_, lean_object* v_00_u03b1_3074_, lean_object* v_ext_3075_, lean_object* v_x_3076_, lean_object* v_x_3077_){
_start:
{
lean_object* v___x_3078_; 
v___x_3078_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_3075_, v_x_3076_, v_x_3077_);
return v___x_3078_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___boxed(lean_object* v_00_u03b2_3079_, lean_object* v_00_u03c3_3080_, lean_object* v_00_u03b1_3081_, lean_object* v_ext_3082_, lean_object* v_x_3083_, lean_object* v_x_3084_){
_start:
{
lean_object* v_res_3085_; 
v_res_3085_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6(v_00_u03b2_3079_, v_00_u03c3_3080_, v_00_u03b1_3081_, v_ext_3082_, v_x_3083_, v_x_3084_);
lean_dec_ref(v_x_3083_);
return v_res_3085_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3086_, lean_object* v_val_3087_, lean_object* v_as_3088_, size_t v_i_3089_, size_t v_stop_3090_, lean_object* v_b_3091_){
_start:
{
lean_object* v___x_3092_; 
v___x_3092_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_3087_, v_as_3088_, v_i_3089_, v_stop_3090_, v_b_3091_);
return v___x_3092_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3093_, lean_object* v_val_3094_, lean_object* v_as_3095_, lean_object* v_i_3096_, lean_object* v_stop_3097_, lean_object* v_b_3098_){
_start:
{
size_t v_i_boxed_3099_; size_t v_stop_boxed_3100_; lean_object* v_res_3101_; 
v_i_boxed_3099_ = lean_unbox_usize(v_i_3096_);
lean_dec(v_i_3096_);
v_stop_boxed_3100_ = lean_unbox_usize(v_stop_3097_);
lean_dec(v_stop_3097_);
v_res_3101_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1(v_00_u03b2_3093_, v_val_3094_, v_as_3095_, v_i_boxed_3099_, v_stop_boxed_3100_, v_b_3098_);
lean_dec_ref(v_as_3095_);
return v_res_3101_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6(lean_object* v_00_u03b2_3102_, lean_object* v_00_u03c3_3103_, lean_object* v_00_u03b1_3104_, lean_object* v_ext_3105_, lean_object* v_as_3106_, size_t v_i_3107_, size_t v_stop_3108_, lean_object* v_b_3109_){
_start:
{
lean_object* v___x_3110_; 
v___x_3110_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_3105_, v_as_3106_, v_i_3107_, v_stop_3108_, v_b_3109_);
return v___x_3110_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___boxed(lean_object* v_00_u03b2_3111_, lean_object* v_00_u03c3_3112_, lean_object* v_00_u03b1_3113_, lean_object* v_ext_3114_, lean_object* v_as_3115_, lean_object* v_i_3116_, lean_object* v_stop_3117_, lean_object* v_b_3118_){
_start:
{
size_t v_i_boxed_3119_; size_t v_stop_boxed_3120_; lean_object* v_res_3121_; 
v_i_boxed_3119_ = lean_unbox_usize(v_i_3116_);
lean_dec(v_i_3116_);
v_stop_boxed_3120_ = lean_unbox_usize(v_stop_3117_);
lean_dec(v_stop_3117_);
v_res_3121_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6(v_00_u03b2_3111_, v_00_u03c3_3112_, v_00_u03b1_3113_, v_ext_3114_, v_as_3115_, v_i_boxed_3119_, v_stop_boxed_3120_, v_b_3118_);
lean_dec_ref(v_as_3115_);
return v_res_3121_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0(lean_object* v_f_3122_, lean_object* v_descr_3123_, lean_object* v_ps_3124_){
_start:
{
lean_object* v_state_3125_; lean_object* v_stateStack_3126_; 
v_state_3125_ = lean_ctor_get(v_ps_3124_, 1);
lean_inc(v_state_3125_);
v_stateStack_3126_ = lean_ctor_get(v_state_3125_, 0);
lean_inc(v_stateStack_3126_);
if (lean_obj_tag(v_stateStack_3126_) == 1)
{
lean_object* v_importedEntries_3127_; lean_object* v___x_3129_; uint8_t v_isShared_3130_; uint8_t v_isSharedCheck_3169_; 
v_importedEntries_3127_ = lean_ctor_get(v_ps_3124_, 0);
v_isSharedCheck_3169_ = !lean_is_exclusive(v_ps_3124_);
if (v_isSharedCheck_3169_ == 0)
{
lean_object* v_unused_3170_; 
v_unused_3170_ = lean_ctor_get(v_ps_3124_, 1);
lean_dec(v_unused_3170_);
v___x_3129_ = v_ps_3124_;
v_isShared_3130_ = v_isSharedCheck_3169_;
goto v_resetjp_3128_;
}
else
{
lean_inc(v_importedEntries_3127_);
lean_dec(v_ps_3124_);
v___x_3129_ = lean_box(0);
v_isShared_3130_ = v_isSharedCheck_3169_;
goto v_resetjp_3128_;
}
v_resetjp_3128_:
{
lean_object* v_scopedEntries_3131_; lean_object* v_newEntries_3132_; lean_object* v___x_3134_; uint8_t v_isShared_3135_; uint8_t v_isSharedCheck_3167_; 
v_scopedEntries_3131_ = lean_ctor_get(v_state_3125_, 1);
v_newEntries_3132_ = lean_ctor_get(v_state_3125_, 2);
v_isSharedCheck_3167_ = !lean_is_exclusive(v_state_3125_);
if (v_isSharedCheck_3167_ == 0)
{
lean_object* v_unused_3168_; 
v_unused_3168_ = lean_ctor_get(v_state_3125_, 0);
lean_dec(v_unused_3168_);
v___x_3134_ = v_state_3125_;
v_isShared_3135_ = v_isSharedCheck_3167_;
goto v_resetjp_3133_;
}
else
{
lean_inc(v_newEntries_3132_);
lean_inc(v_scopedEntries_3131_);
lean_dec(v_state_3125_);
v___x_3134_ = lean_box(0);
v_isShared_3135_ = v_isSharedCheck_3167_;
goto v_resetjp_3133_;
}
v_resetjp_3133_:
{
lean_object* v_head_3136_; lean_object* v_tail_3137_; lean_object* v___x_3139_; uint8_t v_isShared_3140_; uint8_t v_isSharedCheck_3166_; 
v_head_3136_ = lean_ctor_get(v_stateStack_3126_, 0);
v_tail_3137_ = lean_ctor_get(v_stateStack_3126_, 1);
v_isSharedCheck_3166_ = !lean_is_exclusive(v_stateStack_3126_);
if (v_isSharedCheck_3166_ == 0)
{
v___x_3139_ = v_stateStack_3126_;
v_isShared_3140_ = v_isSharedCheck_3166_;
goto v_resetjp_3138_;
}
else
{
lean_inc(v_tail_3137_);
lean_inc(v_head_3136_);
lean_dec(v_stateStack_3126_);
v___x_3139_ = lean_box(0);
v_isShared_3140_ = v_isSharedCheck_3166_;
goto v_resetjp_3138_;
}
v_resetjp_3138_:
{
uint8_t v___y_3142_; uint8_t v_scopeChanged_3164_; 
v_scopeChanged_3164_ = lean_ctor_get_uint8(v_head_3136_, sizeof(void*)*3 + 1);
if (v_scopeChanged_3164_ == 0)
{
uint8_t v___x_3165_; 
v___x_3165_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_3123_);
v___y_3142_ = v___x_3165_;
goto v___jp_3141_;
}
else
{
v___y_3142_ = v_scopeChanged_3164_;
goto v___jp_3141_;
}
v___jp_3141_:
{
lean_object* v___x_3143_; lean_object* v_state_3144_; lean_object* v_activeScopes_3145_; uint8_t v_delimitsLocal_3146_; lean_object* v_scopeChangedDecls_3147_; lean_object* v___x_3149_; uint8_t v_isShared_3150_; uint8_t v_isSharedCheck_3163_; 
v___x_3143_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_3136_, v_f_3122_);
v_state_3144_ = lean_ctor_get(v___x_3143_, 0);
v_activeScopes_3145_ = lean_ctor_get(v___x_3143_, 1);
v_delimitsLocal_3146_ = lean_ctor_get_uint8(v___x_3143_, sizeof(void*)*3);
v_scopeChangedDecls_3147_ = lean_ctor_get(v___x_3143_, 2);
v_isSharedCheck_3163_ = !lean_is_exclusive(v___x_3143_);
if (v_isSharedCheck_3163_ == 0)
{
v___x_3149_ = v___x_3143_;
v_isShared_3150_ = v_isSharedCheck_3163_;
goto v_resetjp_3148_;
}
else
{
lean_inc(v_scopeChangedDecls_3147_);
lean_inc(v_activeScopes_3145_);
lean_inc(v_state_3144_);
lean_dec(v___x_3143_);
v___x_3149_ = lean_box(0);
v_isShared_3150_ = v_isSharedCheck_3163_;
goto v_resetjp_3148_;
}
v_resetjp_3148_:
{
lean_object* v___x_3152_; 
if (v_isShared_3150_ == 0)
{
v___x_3152_ = v___x_3149_;
goto v_reusejp_3151_;
}
else
{
lean_object* v_reuseFailAlloc_3162_; 
v_reuseFailAlloc_3162_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_3162_, 0, v_state_3144_);
lean_ctor_set(v_reuseFailAlloc_3162_, 1, v_activeScopes_3145_);
lean_ctor_set(v_reuseFailAlloc_3162_, 2, v_scopeChangedDecls_3147_);
lean_ctor_set_uint8(v_reuseFailAlloc_3162_, sizeof(void*)*3, v_delimitsLocal_3146_);
v___x_3152_ = v_reuseFailAlloc_3162_;
goto v_reusejp_3151_;
}
v_reusejp_3151_:
{
lean_object* v___x_3154_; 
lean_ctor_set_uint8(v___x_3152_, sizeof(void*)*3 + 1, v___y_3142_);
if (v_isShared_3140_ == 0)
{
lean_ctor_set(v___x_3139_, 0, v___x_3152_);
v___x_3154_ = v___x_3139_;
goto v_reusejp_3153_;
}
else
{
lean_object* v_reuseFailAlloc_3161_; 
v_reuseFailAlloc_3161_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3161_, 0, v___x_3152_);
lean_ctor_set(v_reuseFailAlloc_3161_, 1, v_tail_3137_);
v___x_3154_ = v_reuseFailAlloc_3161_;
goto v_reusejp_3153_;
}
v_reusejp_3153_:
{
lean_object* v___x_3156_; 
if (v_isShared_3135_ == 0)
{
lean_ctor_set(v___x_3134_, 0, v___x_3154_);
v___x_3156_ = v___x_3134_;
goto v_reusejp_3155_;
}
else
{
lean_object* v_reuseFailAlloc_3160_; 
v_reuseFailAlloc_3160_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3160_, 0, v___x_3154_);
lean_ctor_set(v_reuseFailAlloc_3160_, 1, v_scopedEntries_3131_);
lean_ctor_set(v_reuseFailAlloc_3160_, 2, v_newEntries_3132_);
v___x_3156_ = v_reuseFailAlloc_3160_;
goto v_reusejp_3155_;
}
v_reusejp_3155_:
{
lean_object* v___x_3158_; 
if (v_isShared_3130_ == 0)
{
lean_ctor_set(v___x_3129_, 1, v___x_3156_);
v___x_3158_ = v___x_3129_;
goto v_reusejp_3157_;
}
else
{
lean_object* v_reuseFailAlloc_3159_; 
v_reuseFailAlloc_3159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3159_, 0, v_importedEntries_3127_);
lean_ctor_set(v_reuseFailAlloc_3159_, 1, v___x_3156_);
v___x_3158_ = v_reuseFailAlloc_3159_;
goto v_reusejp_3157_;
}
v_reusejp_3157_:
{
return v___x_3158_;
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
lean_object* v_importedEntries_3171_; lean_object* v___x_3173_; uint8_t v_isShared_3174_; uint8_t v_isSharedCheck_3178_; 
lean_dec(v_stateStack_3126_);
lean_dec(v_f_3122_);
v_importedEntries_3171_ = lean_ctor_get(v_ps_3124_, 0);
v_isSharedCheck_3178_ = !lean_is_exclusive(v_ps_3124_);
if (v_isSharedCheck_3178_ == 0)
{
lean_object* v_unused_3179_; 
v_unused_3179_ = lean_ctor_get(v_ps_3124_, 1);
lean_dec(v_unused_3179_);
v___x_3173_ = v_ps_3124_;
v_isShared_3174_ = v_isSharedCheck_3178_;
goto v_resetjp_3172_;
}
else
{
lean_inc(v_importedEntries_3171_);
lean_dec(v_ps_3124_);
v___x_3173_ = lean_box(0);
v_isShared_3174_ = v_isSharedCheck_3178_;
goto v_resetjp_3172_;
}
v_resetjp_3172_:
{
lean_object* v___x_3176_; 
if (v_isShared_3174_ == 0)
{
v___x_3176_ = v___x_3173_;
goto v_reusejp_3175_;
}
else
{
lean_object* v_reuseFailAlloc_3177_; 
v_reuseFailAlloc_3177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3177_, 0, v_importedEntries_3171_);
lean_ctor_set(v_reuseFailAlloc_3177_, 1, v_state_3125_);
v___x_3176_ = v_reuseFailAlloc_3177_;
goto v_reusejp_3175_;
}
v_reusejp_3175_:
{
return v___x_3176_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0___boxed(lean_object* v_f_3180_, lean_object* v_descr_3181_, lean_object* v_ps_3182_){
_start:
{
lean_object* v_res_3183_; 
v_res_3183_ = l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0(v_f_3180_, v_descr_3181_, v_ps_3182_);
lean_dec_ref(v_descr_3181_);
return v_res_3183_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg(lean_object* v_ext_3184_, lean_object* v_env_3185_, lean_object* v_f_3186_){
_start:
{
lean_object* v_ext_3187_; lean_object* v_toEnvExtension_3188_; lean_object* v_descr_3189_; lean_object* v_asyncMode_3190_; uint8_t v_logWrites_3191_; lean_object* v___f_3192_; lean_object* v___x_3193_; uint8_t v___x_3194_; 
v_ext_3187_ = lean_ctor_get(v_ext_3184_, 1);
v_toEnvExtension_3188_ = lean_ctor_get(v_ext_3187_, 0);
lean_inc_ref(v_toEnvExtension_3188_);
v_descr_3189_ = lean_ctor_get(v_ext_3184_, 0);
lean_inc_ref(v_descr_3189_);
lean_dec_ref(v_ext_3184_);
v_asyncMode_3190_ = lean_ctor_get(v_toEnvExtension_3188_, 2);
lean_inc(v_asyncMode_3190_);
v_logWrites_3191_ = lean_ctor_get_uint8(v_toEnvExtension_3188_, sizeof(void*)*6);
v___f_3192_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3192_, 0, v_f_3186_);
lean_closure_set(v___f_3192_, 1, v_descr_3189_);
v___x_3193_ = lean_box(0);
v___x_3194_ = 1;
if (v_logWrites_3191_ == 0)
{
lean_object* v___x_3195_; 
v___x_3195_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3188_, v_env_3185_, v___f_3192_, v_asyncMode_3190_, v___x_3193_, v___x_3194_);
lean_dec(v_asyncMode_3190_);
return v___x_3195_;
}
else
{
lean_object* v___x_3196_; lean_object* v___x_3197_; 
lean_inc_ref(v_toEnvExtension_3188_);
v___x_3196_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3188_, v_env_3185_);
lean_dec_ref(v_env_3185_);
v___x_3197_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3188_, v___x_3196_, v___f_3192_, v_asyncMode_3190_, v___x_3193_, v___x_3194_);
lean_dec(v_asyncMode_3190_);
return v___x_3197_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState(lean_object* v_00_u03b1_3198_, lean_object* v_00_u03b2_3199_, lean_object* v_00_u03c3_3200_, lean_object* v_ext_3201_, lean_object* v_env_3202_, lean_object* v_f_3203_){
_start:
{
lean_object* v___x_3204_; 
v___x_3204_ = l_Lean_ScopedEnvExtension_modifyState___redArg(v_ext_3201_, v_env_3202_, v_f_3203_);
return v___x_3204_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__0(lean_object* v_toPure_3205_, lean_object* v_____s_3206_){
_start:
{
lean_object* v___x_3207_; lean_object* v___x_3208_; 
v___x_3207_ = lean_box(0);
v___x_3208_ = lean_apply_2(v_toPure_3205_, lean_box(0), v___x_3207_);
return v___x_3208_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__1(lean_object* v___x_3209_, lean_object* v_toPure_3210_, lean_object* v_r_3211_){
_start:
{
lean_object* v___x_3212_; lean_object* v___x_3213_; 
v___x_3212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3212_, 0, v___x_3209_);
v___x_3213_ = lean_apply_2(v_toPure_3210_, lean_box(0), v___x_3212_);
return v___x_3213_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__2(lean_object* v_inst_3214_, lean_object* v_toBind_3215_, lean_object* v___f_3216_, lean_object* v_a_3217_, lean_object* v_x_3218_, lean_object* v___y_3219_){
_start:
{
lean_object* v_modifyEnv_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; 
v_modifyEnv_3220_ = lean_ctor_get(v_inst_3214_, 1);
lean_inc(v_modifyEnv_3220_);
lean_dec_ref(v_inst_3214_);
v___x_3221_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_pushScope), 5, 4);
lean_closure_set(v___x_3221_, 0, lean_box(0));
lean_closure_set(v___x_3221_, 1, lean_box(0));
lean_closure_set(v___x_3221_, 2, lean_box(0));
lean_closure_set(v___x_3221_, 3, v_a_3217_);
v___x_3222_ = lean_apply_1(v_modifyEnv_3220_, v___x_3221_);
v___x_3223_ = lean_apply_4(v_toBind_3215_, lean_box(0), lean_box(0), v___x_3222_, v___f_3216_);
return v___x_3223_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__3(lean_object* v_toPure_3224_, lean_object* v_inst_3225_, lean_object* v_toBind_3226_, lean_object* v_inst_3227_, lean_object* v___f_3228_, lean_object* v_____do__lift_3229_){
_start:
{
lean_object* v___x_3230_; lean_object* v___f_3231_; lean_object* v___f_3232_; size_t v_sz_3233_; size_t v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; 
v___x_3230_ = lean_box(0);
v___f_3231_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3231_, 0, v___x_3230_);
lean_closure_set(v___f_3231_, 1, v_toPure_3224_);
lean_inc(v_toBind_3226_);
v___f_3232_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__2), 6, 3);
lean_closure_set(v___f_3232_, 0, v_inst_3225_);
lean_closure_set(v___f_3232_, 1, v_toBind_3226_);
lean_closure_set(v___f_3232_, 2, v___f_3231_);
v_sz_3233_ = lean_array_size(v_____do__lift_3229_);
v___x_3234_ = ((size_t)0ULL);
v___x_3235_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3227_, v_____do__lift_3229_, v___f_3232_, v_sz_3233_, v___x_3234_, v___x_3230_);
v___x_3236_ = lean_apply_4(v_toBind_3226_, lean_box(0), lean_box(0), v___x_3235_, v___f_3228_);
return v___x_3236_;
}
}
static lean_object* _init_l_Lean_pushScope___redArg___closed__0(void){
_start:
{
lean_object* v___x_3237_; lean_object* v___x_3238_; 
v___x_3237_ = l_Lean_scopedEnvExtensionsRef;
v___x_3238_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3238_, 0, lean_box(0));
lean_closure_set(v___x_3238_, 1, lean_box(0));
lean_closure_set(v___x_3238_, 2, v___x_3237_);
return v___x_3238_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg(lean_object* v_inst_3239_, lean_object* v_inst_3240_, lean_object* v_inst_3241_){
_start:
{
lean_object* v_toApplicative_3242_; lean_object* v_toBind_3243_; lean_object* v_toPure_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___f_3247_; lean_object* v___f_3248_; lean_object* v___x_3249_; 
v_toApplicative_3242_ = lean_ctor_get(v_inst_3239_, 0);
v_toBind_3243_ = lean_ctor_get(v_inst_3239_, 1);
lean_inc_n(v_toBind_3243_, 2);
v_toPure_3244_ = lean_ctor_get(v_toApplicative_3242_, 1);
lean_inc_n(v_toPure_3244_, 2);
v___x_3245_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3246_ = lean_apply_2(v_inst_3241_, lean_box(0), v___x_3245_);
v___f_3247_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3247_, 0, v_toPure_3244_);
v___f_3248_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__3), 6, 5);
lean_closure_set(v___f_3248_, 0, v_toPure_3244_);
lean_closure_set(v___f_3248_, 1, v_inst_3240_);
lean_closure_set(v___f_3248_, 2, v_toBind_3243_);
lean_closure_set(v___f_3248_, 3, v_inst_3239_);
lean_closure_set(v___f_3248_, 4, v___f_3247_);
v___x_3249_ = lean_apply_4(v_toBind_3243_, lean_box(0), lean_box(0), v___x_3246_, v___f_3248_);
return v___x_3249_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope(lean_object* v_m_3250_, lean_object* v_inst_3251_, lean_object* v_inst_3252_, lean_object* v_inst_3253_){
_start:
{
lean_object* v___x_3254_; 
v___x_3254_ = l_Lean_pushScope___redArg(v_inst_3251_, v_inst_3252_, v_inst_3253_);
return v___x_3254_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope___redArg___lam__2(lean_object* v_inst_3255_, lean_object* v_toBind_3256_, lean_object* v___f_3257_, lean_object* v_a_3258_, lean_object* v_x_3259_, lean_object* v___y_3260_){
_start:
{
lean_object* v_modifyEnv_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; 
v_modifyEnv_3261_ = lean_ctor_get(v_inst_3255_, 1);
lean_inc(v_modifyEnv_3261_);
lean_dec_ref(v_inst_3255_);
v___x_3262_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_popScope), 5, 4);
lean_closure_set(v___x_3262_, 0, lean_box(0));
lean_closure_set(v___x_3262_, 1, lean_box(0));
lean_closure_set(v___x_3262_, 2, lean_box(0));
lean_closure_set(v___x_3262_, 3, v_a_3258_);
v___x_3263_ = lean_apply_1(v_modifyEnv_3261_, v___x_3262_);
v___x_3264_ = lean_apply_4(v_toBind_3256_, lean_box(0), lean_box(0), v___x_3263_, v___f_3257_);
return v___x_3264_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope___redArg___lam__0(lean_object* v_toPure_3265_, lean_object* v_inst_3266_, lean_object* v_toBind_3267_, lean_object* v_inst_3268_, lean_object* v___f_3269_, lean_object* v_____do__lift_3270_){
_start:
{
lean_object* v___x_3271_; lean_object* v___f_3272_; lean_object* v___f_3273_; size_t v_sz_3274_; size_t v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; 
v___x_3271_ = lean_box(0);
v___f_3272_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3272_, 0, v___x_3271_);
lean_closure_set(v___f_3272_, 1, v_toPure_3265_);
lean_inc(v_toBind_3267_);
v___f_3273_ = lean_alloc_closure((void*)(l_Lean_popScope___redArg___lam__2), 6, 3);
lean_closure_set(v___f_3273_, 0, v_inst_3266_);
lean_closure_set(v___f_3273_, 1, v_toBind_3267_);
lean_closure_set(v___f_3273_, 2, v___f_3272_);
v_sz_3274_ = lean_array_size(v_____do__lift_3270_);
v___x_3275_ = ((size_t)0ULL);
v___x_3276_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3268_, v_____do__lift_3270_, v___f_3273_, v_sz_3274_, v___x_3275_, v___x_3271_);
v___x_3277_ = lean_apply_4(v_toBind_3267_, lean_box(0), lean_box(0), v___x_3276_, v___f_3269_);
return v___x_3277_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope___redArg(lean_object* v_inst_3278_, lean_object* v_inst_3279_, lean_object* v_inst_3280_){
_start:
{
lean_object* v_toApplicative_3281_; lean_object* v_toBind_3282_; lean_object* v_toPure_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___f_3286_; lean_object* v___f_3287_; lean_object* v___x_3288_; 
v_toApplicative_3281_ = lean_ctor_get(v_inst_3278_, 0);
v_toBind_3282_ = lean_ctor_get(v_inst_3278_, 1);
lean_inc_n(v_toBind_3282_, 2);
v_toPure_3283_ = lean_ctor_get(v_toApplicative_3281_, 1);
lean_inc_n(v_toPure_3283_, 2);
v___x_3284_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3285_ = lean_apply_2(v_inst_3280_, lean_box(0), v___x_3284_);
v___f_3286_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3286_, 0, v_toPure_3283_);
v___f_3287_ = lean_alloc_closure((void*)(l_Lean_popScope___redArg___lam__0), 6, 5);
lean_closure_set(v___f_3287_, 0, v_toPure_3283_);
lean_closure_set(v___f_3287_, 1, v_inst_3279_);
lean_closure_set(v___f_3287_, 2, v_toBind_3282_);
lean_closure_set(v___f_3287_, 3, v_inst_3278_);
lean_closure_set(v___f_3287_, 4, v___f_3286_);
v___x_3288_ = lean_apply_4(v_toBind_3282_, lean_box(0), lean_box(0), v___x_3285_, v___f_3287_);
return v___x_3288_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope(lean_object* v_m_3289_, lean_object* v_inst_3290_, lean_object* v_inst_3291_, lean_object* v_inst_3292_){
_start:
{
lean_object* v___x_3293_; 
v___x_3293_ = l_Lean_popScope___redArg(v_inst_3290_, v_inst_3291_, v_inst_3292_);
return v___x_3293_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__2(lean_object* v_a_3294_, lean_object* v_depth_3295_, lean_object* v_x_3296_){
_start:
{
lean_object* v___x_3297_; 
v___x_3297_ = l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(v_a_3294_, v_x_3296_, v_depth_3295_);
return v___x_3297_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__0(lean_object* v_inst_3298_, lean_object* v_depth_3299_, lean_object* v_toBind_3300_, lean_object* v___f_3301_, lean_object* v_a_3302_, lean_object* v_x_3303_, lean_object* v___y_3304_){
_start:
{
lean_object* v_modifyEnv_3305_; lean_object* v___f_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; 
v_modifyEnv_3305_ = lean_ctor_get(v_inst_3298_, 1);
lean_inc(v_modifyEnv_3305_);
lean_dec_ref(v_inst_3298_);
v___f_3306_ = lean_alloc_closure((void*)(l_Lean_setDelimitsLocal___redArg___lam__2), 3, 2);
lean_closure_set(v___f_3306_, 0, v_a_3302_);
lean_closure_set(v___f_3306_, 1, v_depth_3299_);
v___x_3307_ = lean_apply_1(v_modifyEnv_3305_, v___f_3306_);
v___x_3308_ = lean_apply_4(v_toBind_3300_, lean_box(0), lean_box(0), v___x_3307_, v___f_3301_);
return v___x_3308_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__1(lean_object* v_toPure_3309_, lean_object* v_inst_3310_, lean_object* v_depth_3311_, lean_object* v_toBind_3312_, lean_object* v_inst_3313_, lean_object* v___f_3314_, lean_object* v_____do__lift_3315_){
_start:
{
lean_object* v___x_3316_; lean_object* v___f_3317_; lean_object* v___f_3318_; size_t v_sz_3319_; size_t v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; 
v___x_3316_ = lean_box(0);
v___f_3317_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3317_, 0, v___x_3316_);
lean_closure_set(v___f_3317_, 1, v_toPure_3309_);
lean_inc(v_toBind_3312_);
v___f_3318_ = lean_alloc_closure((void*)(l_Lean_setDelimitsLocal___redArg___lam__0), 7, 4);
lean_closure_set(v___f_3318_, 0, v_inst_3310_);
lean_closure_set(v___f_3318_, 1, v_depth_3311_);
lean_closure_set(v___f_3318_, 2, v_toBind_3312_);
lean_closure_set(v___f_3318_, 3, v___f_3317_);
v_sz_3319_ = lean_array_size(v_____do__lift_3315_);
v___x_3320_ = ((size_t)0ULL);
v___x_3321_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3313_, v_____do__lift_3315_, v___f_3318_, v_sz_3319_, v___x_3320_, v___x_3316_);
v___x_3322_ = lean_apply_4(v_toBind_3312_, lean_box(0), lean_box(0), v___x_3321_, v___f_3314_);
return v___x_3322_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg(lean_object* v_inst_3323_, lean_object* v_inst_3324_, lean_object* v_inst_3325_, lean_object* v_depth_3326_){
_start:
{
lean_object* v_toApplicative_3327_; lean_object* v_toBind_3328_; lean_object* v_toPure_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___f_3332_; lean_object* v___f_3333_; lean_object* v___x_3334_; 
v_toApplicative_3327_ = lean_ctor_get(v_inst_3323_, 0);
v_toBind_3328_ = lean_ctor_get(v_inst_3323_, 1);
lean_inc_n(v_toBind_3328_, 2);
v_toPure_3329_ = lean_ctor_get(v_toApplicative_3327_, 1);
lean_inc_n(v_toPure_3329_, 2);
v___x_3330_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3331_ = lean_apply_2(v_inst_3325_, lean_box(0), v___x_3330_);
v___f_3332_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3332_, 0, v_toPure_3329_);
v___f_3333_ = lean_alloc_closure((void*)(l_Lean_setDelimitsLocal___redArg___lam__1), 7, 6);
lean_closure_set(v___f_3333_, 0, v_toPure_3329_);
lean_closure_set(v___f_3333_, 1, v_inst_3324_);
lean_closure_set(v___f_3333_, 2, v_depth_3326_);
lean_closure_set(v___f_3333_, 3, v_toBind_3328_);
lean_closure_set(v___f_3333_, 4, v_inst_3323_);
lean_closure_set(v___f_3333_, 5, v___f_3332_);
v___x_3334_ = lean_apply_4(v_toBind_3328_, lean_box(0), lean_box(0), v___x_3331_, v___f_3333_);
return v___x_3334_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal(lean_object* v_m_3335_, lean_object* v_inst_3336_, lean_object* v_inst_3337_, lean_object* v_inst_3338_, lean_object* v_depth_3339_){
_start:
{
lean_object* v___x_3340_; 
v___x_3340_ = l_Lean_setDelimitsLocal___redArg(v_inst_3336_, v_inst_3337_, v_inst_3338_, v_depth_3339_);
return v___x_3340_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__2(lean_object* v_a_3341_, lean_object* v_namespaceName_3342_, lean_object* v_x_3343_){
_start:
{
lean_object* v___x_3344_; 
v___x_3344_ = l_Lean_ScopedEnvExtension_activateScoped___redArg(v_a_3341_, v_x_3343_, v_namespaceName_3342_);
return v___x_3344_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__0(lean_object* v_inst_3345_, lean_object* v_namespaceName_3346_, lean_object* v_toBind_3347_, lean_object* v___f_3348_, lean_object* v_a_3349_, lean_object* v_x_3350_, lean_object* v___y_3351_){
_start:
{
lean_object* v_modifyEnv_3352_; lean_object* v___f_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; 
v_modifyEnv_3352_ = lean_ctor_get(v_inst_3345_, 1);
lean_inc(v_modifyEnv_3352_);
lean_dec_ref(v_inst_3345_);
v___f_3353_ = lean_alloc_closure((void*)(l_Lean_activateScoped___redArg___lam__2), 3, 2);
lean_closure_set(v___f_3353_, 0, v_a_3349_);
lean_closure_set(v___f_3353_, 1, v_namespaceName_3346_);
v___x_3354_ = lean_apply_1(v_modifyEnv_3352_, v___f_3353_);
v___x_3355_ = lean_apply_4(v_toBind_3347_, lean_box(0), lean_box(0), v___x_3354_, v___f_3348_);
return v___x_3355_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__1(lean_object* v_toPure_3356_, lean_object* v_inst_3357_, lean_object* v_namespaceName_3358_, lean_object* v_toBind_3359_, lean_object* v_inst_3360_, lean_object* v___f_3361_, lean_object* v_____do__lift_3362_){
_start:
{
lean_object* v___x_3363_; lean_object* v___f_3364_; lean_object* v___f_3365_; size_t v_sz_3366_; size_t v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; 
v___x_3363_ = lean_box(0);
v___f_3364_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3364_, 0, v___x_3363_);
lean_closure_set(v___f_3364_, 1, v_toPure_3356_);
lean_inc(v_toBind_3359_);
v___f_3365_ = lean_alloc_closure((void*)(l_Lean_activateScoped___redArg___lam__0), 7, 4);
lean_closure_set(v___f_3365_, 0, v_inst_3357_);
lean_closure_set(v___f_3365_, 1, v_namespaceName_3358_);
lean_closure_set(v___f_3365_, 2, v_toBind_3359_);
lean_closure_set(v___f_3365_, 3, v___f_3364_);
v_sz_3366_ = lean_array_size(v_____do__lift_3362_);
v___x_3367_ = ((size_t)0ULL);
v___x_3368_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3360_, v_____do__lift_3362_, v___f_3365_, v_sz_3366_, v___x_3367_, v___x_3363_);
v___x_3369_ = lean_apply_4(v_toBind_3359_, lean_box(0), lean_box(0), v___x_3368_, v___f_3361_);
return v___x_3369_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg(lean_object* v_inst_3370_, lean_object* v_inst_3371_, lean_object* v_inst_3372_, lean_object* v_namespaceName_3373_){
_start:
{
lean_object* v_toApplicative_3374_; lean_object* v_toBind_3375_; lean_object* v_toPure_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___f_3379_; lean_object* v___f_3380_; lean_object* v___x_3381_; 
v_toApplicative_3374_ = lean_ctor_get(v_inst_3370_, 0);
v_toBind_3375_ = lean_ctor_get(v_inst_3370_, 1);
lean_inc_n(v_toBind_3375_, 2);
v_toPure_3376_ = lean_ctor_get(v_toApplicative_3374_, 1);
lean_inc_n(v_toPure_3376_, 2);
v___x_3377_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3378_ = lean_apply_2(v_inst_3372_, lean_box(0), v___x_3377_);
v___f_3379_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3379_, 0, v_toPure_3376_);
v___f_3380_ = lean_alloc_closure((void*)(l_Lean_activateScoped___redArg___lam__1), 7, 6);
lean_closure_set(v___f_3380_, 0, v_toPure_3376_);
lean_closure_set(v___f_3380_, 1, v_inst_3371_);
lean_closure_set(v___f_3380_, 2, v_namespaceName_3373_);
lean_closure_set(v___f_3380_, 3, v_toBind_3375_);
lean_closure_set(v___f_3380_, 4, v_inst_3370_);
lean_closure_set(v___f_3380_, 5, v___f_3379_);
v___x_3381_ = lean_apply_4(v_toBind_3375_, lean_box(0), lean_box(0), v___x_3378_, v___f_3380_);
return v___x_3381_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped(lean_object* v_m_3382_, lean_object* v_inst_3383_, lean_object* v_inst_3384_, lean_object* v_inst_3385_, lean_object* v_namespaceName_3386_){
_start:
{
lean_object* v___x_3387_; 
v___x_3387_ = l_Lean_activateScoped___redArg(v_inst_3383_, v_inst_3384_, v_inst_3385_, v_namespaceName_3386_);
return v___x_3387_;
}
}
static lean_object* _init_l_Lean_SimpleScopedEnvExtension_Descr_name___autoParam(void){
_start:
{
lean_object* v___x_3388_; 
v___x_3388_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28);
return v___x_3388_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0(lean_object* v___y_3389_){
_start:
{
lean_inc(v___y_3389_);
return v___y_3389_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0___boxed(lean_object* v___y_3390_){
_start:
{
lean_object* v_res_3391_; 
v_res_3391_ = l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0(v___y_3390_);
lean_dec(v___y_3390_);
return v_res_3391_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1(lean_object* v_x_3392_, lean_object* v_a_3393_, lean_object* v___y_3394_){
_start:
{
lean_object* v___x_3396_; 
v___x_3396_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3396_, 0, v_a_3393_);
return v___x_3396_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1___boxed(lean_object* v_x_3397_, lean_object* v_a_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_){
_start:
{
lean_object* v_res_3401_; 
v_res_3401_ = l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1(v_x_3397_, v_a_3398_, v___y_3399_);
lean_dec_ref(v___y_3399_);
lean_dec(v_x_3397_);
return v_res_3401_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2(lean_object* v_initial_3402_){
_start:
{
lean_object* v___x_3404_; 
v___x_3404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3404_, 0, v_initial_3402_);
return v___x_3404_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2___boxed(lean_object* v_initial_3405_, lean_object* v___y_3406_){
_start:
{
lean_object* v_res_3407_; 
v_res_3407_ = l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2(v_initial_3405_);
return v_res_3407_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg(lean_object* v_descr_3410_){
_start:
{
lean_object* v_name_3412_; lean_object* v_addEntry_3413_; lean_object* v_addImportedEntry_3414_; lean_object* v_initial_3415_; lean_object* v_finalizeImport_3416_; lean_object* v_exportEntry_x3f_3417_; uint8_t v_trackGen_3418_; uint8_t v_logWrites_3419_; lean_object* v_entryDecl_x3f_3420_; lean_object* v_importGlobals_x3f_3421_; lean_object* v___f_3422_; lean_object* v___f_3423_; lean_object* v___f_3424_; 
v_name_3412_ = lean_ctor_get(v_descr_3410_, 0);
lean_inc(v_name_3412_);
v_addEntry_3413_ = lean_ctor_get(v_descr_3410_, 1);
lean_inc(v_addEntry_3413_);
v_addImportedEntry_3414_ = lean_ctor_get(v_descr_3410_, 2);
lean_inc(v_addImportedEntry_3414_);
v_initial_3415_ = lean_ctor_get(v_descr_3410_, 3);
lean_inc_n(v_initial_3415_, 2);
v_finalizeImport_3416_ = lean_ctor_get(v_descr_3410_, 4);
lean_inc(v_finalizeImport_3416_);
v_exportEntry_x3f_3417_ = lean_ctor_get(v_descr_3410_, 5);
lean_inc_ref(v_exportEntry_x3f_3417_);
v_trackGen_3418_ = lean_ctor_get_uint8(v_descr_3410_, sizeof(void*)*8);
v_logWrites_3419_ = lean_ctor_get_uint8(v_descr_3410_, sizeof(void*)*8 + 1);
v_entryDecl_x3f_3420_ = lean_ctor_get(v_descr_3410_, 6);
lean_inc(v_entryDecl_x3f_3420_);
v_importGlobals_x3f_3421_ = lean_ctor_get(v_descr_3410_, 7);
lean_inc(v_importGlobals_x3f_3421_);
lean_dec_ref(v_descr_3410_);
v___f_3422_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtension___redArg___closed__0));
v___f_3423_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtension___redArg___closed__1));
v___f_3424_ = lean_alloc_closure((void*)(l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_3424_, 0, v_initial_3415_);
if (!lean_is_scalar(v_importGlobals_x3f_3421_))
{
lean_object* v_val_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; 
lean_dec(v_initial_3415_);
v_val_3429_ = lean_ctor_get(v_importGlobals_x3f_3421_, 0);
lean_inc(v_val_3429_);
lean_dec_ref_known(v_importGlobals_x3f_3421_, 1);
v___x_3430_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_3430_, 0, v_name_3412_);
lean_ctor_set(v___x_3430_, 1, v___f_3424_);
lean_ctor_set(v___x_3430_, 2, v___f_3423_);
lean_ctor_set(v___x_3430_, 3, v___f_3422_);
lean_ctor_set(v___x_3430_, 4, v_addEntry_3413_);
lean_ctor_set(v___x_3430_, 5, v_addImportedEntry_3414_);
lean_ctor_set(v___x_3430_, 6, v_finalizeImport_3416_);
lean_ctor_set(v___x_3430_, 7, v_exportEntry_x3f_3417_);
lean_ctor_set(v___x_3430_, 8, v_entryDecl_x3f_3420_);
lean_ctor_set(v___x_3430_, 9, v_val_3429_);
lean_ctor_set_uint8(v___x_3430_, sizeof(void*)*10, v_trackGen_3418_);
lean_ctor_set_uint8(v___x_3430_, sizeof(void*)*10 + 1, v_logWrites_3419_);
v___x_3431_ = l_Lean_registerScopedEnvExtension___redArg(v___x_3430_);
return v___x_3431_;
}
else
{
lean_object* v___x_3425_; lean_object* v_coreDescr_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; 
lean_inc_n(v_addImportedEntry_3414_, 2);
lean_inc_ref(v___f_3424_);
v___x_3425_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addImportedGlobals___boxed), 9, 6);
lean_closure_set(v___x_3425_, 0, lean_box(0));
lean_closure_set(v___x_3425_, 1, lean_box(0));
lean_closure_set(v___x_3425_, 2, lean_box(0));
lean_closure_set(v___x_3425_, 3, v___f_3424_);
lean_closure_set(v___x_3425_, 4, v___f_3423_);
lean_closure_set(v___x_3425_, 5, v_addImportedEntry_3414_);
lean_inc(v_finalizeImport_3416_);
v_coreDescr_3426_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_coreDescr_3426_, 0, v_name_3412_);
lean_ctor_set(v_coreDescr_3426_, 1, v___f_3424_);
lean_ctor_set(v_coreDescr_3426_, 2, v___f_3423_);
lean_ctor_set(v_coreDescr_3426_, 3, v___f_3422_);
lean_ctor_set(v_coreDescr_3426_, 4, v_addEntry_3413_);
lean_ctor_set(v_coreDescr_3426_, 5, v_addImportedEntry_3414_);
lean_ctor_set(v_coreDescr_3426_, 6, v_finalizeImport_3416_);
lean_ctor_set(v_coreDescr_3426_, 7, v_exportEntry_x3f_3417_);
lean_ctor_set(v_coreDescr_3426_, 8, v_entryDecl_x3f_3420_);
lean_ctor_set(v_coreDescr_3426_, 9, v___x_3425_);
lean_ctor_set_uint8(v_coreDescr_3426_, sizeof(void*)*10, v_trackGen_3418_);
lean_ctor_set_uint8(v_coreDescr_3426_, sizeof(void*)*10 + 1, v_logWrites_3419_);
v___x_3427_ = lean_alloc_closure((void*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___boxed), 8, 5);
lean_closure_set(v___x_3427_, 0, lean_box(0));
lean_closure_set(v___x_3427_, 1, lean_box(0));
lean_closure_set(v___x_3427_, 2, v_initial_3415_);
lean_closure_set(v___x_3427_, 3, v_addImportedEntry_3414_);
lean_closure_set(v___x_3427_, 4, v_finalizeImport_3416_);
v___x_3428_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_coreDescr_3426_, v___x_3427_);
return v___x_3428_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___boxed(lean_object* v_descr_3432_, lean_object* v_a_3433_){
_start:
{
lean_object* v_res_3434_; 
v_res_3434_ = l_Lean_registerSimpleScopedEnvExtension___redArg(v_descr_3432_);
return v_res_3434_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension(lean_object* v_00_u03b1_3435_, lean_object* v_00_u03c3_3436_, lean_object* v_descr_3437_){
_start:
{
lean_object* v___x_3439_; 
v___x_3439_ = l_Lean_registerSimpleScopedEnvExtension___redArg(v_descr_3437_);
return v___x_3439_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___boxed(lean_object* v_00_u03b1_3440_, lean_object* v_00_u03c3_3441_, lean_object* v_descr_3442_, lean_object* v_a_3443_){
_start:
{
lean_object* v_res_3444_; 
v_res_3444_ = l_Lean_registerSimpleScopedEnvExtension(v_00_u03b1_3440_, v_00_u03c3_3441_, v_descr_3442_);
return v_res_3444_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg(lean_object* v_summary_x3f_3445_){
_start:
{
lean_inc(v_summary_x3f_3445_);
return v_summary_x3f_3445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg___boxed(lean_object* v_summary_x3f_3446_){
_start:
{
lean_object* v_res_3447_; 
v_res_3447_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg(v_summary_x3f_3446_);
lean_dec(v_summary_x3f_3446_);
return v_res_3447_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1(lean_object* v_00_u03b9_3448_, lean_object* v_summary_x3f_3449_){
_start:
{
lean_inc(v_summary_x3f_3449_);
return v_summary_x3f_3449_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___boxed(lean_object* v_00_u03b9_3450_, lean_object* v_summary_x3f_3451_){
_start:
{
lean_object* v_res_3452_; 
v_res_3452_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1(v_00_u03b9_3450_, v_summary_x3f_3451_);
lean_dec(v_summary_x3f_3451_);
return v_res_3452_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__0(lean_object* v_s_3453_, lean_object* v_x_3454_){
_start:
{
return v_s_3453_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__1(lean_object* v_x_3455_){
_start:
{
lean_object* v___x_3456_; 
v___x_3456_ = lean_box(0);
return v___x_3456_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2(lean_object* v_x_3459_){
_start:
{
lean_object* v___x_3460_; 
v___x_3460_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0));
return v___x_3460_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0(lean_object* v_summaryName_3464_, lean_object* v_as_3465_, size_t v_sz_3466_, size_t v_i_3467_, lean_object* v_b_3468_){
_start:
{
uint8_t v___x_3469_; 
v___x_3469_ = lean_usize_dec_lt(v_i_3467_, v_sz_3466_);
if (v___x_3469_ == 0)
{
lean_inc_ref(v_b_3468_);
return v_b_3468_;
}
else
{
lean_object* v_a_3470_; lean_object* v_name_3471_; lean_object* v___x_3472_; uint8_t v___x_3473_; 
v_a_3470_ = lean_array_uget_borrowed(v_as_3465_, v_i_3467_);
v_name_3471_ = lean_ctor_get(v_a_3470_, 1);
v___x_3472_ = lean_box(0);
v___x_3473_ = lean_name_eq(v_name_3471_, v_summaryName_3464_);
if (v___x_3473_ == 0)
{
lean_object* v___x_3474_; size_t v___x_3475_; size_t v___x_3476_; 
v___x_3474_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___closed__0));
v___x_3475_ = ((size_t)1ULL);
v___x_3476_ = lean_usize_add(v_i_3467_, v___x_3475_);
v_i_3467_ = v___x_3476_;
v_b_3468_ = v___x_3474_;
goto _start;
}
else
{
lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; 
lean_inc(v_a_3470_);
v___x_3478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3478_, 0, v_a_3470_);
v___x_3479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3479_, 0, v___x_3478_);
v___x_3480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3480_, 0, v___x_3479_);
lean_ctor_set(v___x_3480_, 1, v___x_3472_);
return v___x_3480_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___boxed(lean_object* v_summaryName_3481_, lean_object* v_as_3482_, lean_object* v_sz_3483_, lean_object* v_i_3484_, lean_object* v_b_3485_){
_start:
{
size_t v_sz_boxed_3486_; size_t v_i_boxed_3487_; lean_object* v_res_3488_; 
v_sz_boxed_3486_ = lean_unbox_usize(v_sz_3483_);
lean_dec(v_sz_3483_);
v_i_boxed_3487_ = lean_unbox_usize(v_i_3484_);
lean_dec(v_i_3484_);
v_res_3488_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0(v_summaryName_3481_, v_as_3482_, v_sz_boxed_3486_, v_i_boxed_3487_, v_b_3485_);
lean_dec_ref(v_b_3485_);
lean_dec_ref(v_as_3482_);
lean_dec(v_summaryName_3481_);
return v_res_3488_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_3489_; 
v___x_3489_ = l_Array_instInhabited___redArg();
return v___x_3489_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(lean_object* v___x_3493_, size_t v_sz_3494_, size_t v_i_3495_, lean_object* v_bs_3496_){
_start:
{
uint8_t v___x_3497_; 
v___x_3497_ = lean_usize_dec_lt(v_i_3495_, v_sz_3494_);
if (v___x_3497_ == 0)
{
return v_bs_3496_;
}
else
{
lean_object* v___x_3498_; lean_object* v_v_3499_; lean_object* v___x_3500_; lean_object* v_bs_x27_3501_; lean_object* v___y_3503_; lean_object* v___x_3508_; lean_object* v___x_3509_; lean_object* v___x_3510_; uint8_t v___x_3511_; 
v___x_3498_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0);
v_v_3499_ = lean_array_uget(v_bs_3496_, v_i_3495_);
v___x_3500_ = lean_unsigned_to_nat(0u);
v_bs_x27_3501_ = lean_array_uset(v_bs_3496_, v_i_3495_, v___x_3500_);
v___x_3508_ = lean_usize_to_nat(v_i_3495_);
v___x_3509_ = lean_array_get_borrowed(v___x_3498_, v___x_3493_, v___x_3508_);
lean_dec(v___x_3508_);
v___x_3510_ = lean_array_get_size(v___x_3509_);
v___x_3511_ = lean_nat_dec_lt(v___x_3500_, v___x_3510_);
if (v___x_3511_ == 0)
{
lean_object* v___x_3512_; uint8_t v___x_3513_; 
v___x_3512_ = lean_array_get_size(v_v_3499_);
v___x_3513_ = lean_nat_dec_eq(v___x_3512_, v___x_3500_);
if (v___x_3513_ == 0)
{
lean_object* v___x_3514_; lean_object* v___x_3515_; 
v___x_3514_ = lean_box(0);
v___x_3515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3515_, 0, v___x_3514_);
lean_ctor_set(v___x_3515_, 1, v_v_3499_);
v___y_3503_ = v___x_3515_;
goto v___jp_3502_;
}
else
{
lean_object* v___x_3516_; 
lean_dec(v_v_3499_);
v___x_3516_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__1));
v___y_3503_ = v___x_3516_;
goto v___jp_3502_;
}
}
else
{
lean_object* v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; 
v___x_3517_ = lean_array_fget_borrowed(v___x_3509_, v___x_3500_);
lean_inc(v___x_3517_);
v___x_3518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3518_, 0, v___x_3517_);
v___x_3519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3519_, 0, v___x_3518_);
lean_ctor_set(v___x_3519_, 1, v_v_3499_);
v___y_3503_ = v___x_3519_;
goto v___jp_3502_;
}
v___jp_3502_:
{
size_t v___x_3504_; size_t v___x_3505_; lean_object* v___x_3506_; 
v___x_3504_ = ((size_t)1ULL);
v___x_3505_ = lean_usize_add(v_i_3495_, v___x_3504_);
v___x_3506_ = lean_array_uset(v_bs_x27_3501_, v_i_3495_, v___y_3503_);
v_i_3495_ = v___x_3505_;
v_bs_3496_ = v___x_3506_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___boxed(lean_object* v___x_3520_, lean_object* v_sz_3521_, lean_object* v_i_3522_, lean_object* v_bs_3523_){
_start:
{
size_t v_sz_boxed_3524_; size_t v_i_boxed_3525_; lean_object* v_res_3526_; 
v_sz_boxed_3524_ = lean_unbox_usize(v_sz_3521_);
lean_dec(v_sz_3521_);
v_i_boxed_3525_ = lean_unbox_usize(v_i_3522_);
lean_dec(v_i_3522_);
v_res_3526_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(v___x_3520_, v_sz_boxed_3524_, v_i_boxed_3525_, v_bs_3523_);
lean_dec_ref(v___x_3520_);
return v_res_3526_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3(lean_object* v_summaryName_3529_, lean_object* v___x_3530_, lean_object* v_addImported_3531_, lean_object* v_initial_3532_, lean_object* v_as_3533_, lean_object* v___y_3534_){
_start:
{
lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3547_; size_t v_sz_3548_; size_t v___x_3549_; lean_object* v___x_3550_; lean_object* v_fst_3551_; 
v___x_3536_ = l_Lean_persistentEnvExtensionsRef;
v___x_3537_ = lean_st_ref_get(v___x_3536_);
v___x_3547_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___closed__0));
v_sz_3548_ = lean_array_size(v___x_3537_);
v___x_3549_ = ((size_t)0ULL);
v___x_3550_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0(v_summaryName_3529_, v___x_3537_, v_sz_3548_, v___x_3549_, v___x_3547_);
lean_dec(v___x_3537_);
v_fst_3551_ = lean_ctor_get(v___x_3550_, 0);
lean_inc(v_fst_3551_);
lean_dec_ref(v___x_3550_);
if (!lean_is_scalar(v_fst_3551_))
{
lean_object* v_val_3552_; 
v_val_3552_ = lean_ctor_get(v_fst_3551_, 0);
lean_inc(v_val_3552_);
lean_dec_ref_known(v_fst_3551_, 1);
if (lean_obj_tag(v_val_3552_) == 1)
{
lean_object* v_val_3553_; lean_object* v_env_3554_; lean_object* v_toEnvExtension_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; uint8_t v___x_3558_; lean_object* v___x_3559_; lean_object* v_importedEntries_3560_; size_t v_sz_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; 
lean_dec(v_summaryName_3529_);
v_val_3553_ = lean_ctor_get(v_val_3552_, 0);
lean_inc(v_val_3553_);
lean_dec_ref_known(v_val_3552_, 1);
v_env_3554_ = lean_ctor_get(v___y_3534_, 0);
v_toEnvExtension_3555_ = lean_ctor_get(v_val_3553_, 0);
lean_inc_ref(v_toEnvExtension_3555_);
lean_dec(v_val_3553_);
v___x_3556_ = lean_box(1);
v___x_3557_ = lean_box(0);
v___x_3558_ = 0;
v___x_3559_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3530_, v_toEnvExtension_3555_, v_env_3554_, v___x_3556_, v___x_3557_, v___x_3558_);
lean_dec_ref(v_toEnvExtension_3555_);
v_importedEntries_3560_ = lean_ctor_get(v___x_3559_, 0);
lean_inc_ref(v_importedEntries_3560_);
lean_dec(v___x_3559_);
v_sz_3561_ = lean_array_size(v_as_3533_);
v___x_3562_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(v_importedEntries_3560_, v_sz_3561_, v___x_3549_, v_as_3533_);
lean_dec_ref(v_importedEntries_3560_);
lean_inc_ref(v___y_3534_);
v___x_3563_ = lean_apply_4(v_addImported_3531_, v_initial_3532_, v___x_3562_, v___y_3534_, lean_box(0));
return v___x_3563_;
}
else
{
lean_dec(v_val_3552_);
lean_dec_ref(v_as_3533_);
lean_dec(v_initial_3532_);
lean_dec_ref(v_addImported_3531_);
goto v___jp_3538_;
}
}
else
{
lean_dec_ref(v_as_3533_);
lean_dec(v_initial_3532_);
lean_dec_ref(v_addImported_3531_);
goto v___jp_3538_;
}
v___jp_3538_:
{
lean_object* v___x_3539_; uint8_t v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; 
v___x_3539_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__0));
v___x_3540_ = 1;
v___x_3541_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_summaryName_3529_, v___x_3540_);
v___x_3542_ = lean_string_append(v___x_3539_, v___x_3541_);
lean_dec_ref(v___x_3541_);
v___x_3543_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__1));
v___x_3544_ = lean_string_append(v___x_3542_, v___x_3543_);
v___x_3545_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_3545_, 0, v___x_3544_);
v___x_3546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3546_, 0, v___x_3545_);
return v___x_3546_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___boxed(lean_object* v_summaryName_3564_, lean_object* v___x_3565_, lean_object* v_addImported_3566_, lean_object* v_initial_3567_, lean_object* v_as_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_){
_start:
{
lean_object* v_res_3571_; 
v_res_3571_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3(v_summaryName_3564_, v___x_3565_, v_addImported_3566_, v_initial_3567_, v_as_3568_, v___y_3569_);
lean_dec_ref(v___y_3569_);
lean_dec_ref(v___x_3565_);
return v_res_3571_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(lean_object* v_as_3572_, size_t v_i_3573_, size_t v_stop_3574_, lean_object* v_b_3575_){
_start:
{
lean_object* v___y_3577_; uint8_t v___x_3581_; 
v___x_3581_ = lean_usize_dec_eq(v_i_3573_, v_stop_3574_);
if (v___x_3581_ == 0)
{
lean_object* v___x_3582_; 
v___x_3582_ = lean_array_uget_borrowed(v_as_3572_, v_i_3573_);
if (lean_obj_tag(v___x_3582_) == 0)
{
lean_object* v_a_3583_; lean_object* v___x_3584_; 
v_a_3583_ = lean_ctor_get(v___x_3582_, 0);
lean_inc(v_a_3583_);
v___x_3584_ = lean_array_push(v_b_3575_, v_a_3583_);
v___y_3577_ = v___x_3584_;
goto v___jp_3576_;
}
else
{
v___y_3577_ = v_b_3575_;
goto v___jp_3576_;
}
}
else
{
return v_b_3575_;
}
v___jp_3576_:
{
size_t v___x_3578_; size_t v___x_3579_; 
v___x_3578_ = ((size_t)1ULL);
v___x_3579_ = lean_usize_add(v_i_3573_, v___x_3578_);
v_i_3573_ = v___x_3579_;
v_b_3575_ = v___y_3577_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg___boxed(lean_object* v_as_3585_, lean_object* v_i_3586_, lean_object* v_stop_3587_, lean_object* v_b_3588_){
_start:
{
size_t v_i_boxed_3589_; size_t v_stop_boxed_3590_; lean_object* v_res_3591_; 
v_i_boxed_3589_ = lean_unbox_usize(v_i_3586_);
lean_dec(v_i_3586_);
v_stop_boxed_3590_ = lean_unbox_usize(v_stop_3587_);
lean_dec(v_stop_3587_);
v_res_3591_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3585_, v_i_boxed_3589_, v_stop_boxed_3590_, v_b_3588_);
lean_dec_ref(v_as_3585_);
return v_res_3591_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(lean_object* v_as_3592_, lean_object* v_start_3593_, lean_object* v_stop_3594_){
_start:
{
lean_object* v___x_3595_; uint8_t v___x_3596_; 
v___x_3595_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0));
v___x_3596_ = lean_nat_dec_lt(v_start_3593_, v_stop_3594_);
if (v___x_3596_ == 0)
{
return v___x_3595_;
}
else
{
lean_object* v___x_3597_; uint8_t v___x_3598_; 
v___x_3597_ = lean_array_get_size(v_as_3592_);
v___x_3598_ = lean_nat_dec_le(v_stop_3594_, v___x_3597_);
if (v___x_3598_ == 0)
{
uint8_t v___x_3599_; 
v___x_3599_ = lean_nat_dec_lt(v_start_3593_, v___x_3597_);
if (v___x_3599_ == 0)
{
return v___x_3595_;
}
else
{
size_t v___x_3600_; size_t v___x_3601_; lean_object* v___x_3602_; 
v___x_3600_ = lean_usize_of_nat(v_start_3593_);
v___x_3601_ = lean_usize_of_nat(v___x_3597_);
v___x_3602_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3592_, v___x_3600_, v___x_3601_, v___x_3595_);
return v___x_3602_;
}
}
else
{
size_t v___x_3603_; size_t v___x_3604_; lean_object* v___x_3605_; 
v___x_3603_ = lean_usize_of_nat(v_start_3593_);
v___x_3604_ = lean_usize_of_nat(v_stop_3594_);
v___x_3605_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3592_, v___x_3603_, v___x_3604_, v___x_3595_);
return v___x_3605_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg___boxed(lean_object* v_as_3606_, lean_object* v_start_3607_, lean_object* v_stop_3608_){
_start:
{
lean_object* v_res_3609_; 
v_res_3609_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(v_as_3606_, v_start_3607_, v_stop_3608_);
lean_dec(v_stop_3608_);
lean_dec(v_start_3607_);
lean_dec_ref(v_as_3606_);
return v_res_3609_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(lean_object* v_build_3610_, lean_object* v_env_3611_, lean_object* v_es_3612_){
_start:
{
lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; uint8_t v___x_3617_; 
v___x_3613_ = lean_unsigned_to_nat(0u);
v___x_3614_ = lean_array_get_size(v_es_3612_);
v___x_3615_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(v_es_3612_, v___x_3613_, v___x_3614_);
v___x_3616_ = lean_array_get_size(v___x_3615_);
v___x_3617_ = lean_nat_dec_eq(v___x_3616_, v___x_3613_);
if (v___x_3617_ == 0)
{
lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; 
v___x_3618_ = lean_apply_2(v_build_3610_, v_env_3611_, v___x_3615_);
v___x_3619_ = lean_unsigned_to_nat(1u);
v___x_3620_ = lean_mk_empty_array_with_capacity(v___x_3619_);
v___x_3621_ = lean_array_push(v___x_3620_, v___x_3618_);
return v___x_3621_;
}
else
{
lean_object* v___x_3622_; 
lean_dec_ref(v___x_3615_);
lean_dec_ref(v_env_3611_);
lean_dec(v_build_3610_);
v___x_3622_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0));
return v___x_3622_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4___boxed(lean_object* v_build_3623_, lean_object* v_env_3624_, lean_object* v_es_3625_){
_start:
{
lean_object* v_res_3626_; 
v_res_3626_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3623_, v_env_3624_, v_es_3625_);
lean_dec_ref(v_es_3625_);
return v_res_3626_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__5(lean_object* v_a_3627_, lean_object* v___x_3628_, lean_object* v_build_3629_, lean_object* v_env_3630_, lean_object* v_x_3631_){
_start:
{
lean_object* v_ext_3632_; lean_object* v_toEnvExtension_3633_; lean_object* v_descr_3634_; lean_object* v_asyncMode_3635_; lean_object* v___x_3636_; uint8_t v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; lean_object* v_state_3640_; lean_object* v___x_3641_; lean_object* v_exported_3642_; lean_object* v_server_3643_; lean_object* v_private_3644_; lean_object* v___x_3646_; uint8_t v_isShared_3647_; uint8_t v_isSharedCheck_3654_; 
v_ext_3632_ = lean_ctor_get(v_a_3627_, 1);
v_toEnvExtension_3633_ = lean_ctor_get(v_ext_3632_, 0);
lean_inc_ref(v_toEnvExtension_3633_);
v_descr_3634_ = lean_ctor_get(v_a_3627_, 0);
lean_inc_ref(v_descr_3634_);
lean_dec_ref(v_a_3627_);
v_asyncMode_3635_ = lean_ctor_get(v_toEnvExtension_3633_, 2);
lean_inc(v_asyncMode_3635_);
v___x_3636_ = lean_box(0);
v___x_3637_ = 0;
v___x_3638_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3628_);
v___x_3639_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3638_, v_toEnvExtension_3633_, v_env_3630_, v_asyncMode_3635_, v___x_3636_, v___x_3637_);
lean_dec(v_asyncMode_3635_);
lean_dec_ref(v_toEnvExtension_3633_);
lean_dec_ref(v___x_3638_);
v_state_3640_ = lean_ctor_get(v___x_3639_, 1);
lean_inc(v_state_3640_);
lean_dec(v___x_3639_);
lean_inc_ref(v_env_3630_);
v___x_3641_ = l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(v_descr_3634_, v_env_3630_, v_state_3640_);
v_exported_3642_ = lean_ctor_get(v___x_3641_, 0);
v_server_3643_ = lean_ctor_get(v___x_3641_, 1);
v_private_3644_ = lean_ctor_get(v___x_3641_, 2);
v_isSharedCheck_3654_ = !lean_is_exclusive(v___x_3641_);
if (v_isSharedCheck_3654_ == 0)
{
v___x_3646_ = v___x_3641_;
v_isShared_3647_ = v_isSharedCheck_3654_;
goto v_resetjp_3645_;
}
else
{
lean_inc(v_private_3644_);
lean_inc(v_server_3643_);
lean_inc(v_exported_3642_);
lean_dec(v___x_3641_);
v___x_3646_ = lean_box(0);
v_isShared_3647_ = v_isSharedCheck_3654_;
goto v_resetjp_3645_;
}
v_resetjp_3645_:
{
lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3652_; 
lean_inc_ref_n(v_env_3630_, 2);
lean_inc_n(v_build_3629_, 2);
v___x_3648_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3629_, v_env_3630_, v_exported_3642_);
lean_dec(v_exported_3642_);
v___x_3649_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3629_, v_env_3630_, v_server_3643_);
lean_dec(v_server_3643_);
v___x_3650_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3629_, v_env_3630_, v_private_3644_);
lean_dec(v_private_3644_);
if (v_isShared_3647_ == 0)
{
lean_ctor_set(v___x_3646_, 2, v___x_3650_);
lean_ctor_set(v___x_3646_, 1, v___x_3649_);
lean_ctor_set(v___x_3646_, 0, v___x_3648_);
v___x_3652_ = v___x_3646_;
goto v_reusejp_3651_;
}
else
{
lean_object* v_reuseFailAlloc_3653_; 
v_reuseFailAlloc_3653_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3653_, 0, v___x_3648_);
lean_ctor_set(v_reuseFailAlloc_3653_, 1, v___x_3649_);
lean_ctor_set(v_reuseFailAlloc_3653_, 2, v___x_3650_);
v___x_3652_ = v_reuseFailAlloc_3653_;
goto v_reusejp_3651_;
}
v_reusejp_3651_:
{
return v___x_3652_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6(lean_object* v___x_3655_){
_start:
{
lean_object* v___x_3657_; 
v___x_3657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3657_, 0, v___x_3655_);
return v___x_3657_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6___boxed(lean_object* v___x_3658_, lean_object* v___y_3659_){
_start:
{
lean_object* v_res_3660_; 
v_res_3660_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6(v___x_3658_);
return v_res_3660_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7(lean_object* v___x_3661_, lean_object* v_x_3662_, lean_object* v___y_3663_){
_start:
{
lean_object* v___x_3665_; 
v___x_3665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3665_, 0, v___x_3661_);
return v___x_3665_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7___boxed(lean_object* v___x_3666_, lean_object* v_x_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_){
_start:
{
lean_object* v_res_3670_; 
v_res_3670_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7(v___x_3666_, v_x_3667_, v___y_3668_);
lean_dec_ref(v___y_3668_);
lean_dec_ref(v_x_3667_);
return v_res_3670_;
}
}
static lean_object* _init_l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3(void){
_start:
{
lean_object* v___x_3674_; lean_object* v___x_3675_; 
v___x_3674_ = l_Lean_instInhabitedEnvExtensionState;
v___x_3675_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3674_);
return v___x_3675_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(lean_object* v_descr_3683_, lean_object* v_build_3684_, lean_object* v_addImported_3685_){
_start:
{
lean_object* v_name_3687_; lean_object* v_addEntry_3688_; lean_object* v_addImportedEntry_3689_; lean_object* v_initial_3690_; lean_object* v_finalizeImport_3691_; lean_object* v_exportEntry_x3f_3692_; uint8_t v_trackGen_3693_; uint8_t v_logWrites_3694_; lean_object* v_entryDecl_x3f_3695_; lean_object* v___x_3697_; uint8_t v_isShared_3698_; uint8_t v_isSharedCheck_3738_; 
v_name_3687_ = lean_ctor_get(v_descr_3683_, 0);
v_addEntry_3688_ = lean_ctor_get(v_descr_3683_, 1);
v_addImportedEntry_3689_ = lean_ctor_get(v_descr_3683_, 2);
v_initial_3690_ = lean_ctor_get(v_descr_3683_, 3);
v_finalizeImport_3691_ = lean_ctor_get(v_descr_3683_, 4);
v_exportEntry_x3f_3692_ = lean_ctor_get(v_descr_3683_, 5);
v_trackGen_3693_ = lean_ctor_get_uint8(v_descr_3683_, sizeof(void*)*8);
v_logWrites_3694_ = lean_ctor_get_uint8(v_descr_3683_, sizeof(void*)*8 + 1);
v_entryDecl_x3f_3695_ = lean_ctor_get(v_descr_3683_, 6);
v_isSharedCheck_3738_ = !lean_is_exclusive(v_descr_3683_);
if (v_isSharedCheck_3738_ == 0)
{
lean_object* v_unused_3739_; 
v_unused_3739_ = lean_ctor_get(v_descr_3683_, 7);
lean_dec(v_unused_3739_);
v___x_3697_ = v_descr_3683_;
v_isShared_3698_ = v_isSharedCheck_3738_;
goto v_resetjp_3696_;
}
else
{
lean_inc(v_entryDecl_x3f_3695_);
lean_inc(v_exportEntry_x3f_3692_);
lean_inc(v_finalizeImport_3691_);
lean_inc(v_initial_3690_);
lean_inc(v_addImportedEntry_3689_);
lean_inc(v_addEntry_3688_);
lean_inc(v_name_3687_);
lean_dec(v_descr_3683_);
v___x_3697_ = lean_box(0);
v_isShared_3698_ = v_isSharedCheck_3738_;
goto v_resetjp_3696_;
}
v_resetjp_3696_:
{
lean_object* v___f_3699_; lean_object* v___f_3700_; lean_object* v___f_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v_summaryName_3704_; lean_object* v___f_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3709_; 
v___f_3699_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__0));
v___f_3700_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__1));
v___f_3701_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__2));
v___x_3702_ = lean_obj_once(&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3, &l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3_once, _init_l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3);
v___x_3703_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__5));
lean_inc(v_name_3687_);
v_summaryName_3704_ = l_Lean_Name_append(v_name_3687_, v___x_3703_);
lean_inc(v_initial_3690_);
lean_inc(v_summaryName_3704_);
v___f_3705_ = lean_alloc_closure((void*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___boxed), 7, 4);
lean_closure_set(v___f_3705_, 0, v_summaryName_3704_);
lean_closure_set(v___f_3705_, 1, v___x_3702_);
lean_closure_set(v___f_3705_, 2, v_addImported_3685_);
lean_closure_set(v___f_3705_, 3, v_initial_3690_);
v___x_3706_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0);
v___x_3707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3707_, 0, v___f_3705_);
if (v_isShared_3698_ == 0)
{
lean_ctor_set(v___x_3697_, 7, v___x_3707_);
v___x_3709_ = v___x_3697_;
goto v_reusejp_3708_;
}
else
{
lean_object* v_reuseFailAlloc_3737_; 
v_reuseFailAlloc_3737_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_3737_, 0, v_name_3687_);
lean_ctor_set(v_reuseFailAlloc_3737_, 1, v_addEntry_3688_);
lean_ctor_set(v_reuseFailAlloc_3737_, 2, v_addImportedEntry_3689_);
lean_ctor_set(v_reuseFailAlloc_3737_, 3, v_initial_3690_);
lean_ctor_set(v_reuseFailAlloc_3737_, 4, v_finalizeImport_3691_);
lean_ctor_set(v_reuseFailAlloc_3737_, 5, v_exportEntry_x3f_3692_);
lean_ctor_set(v_reuseFailAlloc_3737_, 6, v_entryDecl_x3f_3695_);
lean_ctor_set(v_reuseFailAlloc_3737_, 7, v___x_3707_);
lean_ctor_set_uint8(v_reuseFailAlloc_3737_, sizeof(void*)*8, v_trackGen_3693_);
lean_ctor_set_uint8(v_reuseFailAlloc_3737_, sizeof(void*)*8 + 1, v_logWrites_3694_);
v___x_3709_ = v_reuseFailAlloc_3737_;
goto v_reusejp_3708_;
}
v_reusejp_3708_:
{
lean_object* v___x_3710_; 
v___x_3710_ = l_Lean_registerSimpleScopedEnvExtension___redArg(v___x_3709_);
if (lean_ptr_tag(v___x_3710_) == 0)
{
lean_object* v_a_3711_; lean_object* v___f_3712_; lean_object* v___f_3713_; lean_object* v___f_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; uint8_t v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; 
v_a_3711_ = lean_ctor_get(v___x_3710_, 0);
lean_inc_n(v_a_3711_, 2);
lean_dec_ref_known(v___x_3710_, 1);
v___f_3712_ = lean_alloc_closure((void*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__5), 5, 3);
lean_closure_set(v___f_3712_, 0, v_a_3711_);
lean_closure_set(v___f_3712_, 1, v___x_3706_);
lean_closure_set(v___f_3712_, 2, v_build_3684_);
v___f_3713_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__6));
v___f_3714_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__7));
v___x_3715_ = lean_box(2);
v___x_3716_ = lean_box(0);
v___x_3717_ = 0;
v___x_3718_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_3718_, 0, v_summaryName_3704_);
lean_ctor_set(v___x_3718_, 1, v___f_3713_);
lean_ctor_set(v___x_3718_, 2, v___f_3714_);
lean_ctor_set(v___x_3718_, 3, v___f_3699_);
lean_ctor_set(v___x_3718_, 4, v___f_3712_);
lean_ctor_set(v___x_3718_, 5, v___f_3700_);
lean_ctor_set(v___x_3718_, 6, v___x_3715_);
lean_ctor_set(v___x_3718_, 7, v___x_3716_);
lean_ctor_set_uint8(v___x_3718_, sizeof(void*)*8, v___x_3717_);
lean_ctor_set_uint8(v___x_3718_, sizeof(void*)*8 + 1, v___x_3717_);
v___x_3719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3719_, 0, v___x_3718_);
lean_ctor_set(v___x_3719_, 1, v___f_3701_);
v___x_3720_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_3719_);
if (lean_ptr_tag(v___x_3720_) == 0)
{
lean_object* v___x_3722_; uint8_t v_isShared_3723_; uint8_t v_isSharedCheck_3727_; 
v_isSharedCheck_3727_ = !lean_is_exclusive(v___x_3720_);
if (v_isSharedCheck_3727_ == 0)
{
lean_object* v_unused_3728_; 
v_unused_3728_ = lean_ctor_get(v___x_3720_, 0);
lean_dec(v_unused_3728_);
v___x_3722_ = v___x_3720_;
v_isShared_3723_ = v_isSharedCheck_3727_;
goto v_resetjp_3721_;
}
else
{
lean_dec(v___x_3720_);
v___x_3722_ = lean_box(0);
v_isShared_3723_ = v_isSharedCheck_3727_;
goto v_resetjp_3721_;
}
v_resetjp_3721_:
{
lean_object* v___x_3725_; 
if (v_isShared_3723_ == 0)
{
lean_ctor_set(v___x_3722_, 0, v_a_3711_);
v___x_3725_ = v___x_3722_;
goto v_reusejp_3724_;
}
else
{
lean_object* v_reuseFailAlloc_3726_; 
v_reuseFailAlloc_3726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3726_, 0, v_a_3711_);
v___x_3725_ = v_reuseFailAlloc_3726_;
goto v_reusejp_3724_;
}
v_reusejp_3724_:
{
return v___x_3725_;
}
}
}
else
{
lean_object* v_a_3729_; lean_object* v___x_3731_; uint8_t v_isShared_3732_; uint8_t v_isSharedCheck_3736_; 
lean_dec(v_a_3711_);
v_a_3729_ = lean_ctor_get(v___x_3720_, 0);
v_isSharedCheck_3736_ = !lean_is_exclusive(v___x_3720_);
if (v_isSharedCheck_3736_ == 0)
{
v___x_3731_ = v___x_3720_;
v_isShared_3732_ = v_isSharedCheck_3736_;
goto v_resetjp_3730_;
}
else
{
lean_inc(v_a_3729_);
lean_dec(v___x_3720_);
v___x_3731_ = lean_box(0);
v_isShared_3732_ = v_isSharedCheck_3736_;
goto v_resetjp_3730_;
}
v_resetjp_3730_:
{
lean_object* v___x_3734_; 
if (v_isShared_3732_ == 0)
{
v___x_3734_ = v___x_3731_;
goto v_reusejp_3733_;
}
else
{
lean_object* v_reuseFailAlloc_3735_; 
v_reuseFailAlloc_3735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3735_, 0, v_a_3729_);
v___x_3734_ = v_reuseFailAlloc_3735_;
goto v_reusejp_3733_;
}
v_reusejp_3733_:
{
return v___x_3734_;
}
}
}
}
else
{
lean_dec(v_summaryName_3704_);
lean_dec(v_build_3684_);
return v___x_3710_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___boxed(lean_object* v_descr_3740_, lean_object* v_build_3741_, lean_object* v_addImported_3742_, lean_object* v_a_3743_){
_start:
{
lean_object* v_res_3744_; 
v_res_3744_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(v_descr_3740_, v_build_3741_, v_addImported_3742_);
return v_res_3744_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries(lean_object* v_00_u03b1_3745_, lean_object* v_00_u03c3_3746_, lean_object* v_00_u03b9_3747_, lean_object* v_descr_3748_, lean_object* v_build_3749_, lean_object* v_addImported_3750_){
_start:
{
lean_object* v___x_3752_; 
v___x_3752_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(v_descr_3748_, v_build_3749_, v_addImported_3750_);
return v___x_3752_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___boxed(lean_object* v_00_u03b1_3753_, lean_object* v_00_u03c3_3754_, lean_object* v_00_u03b9_3755_, lean_object* v_descr_3756_, lean_object* v_build_3757_, lean_object* v_addImported_3758_, lean_object* v_a_3759_){
_start:
{
lean_object* v_res_3760_; 
v_res_3760_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries(v_00_u03b1_3753_, v_00_u03c3_3754_, v_00_u03b9_3755_, v_descr_3756_, v_build_3757_, v_addImported_3758_);
return v_res_3760_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1(lean_object* v_00_u03b1_3761_, lean_object* v_00_u03b9_3762_, lean_object* v___x_3763_, lean_object* v_as_3764_, size_t v_sz_3765_, size_t v_i_3766_, lean_object* v_bs_3767_){
_start:
{
lean_object* v___x_3768_; 
v___x_3768_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(v___x_3763_, v_sz_3765_, v_i_3766_, v_bs_3767_);
return v___x_3768_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___boxed(lean_object* v_00_u03b1_3769_, lean_object* v_00_u03b9_3770_, lean_object* v___x_3771_, lean_object* v_as_3772_, lean_object* v_sz_3773_, lean_object* v_i_3774_, lean_object* v_bs_3775_){
_start:
{
size_t v_sz_boxed_3776_; size_t v_i_boxed_3777_; lean_object* v_res_3778_; 
v_sz_boxed_3776_ = lean_unbox_usize(v_sz_3773_);
lean_dec(v_sz_3773_);
v_i_boxed_3777_ = lean_unbox_usize(v_i_3774_);
lean_dec(v_i_3774_);
v_res_3778_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1(v_00_u03b1_3769_, v_00_u03b9_3770_, v___x_3771_, v_as_3772_, v_sz_boxed_3776_, v_i_boxed_3777_, v_bs_3775_);
lean_dec_ref(v_as_3772_);
lean_dec_ref(v___x_3771_);
return v_res_3778_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2(lean_object* v_00_u03b1_3779_, lean_object* v_as_3780_, lean_object* v_start_3781_, lean_object* v_stop_3782_){
_start:
{
lean_object* v___x_3783_; 
v___x_3783_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(v_as_3780_, v_start_3781_, v_stop_3782_);
return v___x_3783_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___boxed(lean_object* v_00_u03b1_3784_, lean_object* v_as_3785_, lean_object* v_start_3786_, lean_object* v_stop_3787_){
_start:
{
lean_object* v_res_3788_; 
v_res_3788_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2(v_00_u03b1_3784_, v_as_3785_, v_start_3786_, v_stop_3787_);
lean_dec(v_stop_3787_);
lean_dec(v_start_3786_);
lean_dec_ref(v_as_3785_);
return v_res_3788_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2(lean_object* v_00_u03b1_3789_, lean_object* v_as_3790_, size_t v_i_3791_, size_t v_stop_3792_, lean_object* v_b_3793_){
_start:
{
lean_object* v___x_3794_; 
v___x_3794_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3790_, v_i_3791_, v_stop_3792_, v_b_3793_);
return v___x_3794_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___boxed(lean_object* v_00_u03b1_3795_, lean_object* v_as_3796_, lean_object* v_i_3797_, lean_object* v_stop_3798_, lean_object* v_b_3799_){
_start:
{
size_t v_i_boxed_3800_; size_t v_stop_boxed_3801_; lean_object* v_res_3802_; 
v_i_boxed_3800_ = lean_unbox_usize(v_i_3797_);
lean_dec(v_i_3797_);
v_stop_boxed_3801_ = lean_unbox_usize(v_stop_3798_);
lean_dec(v_stop_3798_);
v_res_3802_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2(v_00_u03b1_3795_, v_as_3796_, v_i_boxed_3800_, v_stop_boxed_3801_, v_b_3799_);
lean_dec_ref(v_as_3796_);
return v_res_3802_;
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
