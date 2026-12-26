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
lean_object* lean_array_fget(lean_object*, lean_object*);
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
if (lean_obj_tag(v_t_11_) == 0)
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
if (lean_obj_tag(v___x_134_) == 0)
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
if (lean_obj_tag(v___x_169_) == 0)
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
if (lean_obj_tag(v___x_191_) == 0)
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
if (lean_obj_tag(v_entryDecl_x3f_373_) == 0)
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
else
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
if (lean_obj_tag(v___x_469_) == 0)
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
if (lean_obj_tag(v_x_512_) == 0)
{
lean_object* v___x_513_; 
v___x_513_ = lean_box(0);
return v___x_513_;
}
else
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
if (lean_obj_tag(v_x_566_) == 0)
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
size_t v_x_1059__boxed_592_; lean_object* v_res_593_; 
v_x_1059__boxed_592_ = lean_unbox_usize(v_x_590_);
lean_dec(v_x_590_);
v_res_593_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(v_x_589_, v_x_1059__boxed_592_, v_x_591_);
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
if (lean_obj_tag(v___x_610_) == 0)
{
lean_object* v___x_611_; 
v___x_611_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_map_u2081_608_, v_x_606_);
return v___x_611_;
}
else
{
return v___x_610_;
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
if (lean_obj_tag(v_x_619_) == 0)
{
lean_dec(v_b_618_);
lean_dec(v_a_617_);
return v_x_619_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15___redArg(lean_object* v_x_635_, lean_object* v_x_636_){
_start:
{
if (lean_obj_tag(v_x_636_) == 0)
{
return v_x_635_;
}
else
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
lean_object* v_es_671_; lean_object* v___x_672_; lean_object* v_source_673_; lean_object* v_target_674_; lean_object* v___x_675_; lean_object* v___x_676_; 
v_es_671_ = lean_array_fget(v_source_667_, v_i_666_);
v___x_672_ = lean_box(0);
v_source_673_ = lean_array_fset(v_source_667_, v_i_666_, v___x_672_);
v_target_674_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15___redArg(v_target_668_, v_es_671_);
v___x_675_ = lean_unsigned_to_nat(1u);
v___x_676_ = lean_nat_add(v_i_666_, v___x_675_);
lean_dec(v_i_666_);
v_i_666_ = v___x_676_;
v_source_667_ = v_source_673_;
v_target_668_ = v_target_674_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9___redArg(lean_object* v_data_678_){
_start:
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v_nbuckets_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_679_ = lean_array_get_size(v_data_678_);
v___x_680_ = lean_unsigned_to_nat(2u);
v_nbuckets_681_ = lean_nat_mul(v___x_679_, v___x_680_);
v___x_682_ = lean_unsigned_to_nat(0u);
v___x_683_ = lean_box(0);
v___x_684_ = lean_mk_array(v_nbuckets_681_, v___x_683_);
v___x_685_ = lean_array_propagate_mark(v_data_678_, v___x_684_);
v___x_686_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13___redArg(v___x_682_, v_data_678_, v___x_685_);
return v___x_686_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(lean_object* v_a_687_, lean_object* v_x_688_){
_start:
{
if (lean_obj_tag(v_x_688_) == 0)
{
uint8_t v___x_689_; 
v___x_689_ = 0;
return v___x_689_;
}
else
{
lean_object* v_key_690_; lean_object* v_tail_691_; uint8_t v___x_692_; 
v_key_690_ = lean_ctor_get(v_x_688_, 0);
v_tail_691_ = lean_ctor_get(v_x_688_, 2);
v___x_692_ = lean_name_eq(v_key_690_, v_a_687_);
if (v___x_692_ == 0)
{
v_x_688_ = v_tail_691_;
goto _start;
}
else
{
return v___x_692_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg___boxed(lean_object* v_a_694_, lean_object* v_x_695_){
_start:
{
uint8_t v_res_696_; lean_object* v_r_697_; 
v_res_696_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(v_a_694_, v_x_695_);
lean_dec(v_x_695_);
lean_dec(v_a_694_);
v_r_697_ = lean_box(v_res_696_);
return v_r_697_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4___redArg(lean_object* v_m_698_, lean_object* v_a_699_, lean_object* v_b_700_){
_start:
{
lean_object* v_size_701_; lean_object* v_buckets_702_; lean_object* v___x_704_; uint8_t v_isShared_705_; uint8_t v_isSharedCheck_748_; 
v_size_701_ = lean_ctor_get(v_m_698_, 0);
v_buckets_702_ = lean_ctor_get(v_m_698_, 1);
v_isSharedCheck_748_ = !lean_is_exclusive(v_m_698_);
if (v_isSharedCheck_748_ == 0)
{
v___x_704_ = v_m_698_;
v_isShared_705_ = v_isSharedCheck_748_;
goto v_resetjp_703_;
}
else
{
lean_inc(v_buckets_702_);
lean_inc(v_size_701_);
lean_dec(v_m_698_);
v___x_704_ = lean_box(0);
v_isShared_705_ = v_isSharedCheck_748_;
goto v_resetjp_703_;
}
v_resetjp_703_:
{
lean_object* v___x_706_; uint64_t v___y_708_; 
v___x_706_ = lean_array_get_size(v_buckets_702_);
if (lean_obj_tag(v_a_699_) == 0)
{
uint64_t v___x_746_; 
v___x_746_ = 1723ULL;
v___y_708_ = v___x_746_;
goto v___jp_707_;
}
else
{
uint64_t v_hash_747_; 
v_hash_747_ = lean_ctor_get_uint64(v_a_699_, sizeof(void*)*2);
v___y_708_ = v_hash_747_;
goto v___jp_707_;
}
v___jp_707_:
{
uint64_t v___x_709_; uint64_t v___x_710_; uint64_t v_fold_711_; uint64_t v___x_712_; uint64_t v___x_713_; uint64_t v___x_714_; size_t v___x_715_; size_t v___x_716_; size_t v___x_717_; size_t v___x_718_; size_t v___x_719_; lean_object* v_bkt_720_; uint8_t v___x_721_; 
v___x_709_ = 32ULL;
v___x_710_ = lean_uint64_shift_right(v___y_708_, v___x_709_);
v_fold_711_ = lean_uint64_xor(v___y_708_, v___x_710_);
v___x_712_ = 16ULL;
v___x_713_ = lean_uint64_shift_right(v_fold_711_, v___x_712_);
v___x_714_ = lean_uint64_xor(v_fold_711_, v___x_713_);
v___x_715_ = lean_uint64_to_usize(v___x_714_);
v___x_716_ = lean_usize_of_nat(v___x_706_);
v___x_717_ = ((size_t)1ULL);
v___x_718_ = lean_usize_sub(v___x_716_, v___x_717_);
v___x_719_ = lean_usize_land(v___x_715_, v___x_718_);
v_bkt_720_ = lean_array_uget_borrowed(v_buckets_702_, v___x_719_);
v___x_721_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(v_a_699_, v_bkt_720_);
if (v___x_721_ == 0)
{
lean_object* v___x_722_; lean_object* v_size_x27_723_; lean_object* v___x_724_; lean_object* v_buckets_x27_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; uint8_t v___x_731_; 
v___x_722_ = lean_unsigned_to_nat(1u);
v_size_x27_723_ = lean_nat_add(v_size_701_, v___x_722_);
lean_dec(v_size_701_);
lean_inc(v_bkt_720_);
v___x_724_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_724_, 0, v_a_699_);
lean_ctor_set(v___x_724_, 1, v_b_700_);
lean_ctor_set(v___x_724_, 2, v_bkt_720_);
v_buckets_x27_725_ = lean_array_uset(v_buckets_702_, v___x_719_, v___x_724_);
v___x_726_ = lean_unsigned_to_nat(4u);
v___x_727_ = lean_nat_mul(v_size_x27_723_, v___x_726_);
v___x_728_ = lean_unsigned_to_nat(3u);
v___x_729_ = lean_nat_div(v___x_727_, v___x_728_);
lean_dec(v___x_727_);
v___x_730_ = lean_array_get_size(v_buckets_x27_725_);
v___x_731_ = lean_nat_dec_le(v___x_729_, v___x_730_);
lean_dec(v___x_729_);
if (v___x_731_ == 0)
{
lean_object* v_val_732_; lean_object* v___x_734_; 
v_val_732_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9___redArg(v_buckets_x27_725_);
if (v_isShared_705_ == 0)
{
lean_ctor_set(v___x_704_, 1, v_val_732_);
lean_ctor_set(v___x_704_, 0, v_size_x27_723_);
v___x_734_ = v___x_704_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v_size_x27_723_);
lean_ctor_set(v_reuseFailAlloc_735_, 1, v_val_732_);
v___x_734_ = v_reuseFailAlloc_735_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
return v___x_734_;
}
}
else
{
lean_object* v___x_737_; 
if (v_isShared_705_ == 0)
{
lean_ctor_set(v___x_704_, 1, v_buckets_x27_725_);
lean_ctor_set(v___x_704_, 0, v_size_x27_723_);
v___x_737_ = v___x_704_;
goto v_reusejp_736_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v_size_x27_723_);
lean_ctor_set(v_reuseFailAlloc_738_, 1, v_buckets_x27_725_);
v___x_737_ = v_reuseFailAlloc_738_;
goto v_reusejp_736_;
}
v_reusejp_736_:
{
return v___x_737_;
}
}
}
else
{
lean_object* v___x_739_; lean_object* v_buckets_x27_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_744_; 
lean_inc(v_bkt_720_);
v___x_739_ = lean_box(0);
v_buckets_x27_740_ = lean_array_uset(v_buckets_702_, v___x_719_, v___x_739_);
v___x_741_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(v_a_699_, v_b_700_, v_bkt_720_);
v___x_742_ = lean_array_uset(v_buckets_x27_740_, v___x_719_, v___x_741_);
if (v_isShared_705_ == 0)
{
lean_ctor_set(v___x_704_, 1, v___x_742_);
v___x_744_ = v___x_704_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v_size_701_);
lean_ctor_set(v_reuseFailAlloc_745_, 1, v___x_742_);
v___x_744_ = v_reuseFailAlloc_745_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
return v___x_744_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10___redArg(lean_object* v_x_749_, lean_object* v_x_750_, lean_object* v_x_751_, lean_object* v_x_752_){
_start:
{
lean_object* v_ks_753_; lean_object* v_vs_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_778_; 
v_ks_753_ = lean_ctor_get(v_x_749_, 0);
v_vs_754_ = lean_ctor_get(v_x_749_, 1);
v_isSharedCheck_778_ = !lean_is_exclusive(v_x_749_);
if (v_isSharedCheck_778_ == 0)
{
v___x_756_ = v_x_749_;
v_isShared_757_ = v_isSharedCheck_778_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_vs_754_);
lean_inc(v_ks_753_);
lean_dec(v_x_749_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_778_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_758_; uint8_t v___x_759_; 
v___x_758_ = lean_array_get_size(v_ks_753_);
v___x_759_ = lean_nat_dec_lt(v_x_750_, v___x_758_);
if (v___x_759_ == 0)
{
lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_763_; 
lean_dec(v_x_750_);
v___x_760_ = lean_array_push(v_ks_753_, v_x_751_);
v___x_761_ = lean_array_push(v_vs_754_, v_x_752_);
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 1, v___x_761_);
lean_ctor_set(v___x_756_, 0, v___x_760_);
v___x_763_ = v___x_756_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v___x_760_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v___x_761_);
v___x_763_ = v_reuseFailAlloc_764_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
return v___x_763_;
}
}
else
{
lean_object* v_k_x27_765_; uint8_t v___x_766_; 
v_k_x27_765_ = lean_array_fget_borrowed(v_ks_753_, v_x_750_);
v___x_766_ = lean_name_eq(v_x_751_, v_k_x27_765_);
if (v___x_766_ == 0)
{
lean_object* v___x_768_; 
if (v_isShared_757_ == 0)
{
v___x_768_ = v___x_756_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_ks_753_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v_vs_754_);
v___x_768_ = v_reuseFailAlloc_772_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
lean_object* v___x_769_; lean_object* v___x_770_; 
v___x_769_ = lean_unsigned_to_nat(1u);
v___x_770_ = lean_nat_add(v_x_750_, v___x_769_);
lean_dec(v_x_750_);
v_x_749_ = v___x_768_;
v_x_750_ = v___x_770_;
goto _start;
}
}
else
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_776_; 
v___x_773_ = lean_array_fset(v_ks_753_, v_x_750_, v_x_751_);
v___x_774_ = lean_array_fset(v_vs_754_, v_x_750_, v_x_752_);
lean_dec(v_x_750_);
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 1, v___x_774_);
lean_ctor_set(v___x_756_, 0, v___x_773_);
v___x_776_ = v___x_756_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v___x_773_);
lean_ctor_set(v_reuseFailAlloc_777_, 1, v___x_774_);
v___x_776_ = v_reuseFailAlloc_777_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
return v___x_776_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8___redArg(lean_object* v_n_779_, lean_object* v_k_780_, lean_object* v_v_781_){
_start:
{
lean_object* v___x_782_; lean_object* v___x_783_; 
v___x_782_ = lean_unsigned_to_nat(0u);
v___x_783_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10___redArg(v_n_779_, v___x_782_, v_k_780_, v_v_781_);
return v___x_783_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_784_; 
v___x_784_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(lean_object* v_x_785_, size_t v_x_786_, size_t v_x_787_, lean_object* v_x_788_, lean_object* v_x_789_){
_start:
{
if (lean_obj_tag(v_x_785_) == 0)
{
lean_object* v_es_790_; size_t v___x_791_; size_t v___x_792_; lean_object* v_j_793_; lean_object* v___x_794_; uint8_t v___x_795_; 
v_es_790_ = lean_ctor_get(v_x_785_, 0);
v___x_791_ = ((size_t)31ULL);
v___x_792_ = lean_usize_land(v_x_786_, v___x_791_);
v_j_793_ = lean_usize_to_nat(v___x_792_);
v___x_794_ = lean_array_get_size(v_es_790_);
v___x_795_ = lean_nat_dec_lt(v_j_793_, v___x_794_);
if (v___x_795_ == 0)
{
lean_dec(v_j_793_);
lean_dec(v_x_789_);
lean_dec(v_x_788_);
return v_x_785_;
}
else
{
lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_834_; 
lean_inc_ref(v_es_790_);
v_isSharedCheck_834_ = !lean_is_exclusive(v_x_785_);
if (v_isSharedCheck_834_ == 0)
{
lean_object* v_unused_835_; 
v_unused_835_ = lean_ctor_get(v_x_785_, 0);
lean_dec(v_unused_835_);
v___x_797_ = v_x_785_;
v_isShared_798_ = v_isSharedCheck_834_;
goto v_resetjp_796_;
}
else
{
lean_dec(v_x_785_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_834_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v_v_799_; lean_object* v___x_800_; lean_object* v_xs_x27_801_; lean_object* v___y_803_; 
v_v_799_ = lean_array_fget(v_es_790_, v_j_793_);
v___x_800_ = lean_box(0);
v_xs_x27_801_ = lean_array_fset(v_es_790_, v_j_793_, v___x_800_);
switch(lean_obj_tag(v_v_799_))
{
case 0:
{
lean_object* v_key_808_; lean_object* v_val_809_; lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_819_; 
v_key_808_ = lean_ctor_get(v_v_799_, 0);
v_val_809_ = lean_ctor_get(v_v_799_, 1);
v_isSharedCheck_819_ = !lean_is_exclusive(v_v_799_);
if (v_isSharedCheck_819_ == 0)
{
v___x_811_ = v_v_799_;
v_isShared_812_ = v_isSharedCheck_819_;
goto v_resetjp_810_;
}
else
{
lean_inc(v_val_809_);
lean_inc(v_key_808_);
lean_dec(v_v_799_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_819_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
uint8_t v___x_813_; 
v___x_813_ = lean_name_eq(v_x_788_, v_key_808_);
if (v___x_813_ == 0)
{
lean_object* v___x_814_; lean_object* v___x_815_; 
lean_del_object(v___x_811_);
v___x_814_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_808_, v_val_809_, v_x_788_, v_x_789_);
v___x_815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_815_, 0, v___x_814_);
v___y_803_ = v___x_815_;
goto v___jp_802_;
}
else
{
lean_object* v___x_817_; 
lean_dec(v_val_809_);
lean_dec(v_key_808_);
if (v_isShared_812_ == 0)
{
lean_ctor_set(v___x_811_, 1, v_x_789_);
lean_ctor_set(v___x_811_, 0, v_x_788_);
v___x_817_ = v___x_811_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_818_; 
v_reuseFailAlloc_818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_818_, 0, v_x_788_);
lean_ctor_set(v_reuseFailAlloc_818_, 1, v_x_789_);
v___x_817_ = v_reuseFailAlloc_818_;
goto v_reusejp_816_;
}
v_reusejp_816_:
{
v___y_803_ = v___x_817_;
goto v___jp_802_;
}
}
}
}
case 1:
{
lean_object* v_node_820_; lean_object* v___x_822_; uint8_t v_isShared_823_; uint8_t v_isSharedCheck_832_; 
v_node_820_ = lean_ctor_get(v_v_799_, 0);
v_isSharedCheck_832_ = !lean_is_exclusive(v_v_799_);
if (v_isSharedCheck_832_ == 0)
{
v___x_822_ = v_v_799_;
v_isShared_823_ = v_isSharedCheck_832_;
goto v_resetjp_821_;
}
else
{
lean_inc(v_node_820_);
lean_dec(v_v_799_);
v___x_822_ = lean_box(0);
v_isShared_823_ = v_isSharedCheck_832_;
goto v_resetjp_821_;
}
v_resetjp_821_:
{
size_t v___x_824_; size_t v___x_825_; size_t v___x_826_; size_t v___x_827_; lean_object* v___x_828_; lean_object* v___x_830_; 
v___x_824_ = ((size_t)5ULL);
v___x_825_ = lean_usize_shift_right(v_x_786_, v___x_824_);
v___x_826_ = ((size_t)1ULL);
v___x_827_ = lean_usize_add(v_x_787_, v___x_826_);
v___x_828_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_node_820_, v___x_825_, v___x_827_, v_x_788_, v_x_789_);
if (v_isShared_823_ == 0)
{
lean_ctor_set(v___x_822_, 0, v___x_828_);
v___x_830_ = v___x_822_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v___x_828_);
v___x_830_ = v_reuseFailAlloc_831_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
v___y_803_ = v___x_830_;
goto v___jp_802_;
}
}
}
default: 
{
lean_object* v___x_833_; 
v___x_833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_833_, 0, v_x_788_);
lean_ctor_set(v___x_833_, 1, v_x_789_);
v___y_803_ = v___x_833_;
goto v___jp_802_;
}
}
v___jp_802_:
{
lean_object* v___x_804_; lean_object* v___x_806_; 
v___x_804_ = lean_array_fset(v_xs_x27_801_, v_j_793_, v___y_803_);
lean_dec(v_j_793_);
if (v_isShared_798_ == 0)
{
lean_ctor_set(v___x_797_, 0, v___x_804_);
v___x_806_ = v___x_797_;
goto v_reusejp_805_;
}
else
{
lean_object* v_reuseFailAlloc_807_; 
v_reuseFailAlloc_807_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_807_, 0, v___x_804_);
v___x_806_ = v_reuseFailAlloc_807_;
goto v_reusejp_805_;
}
v_reusejp_805_:
{
return v___x_806_;
}
}
}
}
}
else
{
lean_object* v_ks_836_; lean_object* v_vs_837_; lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_855_; 
v_ks_836_ = lean_ctor_get(v_x_785_, 0);
v_vs_837_ = lean_ctor_get(v_x_785_, 1);
v_isSharedCheck_855_ = !lean_is_exclusive(v_x_785_);
if (v_isSharedCheck_855_ == 0)
{
v___x_839_ = v_x_785_;
v_isShared_840_ = v_isSharedCheck_855_;
goto v_resetjp_838_;
}
else
{
lean_inc(v_vs_837_);
lean_inc(v_ks_836_);
lean_dec(v_x_785_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_855_;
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
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_ks_836_);
lean_ctor_set(v_reuseFailAlloc_854_, 1, v_vs_837_);
v___x_842_ = v_reuseFailAlloc_854_;
goto v_reusejp_841_;
}
v_reusejp_841_:
{
lean_object* v_newNode_843_; size_t v___x_844_; uint8_t v___x_845_; 
v_newNode_843_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8___redArg(v___x_842_, v_x_788_, v_x_789_);
v___x_844_ = ((size_t)7ULL);
v___x_845_ = lean_usize_dec_le(v___x_844_, v_x_787_);
if (v___x_845_ == 0)
{
lean_object* v___x_846_; lean_object* v___x_847_; uint8_t v___x_848_; 
v___x_846_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_843_);
v___x_847_ = lean_unsigned_to_nat(4u);
v___x_848_ = lean_nat_dec_lt(v___x_846_, v___x_847_);
lean_dec(v___x_846_);
if (v___x_848_ == 0)
{
lean_object* v_ks_849_; lean_object* v_vs_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; 
v_ks_849_ = lean_ctor_get(v_newNode_843_, 0);
lean_inc_ref(v_ks_849_);
v_vs_850_ = lean_ctor_get(v_newNode_843_, 1);
lean_inc_ref(v_vs_850_);
lean_dec_ref(v_newNode_843_);
v___x_851_ = lean_unsigned_to_nat(0u);
v___x_852_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___closed__0);
v___x_853_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(v_x_787_, v_ks_849_, v_vs_850_, v___x_851_, v___x_852_);
lean_dec_ref(v_vs_850_);
lean_dec_ref(v_ks_849_);
return v___x_853_;
}
else
{
return v_newNode_843_;
}
}
else
{
return v_newNode_843_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(size_t v_depth_856_, lean_object* v_keys_857_, lean_object* v_vals_858_, lean_object* v_i_859_, lean_object* v_entries_860_){
_start:
{
lean_object* v___x_861_; uint8_t v___x_862_; 
v___x_861_ = lean_array_get_size(v_keys_857_);
v___x_862_ = lean_nat_dec_lt(v_i_859_, v___x_861_);
if (v___x_862_ == 0)
{
lean_dec(v_i_859_);
return v_entries_860_;
}
else
{
lean_object* v_k_863_; lean_object* v_v_864_; uint64_t v___y_866_; 
v_k_863_ = lean_array_fget_borrowed(v_keys_857_, v_i_859_);
v_v_864_ = lean_array_fget_borrowed(v_vals_858_, v_i_859_);
if (lean_obj_tag(v_k_863_) == 0)
{
uint64_t v___x_877_; 
v___x_877_ = 1723ULL;
v___y_866_ = v___x_877_;
goto v___jp_865_;
}
else
{
uint64_t v_hash_878_; 
v_hash_878_ = lean_ctor_get_uint64(v_k_863_, sizeof(void*)*2);
v___y_866_ = v_hash_878_;
goto v___jp_865_;
}
v___jp_865_:
{
size_t v_h_867_; size_t v___x_868_; lean_object* v___x_869_; size_t v___x_870_; size_t v___x_871_; size_t v___x_872_; size_t v_h_873_; lean_object* v___x_874_; lean_object* v___x_875_; 
v_h_867_ = lean_uint64_to_usize(v___y_866_);
v___x_868_ = ((size_t)5ULL);
v___x_869_ = lean_unsigned_to_nat(1u);
v___x_870_ = ((size_t)1ULL);
v___x_871_ = lean_usize_sub(v_depth_856_, v___x_870_);
v___x_872_ = lean_usize_mul(v___x_868_, v___x_871_);
v_h_873_ = lean_usize_shift_right(v_h_867_, v___x_872_);
v___x_874_ = lean_nat_add(v_i_859_, v___x_869_);
lean_dec(v_i_859_);
lean_inc(v_v_864_);
lean_inc(v_k_863_);
v___x_875_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_entries_860_, v_h_873_, v_depth_856_, v_k_863_, v_v_864_);
v_i_859_ = v___x_874_;
v_entries_860_ = v___x_875_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg___boxed(lean_object* v_depth_879_, lean_object* v_keys_880_, lean_object* v_vals_881_, lean_object* v_i_882_, lean_object* v_entries_883_){
_start:
{
size_t v_depth_boxed_884_; lean_object* v_res_885_; 
v_depth_boxed_884_ = lean_unbox_usize(v_depth_879_);
lean_dec(v_depth_879_);
v_res_885_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(v_depth_boxed_884_, v_keys_880_, v_vals_881_, v_i_882_, v_entries_883_);
lean_dec_ref(v_vals_881_);
lean_dec_ref(v_keys_880_);
return v_res_885_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_x_886_, lean_object* v_x_887_, lean_object* v_x_888_, lean_object* v_x_889_, lean_object* v_x_890_){
_start:
{
size_t v_x_1435__boxed_891_; size_t v_x_1436__boxed_892_; lean_object* v_res_893_; 
v_x_1435__boxed_891_ = lean_unbox_usize(v_x_887_);
lean_dec(v_x_887_);
v_x_1436__boxed_892_ = lean_unbox_usize(v_x_888_);
lean_dec(v_x_888_);
v_res_893_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_x_886_, v_x_1435__boxed_891_, v_x_1436__boxed_892_, v_x_889_, v_x_890_);
return v_res_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3___redArg(lean_object* v_x_894_, lean_object* v_x_895_, lean_object* v_x_896_){
_start:
{
uint64_t v___y_898_; 
if (lean_obj_tag(v_x_895_) == 0)
{
uint64_t v___x_902_; 
v___x_902_ = 1723ULL;
v___y_898_ = v___x_902_;
goto v___jp_897_;
}
else
{
uint64_t v_hash_903_; 
v_hash_903_ = lean_ctor_get_uint64(v_x_895_, sizeof(void*)*2);
v___y_898_ = v_hash_903_;
goto v___jp_897_;
}
v___jp_897_:
{
size_t v___x_899_; size_t v___x_900_; lean_object* v___x_901_; 
v___x_899_ = lean_uint64_to_usize(v___y_898_);
v___x_900_ = ((size_t)1ULL);
v___x_901_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_x_894_, v___x_899_, v___x_900_, v_x_895_, v_x_896_);
return v___x_901_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(lean_object* v_x_904_, lean_object* v_x_905_, lean_object* v_x_906_){
_start:
{
uint8_t v_stage_u2081_907_; 
v_stage_u2081_907_ = lean_ctor_get_uint8(v_x_904_, sizeof(void*)*2);
if (v_stage_u2081_907_ == 0)
{
lean_object* v_map_u2081_908_; lean_object* v_map_u2082_909_; lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_917_; 
v_map_u2081_908_ = lean_ctor_get(v_x_904_, 0);
v_map_u2082_909_ = lean_ctor_get(v_x_904_, 1);
v_isSharedCheck_917_ = !lean_is_exclusive(v_x_904_);
if (v_isSharedCheck_917_ == 0)
{
v___x_911_ = v_x_904_;
v_isShared_912_ = v_isSharedCheck_917_;
goto v_resetjp_910_;
}
else
{
lean_inc(v_map_u2082_909_);
lean_inc(v_map_u2081_908_);
lean_dec(v_x_904_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_917_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
lean_object* v___x_913_; lean_object* v___x_915_; 
v___x_913_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3___redArg(v_map_u2082_909_, v_x_905_, v_x_906_);
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 1, v___x_913_);
v___x_915_ = v___x_911_;
goto v_reusejp_914_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v_map_u2081_908_);
lean_ctor_set(v_reuseFailAlloc_916_, 1, v___x_913_);
lean_ctor_set_uint8(v_reuseFailAlloc_916_, sizeof(void*)*2, v_stage_u2081_907_);
v___x_915_ = v_reuseFailAlloc_916_;
goto v_reusejp_914_;
}
v_reusejp_914_:
{
return v___x_915_;
}
}
}
else
{
lean_object* v_map_u2081_918_; lean_object* v_map_u2082_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_927_; 
v_map_u2081_918_ = lean_ctor_get(v_x_904_, 0);
v_map_u2082_919_ = lean_ctor_get(v_x_904_, 1);
v_isSharedCheck_927_ = !lean_is_exclusive(v_x_904_);
if (v_isSharedCheck_927_ == 0)
{
v___x_921_ = v_x_904_;
v_isShared_922_ = v_isSharedCheck_927_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_map_u2082_919_);
lean_inc(v_map_u2081_918_);
lean_dec(v_x_904_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_927_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
lean_object* v___x_923_; lean_object* v___x_925_; 
v___x_923_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4___redArg(v_map_u2081_918_, v_x_905_, v_x_906_);
if (v_isShared_922_ == 0)
{
lean_ctor_set(v___x_921_, 0, v___x_923_);
v___x_925_ = v___x_921_;
goto v_reusejp_924_;
}
else
{
lean_object* v_reuseFailAlloc_926_; 
v_reuseFailAlloc_926_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_926_, 0, v___x_923_);
lean_ctor_set(v_reuseFailAlloc_926_, 1, v_map_u2082_919_);
lean_ctor_set_uint8(v_reuseFailAlloc_926_, sizeof(void*)*2, v_stage_u2081_907_);
v___x_925_ = v_reuseFailAlloc_926_;
goto v_reusejp_924_;
}
v_reusejp_924_:
{
return v___x_925_;
}
}
}
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0(void){
_start:
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_928_ = lean_unsigned_to_nat(32u);
v___x_929_ = lean_mk_empty_array_with_capacity(v___x_928_);
v___x_930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_930_, 0, v___x_929_);
return v___x_930_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1(void){
_start:
{
size_t v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_931_ = ((size_t)5ULL);
v___x_932_ = lean_unsigned_to_nat(0u);
v___x_933_ = lean_unsigned_to_nat(32u);
v___x_934_ = lean_mk_empty_array_with_capacity(v___x_933_);
v___x_935_ = lean_obj_once(&l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0, &l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__0);
v___x_936_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_936_, 0, v___x_935_);
lean_ctor_set(v___x_936_, 1, v___x_934_);
lean_ctor_set(v___x_936_, 2, v___x_932_);
lean_ctor_set(v___x_936_, 3, v___x_932_);
lean_ctor_set_usize(v___x_936_, 4, v___x_931_);
return v___x_936_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(lean_object* v_scopedEntries_937_, lean_object* v_ns_938_, lean_object* v_b_939_){
_start:
{
lean_object* v___x_940_; 
v___x_940_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_scopedEntries_937_, v_ns_938_);
if (lean_obj_tag(v___x_940_) == 0)
{
lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_941_ = lean_obj_once(&l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1, &l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg___closed__1);
v___x_942_ = l_Lean_PersistentArray_push___redArg(v___x_941_, v_b_939_);
v___x_943_ = l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(v_scopedEntries_937_, v_ns_938_, v___x_942_);
return v___x_943_;
}
else
{
lean_object* v_val_944_; lean_object* v___x_945_; lean_object* v___x_946_; 
v_val_944_ = lean_ctor_get(v___x_940_, 0);
lean_inc(v_val_944_);
lean_dec_ref_known(v___x_940_, 1);
v___x_945_ = l_Lean_PersistentArray_push___redArg(v_val_944_, v_b_939_);
v___x_946_ = l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(v_scopedEntries_937_, v_ns_938_, v___x_945_);
return v___x_946_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_ScopedEntries_insert(lean_object* v_00_u03b2_947_, lean_object* v_scopedEntries_948_, lean_object* v_ns_949_, lean_object* v_b_950_){
_start:
{
lean_object* v___x_951_; 
v___x_951_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_scopedEntries_948_, v_ns_949_, v_b_950_);
return v___x_951_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0(lean_object* v_00_u03b2_952_, lean_object* v_x_953_, lean_object* v_x_954_){
_start:
{
lean_object* v___x_955_; 
v___x_955_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_x_953_, v_x_954_);
return v___x_955_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___boxed(lean_object* v_00_u03b2_956_, lean_object* v_x_957_, lean_object* v_x_958_){
_start:
{
lean_object* v_res_959_; 
v_res_959_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0(v_00_u03b2_956_, v_x_957_, v_x_958_);
lean_dec(v_x_958_);
lean_dec_ref(v_x_957_);
return v_res_959_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1(lean_object* v_00_u03b2_960_, lean_object* v_x_961_, lean_object* v_x_962_, lean_object* v_x_963_){
_start:
{
lean_object* v___x_964_; 
v___x_964_ = l_Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1___redArg(v_x_961_, v_x_962_, v_x_963_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0(lean_object* v_00_u03b2_965_, lean_object* v_x_966_, lean_object* v_x_967_){
_start:
{
lean_object* v___x_968_; 
v___x_968_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___redArg(v_x_966_, v_x_967_);
return v___x_968_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_969_, lean_object* v_x_970_, lean_object* v_x_971_){
_start:
{
lean_object* v_res_972_; 
v_res_972_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0(v_00_u03b2_969_, v_x_970_, v_x_971_);
lean_dec(v_x_971_);
lean_dec_ref(v_x_970_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1(lean_object* v_00_u03b2_973_, lean_object* v_m_974_, lean_object* v_a_975_){
_start:
{
lean_object* v___x_976_; 
v___x_976_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___redArg(v_m_974_, v_a_975_);
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1___boxed(lean_object* v_00_u03b2_977_, lean_object* v_m_978_, lean_object* v_a_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1(v_00_u03b2_977_, v_m_978_, v_a_979_);
lean_dec(v_a_979_);
lean_dec_ref(v_m_978_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3(lean_object* v_00_u03b2_981_, lean_object* v_x_982_, lean_object* v_x_983_, lean_object* v_x_984_){
_start:
{
lean_object* v___x_985_; 
v___x_985_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3___redArg(v_x_982_, v_x_983_, v_x_984_);
return v___x_985_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4(lean_object* v_00_u03b2_986_, lean_object* v_m_987_, lean_object* v_a_988_, lean_object* v_b_989_){
_start:
{
lean_object* v___x_990_; 
v___x_990_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4___redArg(v_m_987_, v_a_988_, v_b_989_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_991_, lean_object* v_x_992_, size_t v_x_993_, lean_object* v_x_994_){
_start:
{
lean_object* v___x_995_; 
v___x_995_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___redArg(v_x_992_, v_x_993_, v_x_994_);
return v___x_995_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_996_, lean_object* v_x_997_, lean_object* v_x_998_, lean_object* v_x_999_){
_start:
{
size_t v_x_1736__boxed_1000_; lean_object* v_res_1001_; 
v_x_1736__boxed_1000_ = lean_unbox_usize(v_x_998_);
lean_dec(v_x_998_);
v_res_1001_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1(v_00_u03b2_996_, v_x_997_, v_x_1736__boxed_1000_, v_x_999_);
lean_dec(v_x_999_);
lean_dec_ref(v_x_997_);
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1002_, lean_object* v_a_1003_, lean_object* v_x_1004_){
_start:
{
lean_object* v___x_1005_; 
v___x_1005_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___redArg(v_a_1003_, v_x_1004_);
return v___x_1005_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1006_, lean_object* v_a_1007_, lean_object* v_x_1008_){
_start:
{
lean_object* v_res_1009_; 
v_res_1009_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__1_spec__3(v_00_u03b2_1006_, v_a_1007_, v_x_1008_);
lean_dec(v_x_1008_);
lean_dec(v_a_1007_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_1010_, lean_object* v_x_1011_, size_t v_x_1012_, size_t v_x_1013_, lean_object* v_x_1014_, lean_object* v_x_1015_){
_start:
{
lean_object* v___x_1016_; 
v___x_1016_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___redArg(v_x_1011_, v_x_1012_, v_x_1013_, v_x_1014_, v_x_1015_);
return v___x_1016_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b2_1017_, lean_object* v_x_1018_, lean_object* v_x_1019_, lean_object* v_x_1020_, lean_object* v_x_1021_, lean_object* v_x_1022_){
_start:
{
size_t v_x_1752__boxed_1023_; size_t v_x_1753__boxed_1024_; lean_object* v_res_1025_; 
v_x_1752__boxed_1023_ = lean_unbox_usize(v_x_1019_);
lean_dec(v_x_1019_);
v_x_1753__boxed_1024_ = lean_unbox_usize(v_x_1020_);
lean_dec(v_x_1020_);
v_res_1025_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6(v_00_u03b2_1017_, v_x_1018_, v_x_1752__boxed_1023_, v_x_1753__boxed_1024_, v_x_1021_, v_x_1022_);
return v_res_1025_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8(lean_object* v_00_u03b2_1026_, lean_object* v_a_1027_, lean_object* v_x_1028_){
_start:
{
uint8_t v___x_1029_; 
v___x_1029_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___redArg(v_a_1027_, v_x_1028_);
return v___x_1029_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8___boxed(lean_object* v_00_u03b2_1030_, lean_object* v_a_1031_, lean_object* v_x_1032_){
_start:
{
uint8_t v_res_1033_; lean_object* v_r_1034_; 
v_res_1033_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__8(v_00_u03b2_1030_, v_a_1031_, v_x_1032_);
lean_dec(v_x_1032_);
lean_dec(v_a_1031_);
v_r_1034_ = lean_box(v_res_1033_);
return v_r_1034_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9(lean_object* v_00_u03b2_1035_, lean_object* v_data_1036_){
_start:
{
lean_object* v___x_1037_; 
v___x_1037_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9___redArg(v_data_1036_);
return v___x_1037_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10(lean_object* v_00_u03b2_1038_, lean_object* v_a_1039_, lean_object* v_b_1040_, lean_object* v_x_1041_){
_start:
{
lean_object* v___x_1042_; 
v___x_1042_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__10___redArg(v_a_1039_, v_b_1040_, v_x_1041_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1043_, lean_object* v_keys_1044_, lean_object* v_vals_1045_, lean_object* v_heq_1046_, lean_object* v_i_1047_, lean_object* v_k_1048_){
_start:
{
lean_object* v___x_1049_; 
v___x_1049_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___redArg(v_keys_1044_, v_vals_1045_, v_i_1047_, v_k_1048_);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1050_, lean_object* v_keys_1051_, lean_object* v_vals_1052_, lean_object* v_heq_1053_, lean_object* v_i_1054_, lean_object* v_k_1055_){
_start:
{
lean_object* v_res_1056_; 
v_res_1056_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_1050_, v_keys_1051_, v_vals_1052_, v_heq_1053_, v_i_1054_, v_k_1055_);
lean_dec(v_k_1055_);
lean_dec_ref(v_vals_1052_);
lean_dec_ref(v_keys_1051_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8(lean_object* v_00_u03b2_1057_, lean_object* v_n_1058_, lean_object* v_k_1059_, lean_object* v_v_1060_){
_start:
{
lean_object* v___x_1061_; 
v___x_1061_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8___redArg(v_n_1058_, v_k_1059_, v_v_1060_);
return v___x_1061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9(lean_object* v_00_u03b2_1062_, size_t v_depth_1063_, lean_object* v_keys_1064_, lean_object* v_vals_1065_, lean_object* v_heq_1066_, lean_object* v_i_1067_, lean_object* v_entries_1068_){
_start:
{
lean_object* v___x_1069_; 
v___x_1069_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___redArg(v_depth_1063_, v_keys_1064_, v_vals_1065_, v_i_1067_, v_entries_1068_);
return v___x_1069_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9___boxed(lean_object* v_00_u03b2_1070_, lean_object* v_depth_1071_, lean_object* v_keys_1072_, lean_object* v_vals_1073_, lean_object* v_heq_1074_, lean_object* v_i_1075_, lean_object* v_entries_1076_){
_start:
{
size_t v_depth_boxed_1077_; lean_object* v_res_1078_; 
v_depth_boxed_1077_ = lean_unbox_usize(v_depth_1071_);
lean_dec(v_depth_1071_);
v_res_1078_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__9(v_00_u03b2_1070_, v_depth_boxed_1077_, v_keys_1072_, v_vals_1073_, v_heq_1074_, v_i_1075_, v_entries_1076_);
lean_dec_ref(v_vals_1073_);
lean_dec_ref(v_keys_1072_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13(lean_object* v_00_u03b2_1079_, lean_object* v_i_1080_, lean_object* v_source_1081_, lean_object* v_target_1082_){
_start:
{
lean_object* v___x_1083_; 
v___x_1083_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13___redArg(v_i_1080_, v_source_1081_, v_target_1082_);
return v___x_1083_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10(lean_object* v_00_u03b2_1084_, lean_object* v_x_1085_, lean_object* v_x_1086_, lean_object* v_x_1087_, lean_object* v_x_1088_){
_start:
{
lean_object* v___x_1089_; 
v___x_1089_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__3_spec__6_spec__8_spec__10___redArg(v_x_1085_, v_x_1086_, v_x_1087_, v_x_1088_);
return v___x_1089_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15(lean_object* v_00_u03b2_1090_, lean_object* v_x_1091_, lean_object* v_x_1092_){
_start:
{
lean_object* v___x_1093_; 
v___x_1093_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__1_spec__4_spec__9_spec__13_spec__15___redArg(v_x_1091_, v_x_1092_);
return v___x_1093_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(lean_object* v_descr_1094_, lean_object* v_a_1095_, lean_object* v_as_1096_, size_t v_sz_1097_, size_t v_i_1098_, lean_object* v_b_1099_, lean_object* v___y_1100_){
_start:
{
lean_object* v_a_1103_; uint8_t v___x_1107_; 
v___x_1107_ = lean_usize_dec_lt(v_i_1098_, v_sz_1097_);
if (v___x_1107_ == 0)
{
lean_object* v___x_1108_; 
lean_dec(v_a_1095_);
lean_dec_ref(v_descr_1094_);
v___x_1108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1108_, 0, v_b_1099_);
return v___x_1108_;
}
else
{
lean_object* v_a_1109_; 
v_a_1109_ = lean_array_uget_borrowed(v_as_1096_, v_i_1098_);
if (lean_obj_tag(v_a_1109_) == 1)
{
lean_object* v_a_1110_; lean_object* v_a_1111_; lean_object* v_ofOLeanEntry_1112_; lean_object* v___x_1113_; 
v_a_1110_ = lean_ctor_get(v_a_1109_, 0);
v_a_1111_ = lean_ctor_get(v_a_1109_, 1);
v_ofOLeanEntry_1112_ = lean_ctor_get(v_descr_1094_, 2);
lean_inc_ref(v_ofOLeanEntry_1112_);
lean_inc_ref(v___y_1100_);
lean_inc(v_a_1111_);
lean_inc(v_a_1095_);
v___x_1113_ = lean_apply_4(v_ofOLeanEntry_1112_, v_a_1095_, v_a_1111_, v___y_1100_, lean_box(0));
if (lean_obj_tag(v___x_1113_) == 0)
{
lean_object* v_a_1114_; lean_object* v___x_1115_; 
v_a_1114_ = lean_ctor_get(v___x_1113_, 0);
lean_inc(v_a_1114_);
lean_dec_ref_known(v___x_1113_, 1);
lean_inc(v_a_1110_);
v___x_1115_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_b_1099_, v_a_1110_, v_a_1114_);
v_a_1103_ = v___x_1115_;
goto v___jp_1102_;
}
else
{
lean_object* v_a_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1123_; 
lean_dec_ref(v_b_1099_);
lean_dec(v_a_1095_);
lean_dec_ref(v_descr_1094_);
v_a_1116_ = lean_ctor_get(v___x_1113_, 0);
v_isSharedCheck_1123_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1123_ == 0)
{
v___x_1118_ = v___x_1113_;
v_isShared_1119_ = v_isSharedCheck_1123_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_a_1116_);
lean_dec(v___x_1113_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1123_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v___x_1121_; 
if (v_isShared_1119_ == 0)
{
v___x_1121_ = v___x_1118_;
goto v_reusejp_1120_;
}
else
{
lean_object* v_reuseFailAlloc_1122_; 
v_reuseFailAlloc_1122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1122_, 0, v_a_1116_);
v___x_1121_ = v_reuseFailAlloc_1122_;
goto v_reusejp_1120_;
}
v_reusejp_1120_:
{
return v___x_1121_;
}
}
}
}
else
{
v_a_1103_ = v_b_1099_;
goto v___jp_1102_;
}
}
v___jp_1102_:
{
size_t v___x_1104_; size_t v___x_1105_; 
v___x_1104_ = ((size_t)1ULL);
v___x_1105_ = lean_usize_add(v_i_1098_, v___x_1104_);
v_i_1098_ = v___x_1105_;
v_b_1099_ = v_a_1103_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg___boxed(lean_object* v_descr_1124_, lean_object* v_a_1125_, lean_object* v_as_1126_, lean_object* v_sz_1127_, lean_object* v_i_1128_, lean_object* v_b_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_){
_start:
{
size_t v_sz_boxed_1132_; size_t v_i_boxed_1133_; lean_object* v_res_1134_; 
v_sz_boxed_1132_ = lean_unbox_usize(v_sz_1127_);
lean_dec(v_sz_1127_);
v_i_boxed_1133_ = lean_unbox_usize(v_i_1128_);
lean_dec(v_i_1128_);
v_res_1134_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(v_descr_1124_, v_a_1125_, v_as_1126_, v_sz_boxed_1132_, v_i_boxed_1133_, v_b_1129_, v___y_1130_);
lean_dec_ref(v___y_1130_);
lean_dec_ref(v_as_1126_);
return v_res_1134_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(lean_object* v_descr_1135_, lean_object* v_a_1136_, lean_object* v_as_1137_, size_t v_sz_1138_, size_t v_i_1139_, lean_object* v_b_1140_, lean_object* v___y_1141_){
_start:
{
uint8_t v___x_1143_; 
v___x_1143_ = lean_usize_dec_lt(v_i_1139_, v_sz_1138_);
if (v___x_1143_ == 0)
{
lean_object* v___x_1144_; 
lean_dec(v_a_1136_);
lean_dec_ref(v_descr_1135_);
v___x_1144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1144_, 0, v_b_1140_);
return v___x_1144_;
}
else
{
lean_object* v_a_1145_; size_t v_sz_1146_; size_t v___x_1147_; lean_object* v___x_1148_; 
v_a_1145_ = lean_array_uget_borrowed(v_as_1137_, v_i_1139_);
v_sz_1146_ = lean_array_size(v_a_1145_);
v___x_1147_ = ((size_t)0ULL);
lean_inc(v_a_1136_);
lean_inc_ref(v_descr_1135_);
v___x_1148_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(v_descr_1135_, v_a_1136_, v_a_1145_, v_sz_1146_, v___x_1147_, v_b_1140_, v___y_1141_);
if (lean_obj_tag(v___x_1148_) == 0)
{
lean_object* v_a_1149_; size_t v___x_1150_; size_t v___x_1151_; 
v_a_1149_ = lean_ctor_get(v___x_1148_, 0);
lean_inc(v_a_1149_);
lean_dec_ref_known(v___x_1148_, 1);
v___x_1150_ = ((size_t)1ULL);
v___x_1151_ = lean_usize_add(v_i_1139_, v___x_1150_);
v_i_1139_ = v___x_1151_;
v_b_1140_ = v_a_1149_;
goto _start;
}
else
{
lean_dec(v_a_1136_);
lean_dec_ref(v_descr_1135_);
return v___x_1148_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg___boxed(lean_object* v_descr_1153_, lean_object* v_a_1154_, lean_object* v_as_1155_, lean_object* v_sz_1156_, lean_object* v_i_1157_, lean_object* v_b_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_){
_start:
{
size_t v_sz_boxed_1161_; size_t v_i_boxed_1162_; lean_object* v_res_1163_; 
v_sz_boxed_1161_ = lean_unbox_usize(v_sz_1156_);
lean_dec(v_sz_1156_);
v_i_boxed_1162_ = lean_unbox_usize(v_i_1157_);
lean_dec(v_i_1157_);
v_res_1163_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(v_descr_1153_, v_a_1154_, v_as_1155_, v_sz_boxed_1161_, v_i_boxed_1162_, v_b_1158_, v___y_1159_);
lean_dec_ref(v___y_1159_);
lean_dec_ref(v_as_1155_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___redArg(lean_object* v_descr_1164_, lean_object* v_as_1165_, lean_object* v_a_1166_){
_start:
{
lean_object* v_finalizeImport_1168_; lean_object* v_importGlobals_1169_; lean_object* v___x_1170_; 
v_finalizeImport_1168_ = lean_ctor_get(v_descr_1164_, 6);
lean_inc(v_finalizeImport_1168_);
v_importGlobals_1169_ = lean_ctor_get(v_descr_1164_, 9);
lean_inc_ref(v_importGlobals_1169_);
lean_inc_ref(v_a_1166_);
lean_inc_ref(v_as_1165_);
v___x_1170_ = lean_apply_3(v_importGlobals_1169_, v_as_1165_, v_a_1166_, lean_box(0));
if (lean_obj_tag(v___x_1170_) == 0)
{
lean_object* v_a_1171_; uint8_t v___x_1172_; lean_object* v___x_1173_; size_t v_sz_1174_; size_t v___x_1175_; lean_object* v___x_1176_; 
v_a_1171_ = lean_ctor_get(v___x_1170_, 0);
lean_inc_n(v_a_1171_, 2);
lean_dec_ref_known(v___x_1170_, 1);
v___x_1172_ = 1;
v___x_1173_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4);
v_sz_1174_ = lean_array_size(v_as_1165_);
v___x_1175_ = ((size_t)0ULL);
v___x_1176_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(v_descr_1164_, v_a_1171_, v_as_1165_, v_sz_1174_, v___x_1175_, v___x_1173_, v_a_1166_);
lean_dec_ref(v_as_1165_);
if (lean_obj_tag(v___x_1176_) == 0)
{
lean_object* v_a_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1193_; 
v_a_1177_ = lean_ctor_get(v___x_1176_, 0);
v_isSharedCheck_1193_ = !lean_is_exclusive(v___x_1176_);
if (v_isSharedCheck_1193_ == 0)
{
v___x_1179_ = v___x_1176_;
v_isShared_1180_ = v_isSharedCheck_1193_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_a_1177_);
lean_dec(v___x_1176_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1193_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; uint8_t v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1191_; 
v___x_1181_ = lean_apply_1(v_finalizeImport_1168_, v_a_1171_);
v___x_1182_ = lean_thunk_pure(v___x_1181_);
v___x_1183_ = l_Lean_NameSet_empty;
v___x_1184_ = 0;
v___x_1185_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_1186_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_1186_, 0, v___x_1182_);
lean_ctor_set(v___x_1186_, 1, v___x_1183_);
lean_ctor_set(v___x_1186_, 2, v___x_1185_);
lean_ctor_set_uint8(v___x_1186_, sizeof(void*)*3, v___x_1172_);
lean_ctor_set_uint8(v___x_1186_, sizeof(void*)*3 + 1, v___x_1184_);
v___x_1187_ = lean_box(0);
v___x_1188_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1186_);
lean_ctor_set(v___x_1188_, 1, v___x_1187_);
v___x_1189_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1189_, 0, v___x_1188_);
lean_ctor_set(v___x_1189_, 1, v_a_1177_);
lean_ctor_set(v___x_1189_, 2, v___x_1187_);
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 0, v___x_1189_);
v___x_1191_ = v___x_1179_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v___x_1189_);
v___x_1191_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
return v___x_1191_;
}
}
}
else
{
lean_object* v_a_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1201_; 
lean_dec(v_a_1171_);
lean_dec(v_finalizeImport_1168_);
v_a_1194_ = lean_ctor_get(v___x_1176_, 0);
v_isSharedCheck_1201_ = !lean_is_exclusive(v___x_1176_);
if (v_isSharedCheck_1201_ == 0)
{
v___x_1196_ = v___x_1176_;
v_isShared_1197_ = v_isSharedCheck_1201_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_a_1194_);
lean_dec(v___x_1176_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1201_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v___x_1199_; 
if (v_isShared_1197_ == 0)
{
v___x_1199_ = v___x_1196_;
goto v_reusejp_1198_;
}
else
{
lean_object* v_reuseFailAlloc_1200_; 
v_reuseFailAlloc_1200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1200_, 0, v_a_1194_);
v___x_1199_ = v_reuseFailAlloc_1200_;
goto v_reusejp_1198_;
}
v_reusejp_1198_:
{
return v___x_1199_;
}
}
}
}
else
{
lean_object* v_a_1202_; lean_object* v___x_1204_; uint8_t v_isShared_1205_; uint8_t v_isSharedCheck_1209_; 
lean_dec(v_finalizeImport_1168_);
lean_dec_ref(v_as_1165_);
lean_dec_ref(v_descr_1164_);
v_a_1202_ = lean_ctor_get(v___x_1170_, 0);
v_isSharedCheck_1209_ = !lean_is_exclusive(v___x_1170_);
if (v_isSharedCheck_1209_ == 0)
{
v___x_1204_ = v___x_1170_;
v_isShared_1205_ = v_isSharedCheck_1209_;
goto v_resetjp_1203_;
}
else
{
lean_inc(v_a_1202_);
lean_dec(v___x_1170_);
v___x_1204_ = lean_box(0);
v_isShared_1205_ = v_isSharedCheck_1209_;
goto v_resetjp_1203_;
}
v_resetjp_1203_:
{
lean_object* v___x_1207_; 
if (v_isShared_1205_ == 0)
{
v___x_1207_ = v___x_1204_;
goto v_reusejp_1206_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v_a_1202_);
v___x_1207_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1206_;
}
v_reusejp_1206_:
{
return v___x_1207_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___redArg___boxed(lean_object* v_descr_1210_, lean_object* v_as_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_){
_start:
{
lean_object* v_res_1214_; 
v_res_1214_ = l_Lean_ScopedEnvExtension_addImportedFn___redArg(v_descr_1210_, v_as_1211_, v_a_1212_);
lean_dec_ref(v_a_1212_);
return v_res_1214_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn(lean_object* v_00_u03b1_1215_, lean_object* v_00_u03b2_1216_, lean_object* v_00_u03c3_1217_, lean_object* v_descr_1218_, lean_object* v_as_1219_, lean_object* v_a_1220_){
_start:
{
lean_object* v___x_1222_; 
v___x_1222_ = l_Lean_ScopedEnvExtension_addImportedFn___redArg(v_descr_1218_, v_as_1219_, v_a_1220_);
return v___x_1222_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addImportedFn___boxed(lean_object* v_00_u03b1_1223_, lean_object* v_00_u03b2_1224_, lean_object* v_00_u03c3_1225_, lean_object* v_descr_1226_, lean_object* v_as_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_){
_start:
{
lean_object* v_res_1230_; 
v_res_1230_ = l_Lean_ScopedEnvExtension_addImportedFn(v_00_u03b1_1223_, v_00_u03b2_1224_, v_00_u03c3_1225_, v_descr_1226_, v_as_1227_, v_a_1228_);
lean_dec_ref(v_a_1228_);
return v_res_1230_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0(lean_object* v_00_u03b1_1231_, lean_object* v_00_u03b2_1232_, lean_object* v_00_u03c3_1233_, lean_object* v_descr_1234_, lean_object* v_a_1235_, lean_object* v_as_1236_, size_t v_sz_1237_, size_t v_i_1238_, lean_object* v_b_1239_, lean_object* v___y_1240_){
_start:
{
lean_object* v___x_1242_; 
v___x_1242_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___redArg(v_descr_1234_, v_a_1235_, v_as_1236_, v_sz_1237_, v_i_1238_, v_b_1239_, v___y_1240_);
return v___x_1242_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0___boxed(lean_object* v_00_u03b1_1243_, lean_object* v_00_u03b2_1244_, lean_object* v_00_u03c3_1245_, lean_object* v_descr_1246_, lean_object* v_a_1247_, lean_object* v_as_1248_, lean_object* v_sz_1249_, lean_object* v_i_1250_, lean_object* v_b_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_){
_start:
{
size_t v_sz_boxed_1254_; size_t v_i_boxed_1255_; lean_object* v_res_1256_; 
v_sz_boxed_1254_ = lean_unbox_usize(v_sz_1249_);
lean_dec(v_sz_1249_);
v_i_boxed_1255_ = lean_unbox_usize(v_i_1250_);
lean_dec(v_i_1250_);
v_res_1256_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__0(v_00_u03b1_1243_, v_00_u03b2_1244_, v_00_u03c3_1245_, v_descr_1246_, v_a_1247_, v_as_1248_, v_sz_boxed_1254_, v_i_boxed_1255_, v_b_1251_, v___y_1252_);
lean_dec_ref(v___y_1252_);
lean_dec_ref(v_as_1248_);
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1(lean_object* v_00_u03b1_1257_, lean_object* v_00_u03b2_1258_, lean_object* v_00_u03c3_1259_, lean_object* v_descr_1260_, lean_object* v_a_1261_, lean_object* v_as_1262_, size_t v_sz_1263_, size_t v_i_1264_, lean_object* v_b_1265_, lean_object* v___y_1266_){
_start:
{
lean_object* v___x_1268_; 
v___x_1268_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___redArg(v_descr_1260_, v_a_1261_, v_as_1262_, v_sz_1263_, v_i_1264_, v_b_1265_, v___y_1266_);
return v___x_1268_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1___boxed(lean_object* v_00_u03b1_1269_, lean_object* v_00_u03b2_1270_, lean_object* v_00_u03c3_1271_, lean_object* v_descr_1272_, lean_object* v_a_1273_, lean_object* v_as_1274_, lean_object* v_sz_1275_, lean_object* v_i_1276_, lean_object* v_b_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_){
_start:
{
size_t v_sz_boxed_1280_; size_t v_i_boxed_1281_; lean_object* v_res_1282_; 
v_sz_boxed_1280_ = lean_unbox_usize(v_sz_1275_);
lean_dec(v_sz_1275_);
v_i_boxed_1281_ = lean_unbox_usize(v_i_1276_);
lean_dec(v_i_1276_);
v_res_1282_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_addImportedFn_spec__1(v_00_u03b1_1269_, v_00_u03b2_1270_, v_00_u03c3_1271_, v_descr_1272_, v_a_1273_, v_as_1274_, v_sz_boxed_1280_, v_i_boxed_1281_, v_b_1277_, v___y_1278_);
lean_dec_ref(v___y_1278_);
lean_dec_ref(v_as_1274_);
return v_res_1282_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(lean_object* v_addImportedEntry_1283_, lean_object* v_as_1284_, size_t v_i_1285_, size_t v_stop_1286_, lean_object* v_b_1287_){
_start:
{
lean_object* v___y_1289_; uint8_t v___x_1293_; 
v___x_1293_ = lean_usize_dec_eq(v_i_1285_, v_stop_1286_);
if (v___x_1293_ == 0)
{
lean_object* v___x_1294_; 
v___x_1294_ = lean_array_uget_borrowed(v_as_1284_, v_i_1285_);
if (lean_obj_tag(v___x_1294_) == 0)
{
lean_object* v_a_1295_; lean_object* v___x_1296_; 
v_a_1295_ = lean_ctor_get(v___x_1294_, 0);
lean_inc(v_addImportedEntry_1283_);
lean_inc(v_a_1295_);
v___x_1296_ = lean_apply_2(v_addImportedEntry_1283_, v_b_1287_, v_a_1295_);
v___y_1289_ = v___x_1296_;
goto v___jp_1288_;
}
else
{
v___y_1289_ = v_b_1287_;
goto v___jp_1288_;
}
}
else
{
lean_dec(v_addImportedEntry_1283_);
return v_b_1287_;
}
v___jp_1288_:
{
size_t v___x_1290_; size_t v___x_1291_; 
v___x_1290_ = ((size_t)1ULL);
v___x_1291_ = lean_usize_add(v_i_1285_, v___x_1290_);
v_i_1285_ = v___x_1291_;
v_b_1287_ = v___y_1289_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg___boxed(lean_object* v_addImportedEntry_1297_, lean_object* v_as_1298_, lean_object* v_i_1299_, lean_object* v_stop_1300_, lean_object* v_b_1301_){
_start:
{
size_t v_i_boxed_1302_; size_t v_stop_boxed_1303_; lean_object* v_res_1304_; 
v_i_boxed_1302_ = lean_unbox_usize(v_i_1299_);
lean_dec(v_i_1299_);
v_stop_boxed_1303_ = lean_unbox_usize(v_stop_1300_);
lean_dec(v_stop_1300_);
v_res_1304_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(v_addImportedEntry_1297_, v_as_1298_, v_i_boxed_1302_, v_stop_boxed_1303_, v_b_1301_);
lean_dec_ref(v_as_1298_);
return v_res_1304_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(lean_object* v_addImportedEntry_1305_, lean_object* v_as_1306_, size_t v_i_1307_, size_t v_stop_1308_, lean_object* v_b_1309_){
_start:
{
lean_object* v___y_1311_; uint8_t v___x_1315_; 
v___x_1315_ = lean_usize_dec_eq(v_i_1307_, v_stop_1308_);
if (v___x_1315_ == 0)
{
lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; uint8_t v___x_1319_; 
v___x_1316_ = lean_array_uget_borrowed(v_as_1306_, v_i_1307_);
v___x_1317_ = lean_unsigned_to_nat(0u);
v___x_1318_ = lean_array_get_size(v___x_1316_);
v___x_1319_ = lean_nat_dec_lt(v___x_1317_, v___x_1318_);
if (v___x_1319_ == 0)
{
v___y_1311_ = v_b_1309_;
goto v___jp_1310_;
}
else
{
size_t v___x_1320_; size_t v___x_1321_; lean_object* v___x_1322_; 
v___x_1320_ = ((size_t)0ULL);
v___x_1321_ = lean_usize_of_nat(v___x_1318_);
lean_inc(v_addImportedEntry_1305_);
v___x_1322_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(v_addImportedEntry_1305_, v___x_1316_, v___x_1320_, v___x_1321_, v_b_1309_);
v___y_1311_ = v___x_1322_;
goto v___jp_1310_;
}
}
else
{
lean_dec(v_addImportedEntry_1305_);
return v_b_1309_;
}
v___jp_1310_:
{
size_t v___x_1312_; size_t v___x_1313_; 
v___x_1312_ = ((size_t)1ULL);
v___x_1313_ = lean_usize_add(v_i_1307_, v___x_1312_);
v_i_1307_ = v___x_1313_;
v_b_1309_ = v___y_1311_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg___boxed(lean_object* v_addImportedEntry_1323_, lean_object* v_as_1324_, lean_object* v_i_1325_, lean_object* v_stop_1326_, lean_object* v_b_1327_){
_start:
{
size_t v_i_boxed_1328_; size_t v_stop_boxed_1329_; lean_object* v_res_1330_; 
v_i_boxed_1328_ = lean_unbox_usize(v_i_1325_);
lean_dec(v_i_1325_);
v_stop_boxed_1329_ = lean_unbox_usize(v_stop_1326_);
lean_dec(v_stop_1326_);
v_res_1330_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(v_addImportedEntry_1323_, v_as_1324_, v_i_boxed_1328_, v_stop_boxed_1329_, v_b_1327_);
lean_dec_ref(v_as_1324_);
return v_res_1330_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0(lean_object* v_as_1331_, lean_object* v_finalizeImport_1332_, lean_object* v_initial_1333_, lean_object* v_addImportedEntry_1334_, lean_object* v_x_1335_){
_start:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; uint8_t v___x_1338_; 
v___x_1336_ = lean_unsigned_to_nat(0u);
v___x_1337_ = lean_array_get_size(v_as_1331_);
v___x_1338_ = lean_nat_dec_lt(v___x_1336_, v___x_1337_);
if (v___x_1338_ == 0)
{
lean_object* v___x_1339_; 
lean_dec(v_addImportedEntry_1334_);
v___x_1339_ = lean_apply_1(v_finalizeImport_1332_, v_initial_1333_);
return v___x_1339_;
}
else
{
size_t v___x_1340_; size_t v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1340_ = ((size_t)0ULL);
v___x_1341_ = lean_usize_of_nat(v___x_1337_);
v___x_1342_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(v_addImportedEntry_1334_, v_as_1331_, v___x_1340_, v___x_1341_, v_initial_1333_);
v___x_1343_ = lean_apply_1(v_finalizeImport_1332_, v___x_1342_);
return v___x_1343_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0___boxed(lean_object* v_as_1344_, lean_object* v_finalizeImport_1345_, lean_object* v_initial_1346_, lean_object* v_addImportedEntry_1347_, lean_object* v_x_1348_){
_start:
{
lean_object* v_res_1349_; 
v_res_1349_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0(v_as_1344_, v_finalizeImport_1345_, v_initial_1346_, v_addImportedEntry_1347_, v_x_1348_);
lean_dec_ref(v_as_1344_);
return v_res_1349_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(lean_object* v_as_1350_, size_t v_sz_1351_, size_t v_i_1352_, lean_object* v_b_1353_){
_start:
{
lean_object* v_a_1356_; uint8_t v___x_1360_; 
v___x_1360_ = lean_usize_dec_lt(v_i_1352_, v_sz_1351_);
if (v___x_1360_ == 0)
{
lean_object* v___x_1361_; 
v___x_1361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1361_, 0, v_b_1353_);
return v___x_1361_;
}
else
{
lean_object* v_a_1362_; 
v_a_1362_ = lean_array_uget_borrowed(v_as_1350_, v_i_1352_);
if (lean_obj_tag(v_a_1362_) == 1)
{
lean_object* v_a_1363_; lean_object* v_a_1364_; lean_object* v___x_1365_; 
v_a_1363_ = lean_ctor_get(v_a_1362_, 0);
v_a_1364_ = lean_ctor_get(v_a_1362_, 1);
lean_inc(v_a_1364_);
lean_inc(v_a_1363_);
v___x_1365_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_b_1353_, v_a_1363_, v_a_1364_);
v_a_1356_ = v___x_1365_;
goto v___jp_1355_;
}
else
{
v_a_1356_ = v_b_1353_;
goto v___jp_1355_;
}
}
v___jp_1355_:
{
size_t v___x_1357_; size_t v___x_1358_; 
v___x_1357_ = ((size_t)1ULL);
v___x_1358_ = lean_usize_add(v_i_1352_, v___x_1357_);
v_i_1352_ = v___x_1358_;
v_b_1353_ = v_a_1356_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg___boxed(lean_object* v_as_1366_, lean_object* v_sz_1367_, lean_object* v_i_1368_, lean_object* v_b_1369_, lean_object* v___y_1370_){
_start:
{
size_t v_sz_boxed_1371_; size_t v_i_boxed_1372_; lean_object* v_res_1373_; 
v_sz_boxed_1371_ = lean_unbox_usize(v_sz_1367_);
lean_dec(v_sz_1367_);
v_i_boxed_1372_ = lean_unbox_usize(v_i_1368_);
lean_dec(v_i_1368_);
v_res_1373_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(v_as_1366_, v_sz_boxed_1371_, v_i_boxed_1372_, v_b_1369_);
lean_dec_ref(v_as_1366_);
return v_res_1373_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(lean_object* v_as_1374_, size_t v_sz_1375_, size_t v_i_1376_, lean_object* v_b_1377_, lean_object* v___y_1378_){
_start:
{
uint8_t v___x_1380_; 
v___x_1380_ = lean_usize_dec_lt(v_i_1376_, v_sz_1375_);
if (v___x_1380_ == 0)
{
lean_object* v___x_1381_; 
v___x_1381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1381_, 0, v_b_1377_);
return v___x_1381_;
}
else
{
lean_object* v_a_1382_; size_t v_sz_1383_; size_t v___x_1384_; lean_object* v___x_1385_; 
v_a_1382_ = lean_array_uget_borrowed(v_as_1374_, v_i_1376_);
v_sz_1383_ = lean_array_size(v_a_1382_);
v___x_1384_ = ((size_t)0ULL);
v___x_1385_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(v_a_1382_, v_sz_1383_, v___x_1384_, v_b_1377_);
if (lean_obj_tag(v___x_1385_) == 0)
{
lean_object* v_a_1386_; size_t v___x_1387_; size_t v___x_1388_; 
v_a_1386_ = lean_ctor_get(v___x_1385_, 0);
lean_inc(v_a_1386_);
lean_dec_ref_known(v___x_1385_, 1);
v___x_1387_ = ((size_t)1ULL);
v___x_1388_ = lean_usize_add(v_i_1376_, v___x_1387_);
v_i_1376_ = v___x_1388_;
v_b_1377_ = v_a_1386_;
goto _start;
}
else
{
return v___x_1385_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg___boxed(lean_object* v_as_1390_, lean_object* v_sz_1391_, lean_object* v_i_1392_, lean_object* v_b_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_){
_start:
{
size_t v_sz_boxed_1396_; size_t v_i_boxed_1397_; lean_object* v_res_1398_; 
v_sz_boxed_1396_ = lean_unbox_usize(v_sz_1391_);
lean_dec(v_sz_1391_);
v_i_boxed_1397_ = lean_unbox_usize(v_i_1392_);
lean_dec(v_i_1392_);
v_res_1398_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(v_as_1390_, v_sz_boxed_1396_, v_i_boxed_1397_, v_b_1393_, v___y_1394_);
lean_dec_ref(v___y_1394_);
lean_dec_ref(v_as_1390_);
return v_res_1398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(lean_object* v_initial_1399_, lean_object* v_addImportedEntry_1400_, lean_object* v_finalizeImport_1401_, lean_object* v_as_1402_, lean_object* v_a_1403_){
_start:
{
lean_object* v___f_1405_; lean_object* v_state_1406_; uint8_t v___x_1407_; lean_object* v_scopedEntries_1408_; size_t v_sz_1409_; size_t v___x_1410_; lean_object* v___x_1411_; 
lean_inc_ref(v_as_1402_);
v___f_1405_ = lean_alloc_closure((void*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1405_, 0, v_as_1402_);
lean_closure_set(v___f_1405_, 1, v_finalizeImport_1401_);
lean_closure_set(v___f_1405_, 2, v_initial_1399_);
lean_closure_set(v___f_1405_, 3, v_addImportedEntry_1400_);
v_state_1406_ = lean_mk_thunk(v___f_1405_);
v___x_1407_ = 1;
v_scopedEntries_1408_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4, &l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_instInhabitedScopedEntries_default___redArg___closed__4);
v_sz_1409_ = lean_array_size(v_as_1402_);
v___x_1410_ = ((size_t)0ULL);
v___x_1411_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(v_as_1402_, v_sz_1409_, v___x_1410_, v_scopedEntries_1408_, v_a_1403_);
lean_dec_ref(v_as_1402_);
if (lean_obj_tag(v___x_1411_) == 0)
{
lean_object* v_a_1412_; lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1426_; 
v_a_1412_ = lean_ctor_get(v___x_1411_, 0);
v_isSharedCheck_1426_ = !lean_is_exclusive(v___x_1411_);
if (v_isSharedCheck_1426_ == 0)
{
v___x_1414_ = v___x_1411_;
v_isShared_1415_ = v_isSharedCheck_1426_;
goto v_resetjp_1413_;
}
else
{
lean_inc(v_a_1412_);
lean_dec(v___x_1411_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1426_;
goto v_resetjp_1413_;
}
v_resetjp_1413_:
{
lean_object* v___x_1416_; uint8_t v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1424_; 
v___x_1416_ = l_Lean_NameSet_empty;
v___x_1417_ = 0;
v___x_1418_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_1419_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_1419_, 0, v_state_1406_);
lean_ctor_set(v___x_1419_, 1, v___x_1416_);
lean_ctor_set(v___x_1419_, 2, v___x_1418_);
lean_ctor_set_uint8(v___x_1419_, sizeof(void*)*3, v___x_1407_);
lean_ctor_set_uint8(v___x_1419_, sizeof(void*)*3 + 1, v___x_1417_);
v___x_1420_ = lean_box(0);
v___x_1421_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1421_, 0, v___x_1419_);
lean_ctor_set(v___x_1421_, 1, v___x_1420_);
v___x_1422_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1422_, 0, v___x_1421_);
lean_ctor_set(v___x_1422_, 1, v_a_1412_);
lean_ctor_set(v___x_1422_, 2, v___x_1420_);
if (v_isShared_1415_ == 0)
{
lean_ctor_set(v___x_1414_, 0, v___x_1422_);
v___x_1424_ = v___x_1414_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v___x_1422_);
v___x_1424_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
return v___x_1424_;
}
}
}
else
{
lean_object* v_a_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1434_; 
lean_dec_ref(v_state_1406_);
v_a_1427_ = lean_ctor_get(v___x_1411_, 0);
v_isSharedCheck_1434_ = !lean_is_exclusive(v___x_1411_);
if (v_isSharedCheck_1434_ == 0)
{
v___x_1429_ = v___x_1411_;
v_isShared_1430_ = v_isSharedCheck_1434_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_a_1427_);
lean_dec(v___x_1411_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1434_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
lean_object* v___x_1432_; 
if (v_isShared_1430_ == 0)
{
v___x_1432_ = v___x_1429_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v_a_1427_);
v___x_1432_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
return v___x_1432_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg___boxed(lean_object* v_initial_1435_, lean_object* v_addImportedEntry_1436_, lean_object* v_finalizeImport_1437_, lean_object* v_as_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_){
_start:
{
lean_object* v_res_1441_; 
v_res_1441_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(v_initial_1435_, v_addImportedEntry_1436_, v_finalizeImport_1437_, v_as_1438_, v_a_1439_);
lean_dec_ref(v_a_1439_);
return v_res_1441_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy(lean_object* v_00_u03c3_1442_, lean_object* v_00_u03b1_1443_, lean_object* v_initial_1444_, lean_object* v_addImportedEntry_1445_, lean_object* v_finalizeImport_1446_, lean_object* v_as_1447_, lean_object* v_a_1448_){
_start:
{
lean_object* v___x_1450_; 
v___x_1450_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___redArg(v_initial_1444_, v_addImportedEntry_1445_, v_finalizeImport_1446_, v_as_1447_, v_a_1448_);
return v___x_1450_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___boxed(lean_object* v_00_u03c3_1451_, lean_object* v_00_u03b1_1452_, lean_object* v_initial_1453_, lean_object* v_addImportedEntry_1454_, lean_object* v_finalizeImport_1455_, lean_object* v_as_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_){
_start:
{
lean_object* v_res_1459_; 
v_res_1459_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy(v_00_u03c3_1451_, v_00_u03b1_1452_, v_initial_1453_, v_addImportedEntry_1454_, v_finalizeImport_1455_, v_as_1456_, v_a_1457_);
lean_dec_ref(v_a_1457_);
return v_res_1459_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0(lean_object* v_00_u03b1_1460_, lean_object* v_00_u03c3_1461_, lean_object* v_addImportedEntry_1462_, lean_object* v_as_1463_, size_t v_i_1464_, size_t v_stop_1465_, lean_object* v_b_1466_){
_start:
{
lean_object* v___x_1467_; 
v___x_1467_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___redArg(v_addImportedEntry_1462_, v_as_1463_, v_i_1464_, v_stop_1465_, v_b_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0___boxed(lean_object* v_00_u03b1_1468_, lean_object* v_00_u03c3_1469_, lean_object* v_addImportedEntry_1470_, lean_object* v_as_1471_, lean_object* v_i_1472_, lean_object* v_stop_1473_, lean_object* v_b_1474_){
_start:
{
size_t v_i_boxed_1475_; size_t v_stop_boxed_1476_; lean_object* v_res_1477_; 
v_i_boxed_1475_ = lean_unbox_usize(v_i_1472_);
lean_dec(v_i_1472_);
v_stop_boxed_1476_ = lean_unbox_usize(v_stop_1473_);
lean_dec(v_stop_1473_);
v_res_1477_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__0(v_00_u03b1_1468_, v_00_u03c3_1469_, v_addImportedEntry_1470_, v_as_1471_, v_i_boxed_1475_, v_stop_boxed_1476_, v_b_1474_);
lean_dec_ref(v_as_1471_);
return v_res_1477_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1(lean_object* v_00_u03b1_1478_, lean_object* v_00_u03c3_1479_, lean_object* v_addImportedEntry_1480_, lean_object* v_as_1481_, size_t v_i_1482_, size_t v_stop_1483_, lean_object* v_b_1484_){
_start:
{
lean_object* v___x_1485_; 
v___x_1485_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___redArg(v_addImportedEntry_1480_, v_as_1481_, v_i_1482_, v_stop_1483_, v_b_1484_);
return v___x_1485_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1___boxed(lean_object* v_00_u03b1_1486_, lean_object* v_00_u03c3_1487_, lean_object* v_addImportedEntry_1488_, lean_object* v_as_1489_, lean_object* v_i_1490_, lean_object* v_stop_1491_, lean_object* v_b_1492_){
_start:
{
size_t v_i_boxed_1493_; size_t v_stop_boxed_1494_; lean_object* v_res_1495_; 
v_i_boxed_1493_ = lean_unbox_usize(v_i_1490_);
lean_dec(v_i_1490_);
v_stop_boxed_1494_ = lean_unbox_usize(v_stop_1491_);
lean_dec(v_stop_1491_);
v_res_1495_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__1(v_00_u03b1_1486_, v_00_u03c3_1487_, v_addImportedEntry_1488_, v_as_1489_, v_i_boxed_1493_, v_stop_boxed_1494_, v_b_1492_);
lean_dec_ref(v_as_1489_);
return v_res_1495_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2(lean_object* v_00_u03b1_1496_, lean_object* v_as_1497_, size_t v_sz_1498_, size_t v_i_1499_, lean_object* v_b_1500_, lean_object* v___y_1501_){
_start:
{
lean_object* v___x_1503_; 
v___x_1503_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___redArg(v_as_1497_, v_sz_1498_, v_i_1499_, v_b_1500_);
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2___boxed(lean_object* v_00_u03b1_1504_, lean_object* v_as_1505_, lean_object* v_sz_1506_, lean_object* v_i_1507_, lean_object* v_b_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
size_t v_sz_boxed_1511_; size_t v_i_boxed_1512_; lean_object* v_res_1513_; 
v_sz_boxed_1511_ = lean_unbox_usize(v_sz_1506_);
lean_dec(v_sz_1506_);
v_i_boxed_1512_ = lean_unbox_usize(v_i_1507_);
lean_dec(v_i_1507_);
v_res_1513_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__2(v_00_u03b1_1504_, v_as_1505_, v_sz_boxed_1511_, v_i_boxed_1512_, v_b_1508_, v___y_1509_);
lean_dec_ref(v___y_1509_);
lean_dec_ref(v_as_1505_);
return v_res_1513_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3(lean_object* v_00_u03b1_1514_, lean_object* v_as_1515_, size_t v_sz_1516_, size_t v_i_1517_, lean_object* v_b_1518_, lean_object* v___y_1519_){
_start:
{
lean_object* v___x_1521_; 
v___x_1521_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___redArg(v_as_1515_, v_sz_1516_, v_i_1517_, v_b_1518_, v___y_1519_);
return v___x_1521_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3___boxed(lean_object* v_00_u03b1_1522_, lean_object* v_as_1523_, lean_object* v_sz_1524_, lean_object* v_i_1525_, lean_object* v_b_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_){
_start:
{
size_t v_sz_boxed_1529_; size_t v_i_boxed_1530_; lean_object* v_res_1531_; 
v_sz_boxed_1529_ = lean_unbox_usize(v_sz_1524_);
lean_dec(v_sz_1524_);
v_i_boxed_1530_ = lean_unbox_usize(v_i_1525_);
lean_dec(v_i_1525_);
v_res_1531_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy_spec__3(v_00_u03b1_1522_, v_as_1523_, v_sz_boxed_1529_, v_i_boxed_1530_, v_b_1526_, v___y_1527_);
lean_dec_ref(v___y_1527_);
lean_dec_ref(v_as_1523_);
return v_res_1531_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg___lam__0(lean_object* v_descr_1532_, lean_object* v_a_1533_, lean_object* v_x_1534_){
_start:
{
lean_object* v_addEntry_1535_; lean_object* v___x_1536_; 
v_addEntry_1535_ = lean_ctor_get(v_descr_1532_, 4);
lean_inc(v_addEntry_1535_);
lean_dec_ref(v_descr_1532_);
v___x_1536_ = lean_apply_2(v_addEntry_1535_, v_x_1534_, v_a_1533_);
return v___x_1536_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(lean_object* v_a_1537_, lean_object* v_descr_1538_, lean_object* v_a_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_){
_start:
{
if (lean_obj_tag(v_a_1540_) == 0)
{
lean_object* v___x_1542_; 
lean_dec(v_a_1539_);
lean_dec_ref(v_descr_1538_);
v___x_1542_ = l_List_reverse___redArg(v_a_1541_);
return v___x_1542_;
}
else
{
lean_object* v_head_1543_; lean_object* v_tail_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1559_; 
v_head_1543_ = lean_ctor_get(v_a_1540_, 0);
v_tail_1544_ = lean_ctor_get(v_a_1540_, 1);
v_isSharedCheck_1559_ = !lean_is_exclusive(v_a_1540_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1546_ = v_a_1540_;
v_isShared_1547_ = v_isSharedCheck_1559_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_tail_1544_);
lean_inc(v_head_1543_);
lean_dec(v_a_1540_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1559_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v___y_1549_; lean_object* v_activeScopes_1554_; uint8_t v___x_1555_; 
v_activeScopes_1554_ = lean_ctor_get(v_head_1543_, 1);
v___x_1555_ = l_Lean_NameSet_contains(v_activeScopes_1554_, v_a_1537_);
if (v___x_1555_ == 0)
{
v___y_1549_ = v_head_1543_;
goto v___jp_1548_;
}
else
{
lean_object* v___f_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; 
lean_inc_n(v_a_1539_, 2);
lean_inc_ref_n(v_descr_1538_, 2);
v___f_1556_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1556_, 0, v_descr_1538_);
lean_closure_set(v___f_1556_, 1, v_a_1539_);
v___x_1557_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_1543_, v___f_1556_);
v___x_1558_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_1538_, v___x_1557_, v_a_1539_);
v___y_1549_ = v___x_1558_;
goto v___jp_1548_;
}
v___jp_1548_:
{
lean_object* v___x_1551_; 
if (v_isShared_1547_ == 0)
{
lean_ctor_set(v___x_1546_, 1, v_a_1541_);
lean_ctor_set(v___x_1546_, 0, v___y_1549_);
v___x_1551_ = v___x_1546_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1553_; 
v_reuseFailAlloc_1553_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1553_, 0, v___y_1549_);
lean_ctor_set(v_reuseFailAlloc_1553_, 1, v_a_1541_);
v___x_1551_ = v_reuseFailAlloc_1553_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
v_a_1540_ = v_tail_1544_;
v_a_1541_ = v___x_1551_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg___boxed(lean_object* v_a_1560_, lean_object* v_descr_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_){
_start:
{
lean_object* v_res_1565_; 
v_res_1565_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(v_a_1560_, v_descr_1561_, v_a_1562_, v_a_1563_, v_a_1564_);
lean_dec(v_a_1560_);
return v_res_1565_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg(lean_object* v_descr_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_){
_start:
{
if (lean_obj_tag(v_a_1568_) == 0)
{
lean_object* v___x_1570_; 
lean_dec(v_a_1567_);
lean_dec_ref(v_descr_1566_);
v___x_1570_ = l_List_reverse___redArg(v_a_1569_);
return v___x_1570_;
}
else
{
lean_object* v_head_1571_; lean_object* v_tail_1572_; lean_object* v___x_1574_; uint8_t v_isShared_1575_; uint8_t v_isSharedCheck_1582_; 
v_head_1571_ = lean_ctor_get(v_a_1568_, 0);
v_tail_1572_ = lean_ctor_get(v_a_1568_, 1);
v_isSharedCheck_1582_ = !lean_is_exclusive(v_a_1568_);
if (v_isSharedCheck_1582_ == 0)
{
v___x_1574_ = v_a_1568_;
v_isShared_1575_ = v_isSharedCheck_1582_;
goto v_resetjp_1573_;
}
else
{
lean_inc(v_tail_1572_);
lean_inc(v_head_1571_);
lean_dec(v_a_1568_);
v___x_1574_ = lean_box(0);
v_isShared_1575_ = v_isSharedCheck_1582_;
goto v_resetjp_1573_;
}
v_resetjp_1573_:
{
lean_object* v___f_1576_; lean_object* v___x_1577_; lean_object* v___x_1579_; 
lean_inc(v_a_1567_);
lean_inc_ref(v_descr_1566_);
v___f_1576_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1576_, 0, v_descr_1566_);
lean_closure_set(v___f_1576_, 1, v_a_1567_);
v___x_1577_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_1571_, v___f_1576_);
if (v_isShared_1575_ == 0)
{
lean_ctor_set(v___x_1574_, 1, v_a_1569_);
lean_ctor_set(v___x_1574_, 0, v___x_1577_);
v___x_1579_ = v___x_1574_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1581_; 
v_reuseFailAlloc_1581_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1581_, 0, v___x_1577_);
lean_ctor_set(v_reuseFailAlloc_1581_, 1, v_a_1569_);
v___x_1579_ = v_reuseFailAlloc_1581_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
v_a_1568_ = v_tail_1572_;
v_a_1569_ = v___x_1579_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntryFn___redArg(lean_object* v_descr_1583_, lean_object* v_s_1584_, lean_object* v_e_1585_){
_start:
{
if (lean_obj_tag(v_e_1585_) == 0)
{
lean_object* v_stateStack_1586_; lean_object* v_scopedEntries_1587_; lean_object* v_newEntries_1588_; lean_object* v___x_1590_; uint8_t v_isShared_1591_; uint8_t v_isSharedCheck_1608_; 
v_stateStack_1586_ = lean_ctor_get(v_s_1584_, 0);
v_scopedEntries_1587_ = lean_ctor_get(v_s_1584_, 1);
v_newEntries_1588_ = lean_ctor_get(v_s_1584_, 2);
v_isSharedCheck_1608_ = !lean_is_exclusive(v_s_1584_);
if (v_isSharedCheck_1608_ == 0)
{
v___x_1590_ = v_s_1584_;
v_isShared_1591_ = v_isSharedCheck_1608_;
goto v_resetjp_1589_;
}
else
{
lean_inc(v_newEntries_1588_);
lean_inc(v_scopedEntries_1587_);
lean_inc(v_stateStack_1586_);
lean_dec(v_s_1584_);
v___x_1590_ = lean_box(0);
v_isShared_1591_ = v_isSharedCheck_1608_;
goto v_resetjp_1589_;
}
v_resetjp_1589_:
{
lean_object* v_a_1592_; lean_object* v___x_1594_; uint8_t v_isShared_1595_; uint8_t v_isSharedCheck_1607_; 
v_a_1592_ = lean_ctor_get(v_e_1585_, 0);
v_isSharedCheck_1607_ = !lean_is_exclusive(v_e_1585_);
if (v_isSharedCheck_1607_ == 0)
{
v___x_1594_ = v_e_1585_;
v_isShared_1595_ = v_isSharedCheck_1607_;
goto v_resetjp_1593_;
}
else
{
lean_inc(v_a_1592_);
lean_dec(v_e_1585_);
v___x_1594_ = lean_box(0);
v_isShared_1595_ = v_isSharedCheck_1607_;
goto v_resetjp_1593_;
}
v_resetjp_1593_:
{
lean_object* v_toOLeanEntry_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1601_; 
v_toOLeanEntry_1596_ = lean_ctor_get(v_descr_1583_, 3);
lean_inc(v_toOLeanEntry_1596_);
v___x_1597_ = lean_box(0);
lean_inc(v_a_1592_);
v___x_1598_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg(v_descr_1583_, v_a_1592_, v_stateStack_1586_, v___x_1597_);
v___x_1599_ = lean_apply_1(v_toOLeanEntry_1596_, v_a_1592_);
if (v_isShared_1595_ == 0)
{
lean_ctor_set(v___x_1594_, 0, v___x_1599_);
v___x_1601_ = v___x_1594_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v___x_1599_);
v___x_1601_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
lean_object* v___x_1602_; lean_object* v___x_1604_; 
v___x_1602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1602_, 0, v___x_1601_);
lean_ctor_set(v___x_1602_, 1, v_newEntries_1588_);
if (v_isShared_1591_ == 0)
{
lean_ctor_set(v___x_1590_, 2, v___x_1602_);
lean_ctor_set(v___x_1590_, 0, v___x_1598_);
v___x_1604_ = v___x_1590_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1605_; 
v_reuseFailAlloc_1605_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1605_, 0, v___x_1598_);
lean_ctor_set(v_reuseFailAlloc_1605_, 1, v_scopedEntries_1587_);
lean_ctor_set(v_reuseFailAlloc_1605_, 2, v___x_1602_);
v___x_1604_ = v_reuseFailAlloc_1605_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
return v___x_1604_;
}
}
}
}
}
else
{
lean_object* v_stateStack_1609_; lean_object* v_scopedEntries_1610_; lean_object* v_newEntries_1611_; lean_object* v___x_1613_; uint8_t v_isShared_1614_; uint8_t v_isSharedCheck_1633_; 
v_stateStack_1609_ = lean_ctor_get(v_s_1584_, 0);
v_scopedEntries_1610_ = lean_ctor_get(v_s_1584_, 1);
v_newEntries_1611_ = lean_ctor_get(v_s_1584_, 2);
v_isSharedCheck_1633_ = !lean_is_exclusive(v_s_1584_);
if (v_isSharedCheck_1633_ == 0)
{
v___x_1613_ = v_s_1584_;
v_isShared_1614_ = v_isSharedCheck_1633_;
goto v_resetjp_1612_;
}
else
{
lean_inc(v_newEntries_1611_);
lean_inc(v_scopedEntries_1610_);
lean_inc(v_stateStack_1609_);
lean_dec(v_s_1584_);
v___x_1613_ = lean_box(0);
v_isShared_1614_ = v_isSharedCheck_1633_;
goto v_resetjp_1612_;
}
v_resetjp_1612_:
{
lean_object* v_a_1615_; lean_object* v_a_1616_; lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1632_; 
v_a_1615_ = lean_ctor_get(v_e_1585_, 0);
v_a_1616_ = lean_ctor_get(v_e_1585_, 1);
v_isSharedCheck_1632_ = !lean_is_exclusive(v_e_1585_);
if (v_isSharedCheck_1632_ == 0)
{
v___x_1618_ = v_e_1585_;
v_isShared_1619_ = v_isSharedCheck_1632_;
goto v_resetjp_1617_;
}
else
{
lean_inc(v_a_1616_);
lean_inc(v_a_1615_);
lean_dec(v_e_1585_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1632_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v_toOLeanEntry_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1626_; 
v_toOLeanEntry_1620_ = lean_ctor_get(v_descr_1583_, 3);
lean_inc(v_toOLeanEntry_1620_);
v___x_1621_ = lean_box(0);
lean_inc_n(v_a_1616_, 2);
v___x_1622_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(v_a_1615_, v_descr_1583_, v_a_1616_, v_stateStack_1609_, v___x_1621_);
lean_inc(v_a_1615_);
v___x_1623_ = l_Lean_ScopedEnvExtension_ScopedEntries_insert___redArg(v_scopedEntries_1610_, v_a_1615_, v_a_1616_);
v___x_1624_ = lean_apply_1(v_toOLeanEntry_1620_, v_a_1616_);
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 1, v___x_1624_);
v___x_1626_ = v___x_1618_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v_a_1615_);
lean_ctor_set(v_reuseFailAlloc_1631_, 1, v___x_1624_);
v___x_1626_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
lean_object* v___x_1627_; lean_object* v___x_1629_; 
v___x_1627_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1627_, 0, v___x_1626_);
lean_ctor_set(v___x_1627_, 1, v_newEntries_1611_);
if (v_isShared_1614_ == 0)
{
lean_ctor_set(v___x_1613_, 2, v___x_1627_);
lean_ctor_set(v___x_1613_, 1, v___x_1623_);
lean_ctor_set(v___x_1613_, 0, v___x_1622_);
v___x_1629_ = v___x_1613_;
goto v_reusejp_1628_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v___x_1622_);
lean_ctor_set(v_reuseFailAlloc_1630_, 1, v___x_1623_);
lean_ctor_set(v_reuseFailAlloc_1630_, 2, v___x_1627_);
v___x_1629_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1628_;
}
v_reusejp_1628_:
{
return v___x_1629_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntryFn(lean_object* v_00_u03b1_1634_, lean_object* v_00_u03b2_1635_, lean_object* v_00_u03c3_1636_, lean_object* v_descr_1637_, lean_object* v_s_1638_, lean_object* v_e_1639_){
_start:
{
lean_object* v___x_1640_; 
v___x_1640_ = l_Lean_ScopedEnvExtension_addEntryFn___redArg(v_descr_1637_, v_s_1638_, v_e_1639_);
return v___x_1640_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0(lean_object* v_00_u03c3_1641_, lean_object* v_00_u03b2_1642_, lean_object* v_00_u03b1_1643_, lean_object* v_descr_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_){
_start:
{
lean_object* v___x_1648_; 
v___x_1648_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__0___redArg(v_descr_1644_, v_a_1645_, v_a_1646_, v_a_1647_);
return v___x_1648_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1(lean_object* v_00_u03c3_1649_, lean_object* v_a_1650_, lean_object* v_00_u03b2_1651_, lean_object* v_00_u03b1_1652_, lean_object* v_descr_1653_, lean_object* v_a_1654_, lean_object* v_a_1655_, lean_object* v_a_1656_){
_start:
{
lean_object* v___x_1657_; 
v___x_1657_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___redArg(v_a_1650_, v_descr_1653_, v_a_1654_, v_a_1655_, v_a_1656_);
return v___x_1657_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1___boxed(lean_object* v_00_u03c3_1658_, lean_object* v_a_1659_, lean_object* v_00_u03b2_1660_, lean_object* v_00_u03b1_1661_, lean_object* v_descr_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_, lean_object* v_a_1665_){
_start:
{
lean_object* v_res_1666_; 
v_res_1666_ = l_List_mapTR_loop___at___00Lean_ScopedEnvExtension_addEntryFn_spec__1(v_00_u03c3_1658_, v_a_1659_, v_00_u03b2_1660_, v_00_u03b1_1661_, v_descr_1662_, v_a_1663_, v_a_1664_, v_a_1665_);
lean_dec(v_a_1659_);
return v_res_1666_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(lean_object* v_descr_1667_, lean_object* v_env_1668_, lean_object* v_as_1669_, size_t v_sz_1670_, size_t v_i_1671_, lean_object* v_b_1672_){
_start:
{
lean_object* v_a_1674_; uint8_t v___x_1678_; 
v___x_1678_ = lean_usize_dec_lt(v_i_1671_, v_sz_1670_);
if (v___x_1678_ == 0)
{
lean_dec_ref(v_env_1668_);
lean_dec_ref(v_descr_1667_);
return v_b_1672_;
}
else
{
lean_object* v_snd_1679_; lean_object* v_fst_1680_; lean_object* v___x_1682_; uint8_t v_isShared_1683_; uint8_t v_isSharedCheck_1780_; 
v_snd_1679_ = lean_ctor_get(v_b_1672_, 1);
v_fst_1680_ = lean_ctor_get(v_b_1672_, 0);
v_isSharedCheck_1780_ = !lean_is_exclusive(v_b_1672_);
if (v_isSharedCheck_1780_ == 0)
{
v___x_1682_ = v_b_1672_;
v_isShared_1683_ = v_isSharedCheck_1780_;
goto v_resetjp_1681_;
}
else
{
lean_inc(v_snd_1679_);
lean_inc(v_fst_1680_);
lean_dec(v_b_1672_);
v___x_1682_ = lean_box(0);
v_isShared_1683_ = v_isSharedCheck_1780_;
goto v_resetjp_1681_;
}
v_resetjp_1681_:
{
lean_object* v_fst_1684_; lean_object* v_snd_1685_; lean_object* v___x_1687_; uint8_t v_isShared_1688_; uint8_t v_isSharedCheck_1779_; 
v_fst_1684_ = lean_ctor_get(v_snd_1679_, 0);
v_snd_1685_ = lean_ctor_get(v_snd_1679_, 1);
v_isSharedCheck_1779_ = !lean_is_exclusive(v_snd_1679_);
if (v_isSharedCheck_1779_ == 0)
{
v___x_1687_ = v_snd_1679_;
v_isShared_1688_ = v_isSharedCheck_1779_;
goto v_resetjp_1686_;
}
else
{
lean_inc(v_snd_1685_);
lean_inc(v_fst_1684_);
lean_dec(v_snd_1679_);
v___x_1687_ = lean_box(0);
v_isShared_1688_ = v_isSharedCheck_1779_;
goto v_resetjp_1686_;
}
v_resetjp_1686_:
{
lean_object* v_a_1689_; 
v_a_1689_ = lean_array_uget(v_as_1669_, v_i_1671_);
if (lean_obj_tag(v_a_1689_) == 0)
{
lean_object* v_a_1690_; lean_object* v___x_1692_; uint8_t v_isShared_1693_; uint8_t v_isSharedCheck_1739_; 
v_a_1690_ = lean_ctor_get(v_a_1689_, 0);
v_isSharedCheck_1739_ = !lean_is_exclusive(v_a_1689_);
if (v_isSharedCheck_1739_ == 0)
{
v___x_1692_ = v_a_1689_;
v_isShared_1693_ = v_isSharedCheck_1739_;
goto v_resetjp_1691_;
}
else
{
lean_inc(v_a_1690_);
lean_dec(v_a_1689_);
v___x_1692_ = lean_box(0);
v_isShared_1693_ = v_isSharedCheck_1739_;
goto v_resetjp_1691_;
}
v_resetjp_1691_:
{
lean_object* v_exportEntry_x3f_1694_; lean_object* v___x_1695_; lean_object* v_exported_1696_; lean_object* v_server_1697_; lean_object* v_private_1698_; lean_object* v___y_1700_; lean_object* v_server_1701_; lean_object* v_exported_1720_; 
v_exportEntry_x3f_1694_ = lean_ctor_get(v_descr_1667_, 7);
lean_inc_ref(v_exportEntry_x3f_1694_);
lean_inc_ref(v_env_1668_);
v___x_1695_ = lean_apply_2(v_exportEntry_x3f_1694_, v_env_1668_, v_a_1690_);
v_exported_1696_ = lean_ctor_get(v___x_1695_, 0);
lean_inc(v_exported_1696_);
v_server_1697_ = lean_ctor_get(v___x_1695_, 1);
lean_inc(v_server_1697_);
v_private_1698_ = lean_ctor_get(v___x_1695_, 2);
lean_inc(v_private_1698_);
lean_dec_ref(v___x_1695_);
if (lean_obj_tag(v_exported_1696_) == 1)
{
lean_object* v_val_1730_; lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1738_; 
v_val_1730_ = lean_ctor_get(v_exported_1696_, 0);
v_isSharedCheck_1738_ = !lean_is_exclusive(v_exported_1696_);
if (v_isSharedCheck_1738_ == 0)
{
v___x_1732_ = v_exported_1696_;
v_isShared_1733_ = v_isSharedCheck_1738_;
goto v_resetjp_1731_;
}
else
{
lean_inc(v_val_1730_);
lean_dec(v_exported_1696_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1738_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
lean_object* v___x_1735_; 
if (v_isShared_1733_ == 0)
{
lean_ctor_set_tag(v___x_1732_, 0);
v___x_1735_ = v___x_1732_;
goto v_reusejp_1734_;
}
else
{
lean_object* v_reuseFailAlloc_1737_; 
v_reuseFailAlloc_1737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1737_, 0, v_val_1730_);
v___x_1735_ = v_reuseFailAlloc_1737_;
goto v_reusejp_1734_;
}
v_reusejp_1734_:
{
lean_object* v___x_1736_; 
v___x_1736_ = lean_array_push(v_fst_1680_, v___x_1735_);
v_exported_1720_ = v___x_1736_;
goto v___jp_1719_;
}
}
}
else
{
lean_dec(v_exported_1696_);
v_exported_1720_ = v_fst_1680_;
goto v___jp_1719_;
}
v___jp_1699_:
{
if (lean_obj_tag(v_private_1698_) == 1)
{
lean_object* v_val_1702_; lean_object* v___x_1704_; 
v_val_1702_ = lean_ctor_get(v_private_1698_, 0);
lean_inc(v_val_1702_);
lean_dec_ref_known(v_private_1698_, 1);
if (v_isShared_1693_ == 0)
{
lean_ctor_set(v___x_1692_, 0, v_val_1702_);
v___x_1704_ = v___x_1692_;
goto v_reusejp_1703_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v_val_1702_);
v___x_1704_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1703_;
}
v_reusejp_1703_:
{
lean_object* v___x_1705_; lean_object* v___x_1707_; 
v___x_1705_ = lean_array_push(v_snd_1685_, v___x_1704_);
if (v_isShared_1688_ == 0)
{
lean_ctor_set(v___x_1687_, 1, v___x_1705_);
lean_ctor_set(v___x_1687_, 0, v_server_1701_);
v___x_1707_ = v___x_1687_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v_server_1701_);
lean_ctor_set(v_reuseFailAlloc_1711_, 1, v___x_1705_);
v___x_1707_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
lean_object* v___x_1709_; 
if (v_isShared_1683_ == 0)
{
lean_ctor_set(v___x_1682_, 1, v___x_1707_);
lean_ctor_set(v___x_1682_, 0, v___y_1700_);
v___x_1709_ = v___x_1682_;
goto v_reusejp_1708_;
}
else
{
lean_object* v_reuseFailAlloc_1710_; 
v_reuseFailAlloc_1710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1710_, 0, v___y_1700_);
lean_ctor_set(v_reuseFailAlloc_1710_, 1, v___x_1707_);
v___x_1709_ = v_reuseFailAlloc_1710_;
goto v_reusejp_1708_;
}
v_reusejp_1708_:
{
v_a_1674_ = v___x_1709_;
goto v___jp_1673_;
}
}
}
}
else
{
lean_object* v___x_1714_; 
lean_dec(v_private_1698_);
lean_del_object(v___x_1692_);
if (v_isShared_1688_ == 0)
{
lean_ctor_set(v___x_1687_, 0, v_server_1701_);
v___x_1714_ = v___x_1687_;
goto v_reusejp_1713_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v_server_1701_);
lean_ctor_set(v_reuseFailAlloc_1718_, 1, v_snd_1685_);
v___x_1714_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1713_;
}
v_reusejp_1713_:
{
lean_object* v___x_1716_; 
if (v_isShared_1683_ == 0)
{
lean_ctor_set(v___x_1682_, 1, v___x_1714_);
lean_ctor_set(v___x_1682_, 0, v___y_1700_);
v___x_1716_ = v___x_1682_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v___y_1700_);
lean_ctor_set(v_reuseFailAlloc_1717_, 1, v___x_1714_);
v___x_1716_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
v_a_1674_ = v___x_1716_;
goto v___jp_1673_;
}
}
}
}
v___jp_1719_:
{
if (lean_obj_tag(v_server_1697_) == 1)
{
lean_object* v_val_1721_; lean_object* v___x_1723_; uint8_t v_isShared_1724_; uint8_t v_isSharedCheck_1729_; 
v_val_1721_ = lean_ctor_get(v_server_1697_, 0);
v_isSharedCheck_1729_ = !lean_is_exclusive(v_server_1697_);
if (v_isSharedCheck_1729_ == 0)
{
v___x_1723_ = v_server_1697_;
v_isShared_1724_ = v_isSharedCheck_1729_;
goto v_resetjp_1722_;
}
else
{
lean_inc(v_val_1721_);
lean_dec(v_server_1697_);
v___x_1723_ = lean_box(0);
v_isShared_1724_ = v_isSharedCheck_1729_;
goto v_resetjp_1722_;
}
v_resetjp_1722_:
{
lean_object* v___x_1726_; 
if (v_isShared_1724_ == 0)
{
lean_ctor_set_tag(v___x_1723_, 0);
v___x_1726_ = v___x_1723_;
goto v_reusejp_1725_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v_val_1721_);
v___x_1726_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1725_;
}
v_reusejp_1725_:
{
lean_object* v___x_1727_; 
v___x_1727_ = lean_array_push(v_fst_1684_, v___x_1726_);
v___y_1700_ = v_exported_1720_;
v_server_1701_ = v___x_1727_;
goto v___jp_1699_;
}
}
}
else
{
lean_dec(v_server_1697_);
v___y_1700_ = v_exported_1720_;
v_server_1701_ = v_fst_1684_;
goto v___jp_1699_;
}
}
}
}
else
{
lean_object* v_a_1740_; lean_object* v_a_1741_; lean_object* v___x_1743_; uint8_t v_isShared_1744_; uint8_t v_isSharedCheck_1778_; 
v_a_1740_ = lean_ctor_get(v_a_1689_, 0);
v_a_1741_ = lean_ctor_get(v_a_1689_, 1);
v_isSharedCheck_1778_ = !lean_is_exclusive(v_a_1689_);
if (v_isSharedCheck_1778_ == 0)
{
v___x_1743_ = v_a_1689_;
v_isShared_1744_ = v_isSharedCheck_1778_;
goto v_resetjp_1742_;
}
else
{
lean_inc(v_a_1741_);
lean_inc(v_a_1740_);
lean_dec(v_a_1689_);
v___x_1743_ = lean_box(0);
v_isShared_1744_ = v_isSharedCheck_1778_;
goto v_resetjp_1742_;
}
v_resetjp_1742_:
{
lean_object* v_exportEntry_x3f_1745_; lean_object* v___x_1746_; lean_object* v_exported_1747_; lean_object* v_server_1748_; lean_object* v_private_1749_; lean_object* v___y_1751_; lean_object* v_server_1752_; lean_object* v_exported_1771_; 
v_exportEntry_x3f_1745_ = lean_ctor_get(v_descr_1667_, 7);
lean_inc_ref(v_exportEntry_x3f_1745_);
lean_inc_ref(v_env_1668_);
v___x_1746_ = lean_apply_2(v_exportEntry_x3f_1745_, v_env_1668_, v_a_1741_);
v_exported_1747_ = lean_ctor_get(v___x_1746_, 0);
lean_inc(v_exported_1747_);
v_server_1748_ = lean_ctor_get(v___x_1746_, 1);
lean_inc(v_server_1748_);
v_private_1749_ = lean_ctor_get(v___x_1746_, 2);
lean_inc(v_private_1749_);
lean_dec_ref(v___x_1746_);
if (lean_obj_tag(v_exported_1747_) == 1)
{
lean_object* v_val_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; 
v_val_1775_ = lean_ctor_get(v_exported_1747_, 0);
lean_inc(v_val_1775_);
lean_dec_ref_known(v_exported_1747_, 1);
lean_inc(v_a_1740_);
v___x_1776_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1776_, 0, v_a_1740_);
lean_ctor_set(v___x_1776_, 1, v_val_1775_);
v___x_1777_ = lean_array_push(v_fst_1680_, v___x_1776_);
v_exported_1771_ = v___x_1777_;
goto v___jp_1770_;
}
else
{
lean_dec(v_exported_1747_);
v_exported_1771_ = v_fst_1680_;
goto v___jp_1770_;
}
v___jp_1750_:
{
if (lean_obj_tag(v_private_1749_) == 1)
{
lean_object* v_val_1753_; lean_object* v___x_1755_; 
v_val_1753_ = lean_ctor_get(v_private_1749_, 0);
lean_inc(v_val_1753_);
lean_dec_ref_known(v_private_1749_, 1);
if (v_isShared_1744_ == 0)
{
lean_ctor_set(v___x_1743_, 1, v_val_1753_);
v___x_1755_ = v___x_1743_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v_a_1740_);
lean_ctor_set(v_reuseFailAlloc_1763_, 1, v_val_1753_);
v___x_1755_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
lean_object* v___x_1756_; lean_object* v___x_1758_; 
v___x_1756_ = lean_array_push(v_snd_1685_, v___x_1755_);
if (v_isShared_1688_ == 0)
{
lean_ctor_set(v___x_1687_, 1, v___x_1756_);
lean_ctor_set(v___x_1687_, 0, v_server_1752_);
v___x_1758_ = v___x_1687_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1762_; 
v_reuseFailAlloc_1762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1762_, 0, v_server_1752_);
lean_ctor_set(v_reuseFailAlloc_1762_, 1, v___x_1756_);
v___x_1758_ = v_reuseFailAlloc_1762_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
lean_object* v___x_1760_; 
if (v_isShared_1683_ == 0)
{
lean_ctor_set(v___x_1682_, 1, v___x_1758_);
lean_ctor_set(v___x_1682_, 0, v___y_1751_);
v___x_1760_ = v___x_1682_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v___y_1751_);
lean_ctor_set(v_reuseFailAlloc_1761_, 1, v___x_1758_);
v___x_1760_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
v_a_1674_ = v___x_1760_;
goto v___jp_1673_;
}
}
}
}
else
{
lean_object* v___x_1765_; 
lean_dec(v_private_1749_);
lean_del_object(v___x_1743_);
lean_dec(v_a_1740_);
if (v_isShared_1688_ == 0)
{
lean_ctor_set(v___x_1687_, 0, v_server_1752_);
v___x_1765_ = v___x_1687_;
goto v_reusejp_1764_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v_server_1752_);
lean_ctor_set(v_reuseFailAlloc_1769_, 1, v_snd_1685_);
v___x_1765_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1764_;
}
v_reusejp_1764_:
{
lean_object* v___x_1767_; 
if (v_isShared_1683_ == 0)
{
lean_ctor_set(v___x_1682_, 1, v___x_1765_);
lean_ctor_set(v___x_1682_, 0, v___y_1751_);
v___x_1767_ = v___x_1682_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1768_; 
v_reuseFailAlloc_1768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1768_, 0, v___y_1751_);
lean_ctor_set(v_reuseFailAlloc_1768_, 1, v___x_1765_);
v___x_1767_ = v_reuseFailAlloc_1768_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
v_a_1674_ = v___x_1767_;
goto v___jp_1673_;
}
}
}
}
v___jp_1770_:
{
if (lean_obj_tag(v_server_1748_) == 1)
{
lean_object* v_val_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; 
v_val_1772_ = lean_ctor_get(v_server_1748_, 0);
lean_inc(v_val_1772_);
lean_dec_ref_known(v_server_1748_, 1);
lean_inc(v_a_1740_);
v___x_1773_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1773_, 0, v_a_1740_);
lean_ctor_set(v___x_1773_, 1, v_val_1772_);
v___x_1774_ = lean_array_push(v_fst_1684_, v___x_1773_);
v___y_1751_ = v_exported_1771_;
v_server_1752_ = v___x_1774_;
goto v___jp_1750_;
}
else
{
lean_dec(v_server_1748_);
v___y_1751_ = v_exported_1771_;
v_server_1752_ = v_fst_1684_;
goto v___jp_1750_;
}
}
}
}
}
}
}
v___jp_1673_:
{
size_t v___x_1675_; size_t v___x_1676_; 
v___x_1675_ = ((size_t)1ULL);
v___x_1676_ = lean_usize_add(v_i_1671_, v___x_1675_);
v_i_1671_ = v___x_1676_;
v_b_1672_ = v_a_1674_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg___boxed(lean_object* v_descr_1781_, lean_object* v_env_1782_, lean_object* v_as_1783_, lean_object* v_sz_1784_, lean_object* v_i_1785_, lean_object* v_b_1786_){
_start:
{
size_t v_sz_boxed_1787_; size_t v_i_boxed_1788_; lean_object* v_res_1789_; 
v_sz_boxed_1787_ = lean_unbox_usize(v_sz_1784_);
lean_dec(v_sz_1784_);
v_i_boxed_1788_ = lean_unbox_usize(v_i_1785_);
lean_dec(v_i_1785_);
v_res_1789_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(v_descr_1781_, v_env_1782_, v_as_1783_, v_sz_boxed_1787_, v_i_boxed_1788_, v_b_1786_);
lean_dec_ref(v_as_1783_);
return v_res_1789_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(lean_object* v_descr_1797_, lean_object* v_env_1798_, lean_object* v_s_1799_){
_start:
{
lean_object* v_newEntries_1800_; lean_object* v___x_1802_; uint8_t v_isShared_1803_; uint8_t v_isSharedCheck_1817_; 
v_newEntries_1800_ = lean_ctor_get(v_s_1799_, 2);
v_isSharedCheck_1817_ = !lean_is_exclusive(v_s_1799_);
if (v_isSharedCheck_1817_ == 0)
{
lean_object* v_unused_1818_; lean_object* v_unused_1819_; 
v_unused_1818_ = lean_ctor_get(v_s_1799_, 1);
lean_dec(v_unused_1818_);
v_unused_1819_ = lean_ctor_get(v_s_1799_, 0);
lean_dec(v_unused_1819_);
v___x_1802_ = v_s_1799_;
v_isShared_1803_ = v_isSharedCheck_1817_;
goto v_resetjp_1801_;
}
else
{
lean_inc(v_newEntries_1800_);
lean_dec(v_s_1799_);
v___x_1802_ = lean_box(0);
v_isShared_1803_ = v_isSharedCheck_1817_;
goto v_resetjp_1801_;
}
v_resetjp_1801_:
{
lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; size_t v_sz_1807_; size_t v___x_1808_; lean_object* v___x_1809_; lean_object* v_snd_1810_; lean_object* v_fst_1811_; lean_object* v_fst_1812_; lean_object* v_snd_1813_; lean_object* v___x_1815_; 
v___x_1804_ = lean_array_mk(v_newEntries_1800_);
v___x_1805_ = l_Array_reverse___redArg(v___x_1804_);
v___x_1806_ = ((lean_object*)(l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__2));
v_sz_1807_ = lean_array_size(v___x_1805_);
v___x_1808_ = ((size_t)0ULL);
v___x_1809_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(v_descr_1797_, v_env_1798_, v___x_1805_, v_sz_1807_, v___x_1808_, v___x_1806_);
lean_dec_ref(v___x_1805_);
v_snd_1810_ = lean_ctor_get(v___x_1809_, 1);
lean_inc(v_snd_1810_);
v_fst_1811_ = lean_ctor_get(v___x_1809_, 0);
lean_inc(v_fst_1811_);
lean_dec_ref(v___x_1809_);
v_fst_1812_ = lean_ctor_get(v_snd_1810_, 0);
lean_inc(v_fst_1812_);
v_snd_1813_ = lean_ctor_get(v_snd_1810_, 1);
lean_inc(v_snd_1813_);
lean_dec(v_snd_1810_);
if (v_isShared_1803_ == 0)
{
lean_ctor_set(v___x_1802_, 2, v_snd_1813_);
lean_ctor_set(v___x_1802_, 1, v_fst_1812_);
lean_ctor_set(v___x_1802_, 0, v_fst_1811_);
v___x_1815_ = v___x_1802_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v_fst_1811_);
lean_ctor_set(v_reuseFailAlloc_1816_, 1, v_fst_1812_);
lean_ctor_set(v_reuseFailAlloc_1816_, 2, v_snd_1813_);
v___x_1815_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
return v___x_1815_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_exportEntriesFn(lean_object* v_00_u03b1_1820_, lean_object* v_00_u03b2_1821_, lean_object* v_00_u03c3_1822_, lean_object* v_descr_1823_, lean_object* v_env_1824_, lean_object* v_s_1825_){
_start:
{
lean_object* v___x_1826_; 
v___x_1826_ = l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(v_descr_1823_, v_env_1824_, v_s_1825_);
return v___x_1826_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0(lean_object* v_00_u03b1_1827_, lean_object* v_00_u03b2_1828_, lean_object* v_00_u03c3_1829_, lean_object* v_descr_1830_, lean_object* v_env_1831_, lean_object* v_as_1832_, size_t v_sz_1833_, size_t v_i_1834_, lean_object* v_b_1835_){
_start:
{
lean_object* v___x_1836_; 
v___x_1836_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___redArg(v_descr_1830_, v_env_1831_, v_as_1832_, v_sz_1833_, v_i_1834_, v_b_1835_);
return v___x_1836_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0___boxed(lean_object* v_00_u03b1_1837_, lean_object* v_00_u03b2_1838_, lean_object* v_00_u03c3_1839_, lean_object* v_descr_1840_, lean_object* v_env_1841_, lean_object* v_as_1842_, lean_object* v_sz_1843_, lean_object* v_i_1844_, lean_object* v_b_1845_){
_start:
{
size_t v_sz_boxed_1846_; size_t v_i_boxed_1847_; lean_object* v_res_1848_; 
v_sz_boxed_1846_ = lean_unbox_usize(v_sz_1843_);
lean_dec(v_sz_1843_);
v_i_boxed_1847_ = lean_unbox_usize(v_i_1844_);
lean_dec(v_i_1844_);
v_res_1848_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ScopedEnvExtension_exportEntriesFn_spec__0(v_00_u03b1_1837_, v_00_u03b2_1838_, v_00_u03c3_1839_, v_descr_1840_, v_env_1841_, v_as_1842_, v_sz_boxed_1846_, v_i_boxed_1847_, v_b_1845_);
lean_dec_ref(v_as_1842_);
return v_res_1848_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4(lean_object* v_x_1849_, lean_object* v___y_1850_){
_start:
{
lean_object* v___x_1852_; lean_object* v___x_1853_; 
v___x_1852_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___closed__1));
v___x_1853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1853_, 0, v___x_1852_);
return v___x_1853_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4___boxed(lean_object* v_x_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_){
_start:
{
lean_object* v_res_1857_; 
v_res_1857_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4(v_x_1854_, v___y_1855_);
lean_dec_ref(v___y_1855_);
lean_dec_ref(v_x_1854_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0(lean_object* v_s_1858_, lean_object* v_x_1859_){
_start:
{
lean_inc_ref(v_s_1858_);
return v_s_1858_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0___boxed(lean_object* v_s_1860_, lean_object* v_x_1861_){
_start:
{
lean_object* v_res_1862_; 
v_res_1862_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0(v_s_1860_, v_x_1861_);
lean_dec_ref(v_x_1861_);
lean_dec_ref(v_s_1860_);
return v_res_1862_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1(lean_object* v_x_1865_, lean_object* v_x_1866_){
_start:
{
lean_object* v___x_1867_; 
v___x_1867_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___closed__0));
return v___x_1867_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___boxed(lean_object* v_x_1868_, lean_object* v_x_1869_){
_start:
{
lean_object* v_res_1870_; 
v_res_1870_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1(v_x_1868_, v_x_1869_);
lean_dec_ref(v_x_1869_);
lean_dec_ref(v_x_1868_);
return v_res_1870_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2(lean_object* v_x_1871_){
_start:
{
lean_object* v___x_1872_; 
v___x_1872_ = lean_box(0);
return v___x_1872_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2___boxed(lean_object* v_x_1873_){
_start:
{
lean_object* v_res_1874_; 
v_res_1874_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2(v_x_1873_);
lean_dec_ref(v_x_1873_);
return v_res_1874_;
}
}
static lean_object* _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_1879_; 
v___x_1879_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_1879_;
}
}
static lean_object* _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5(void){
_start:
{
lean_object* v___f_1880_; lean_object* v___f_1881_; lean_object* v___f_1882_; lean_object* v___f_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; 
v___f_1880_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__3));
v___f_1881_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__2));
v___f_1882_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__1));
v___f_1883_ = ((lean_object*)(l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__0));
v___x_1884_ = lean_box(0);
v___x_1885_ = lean_obj_once(&l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4, &l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4_once, _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__4);
v___x_1886_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1886_, 0, v___x_1885_);
lean_ctor_set(v___x_1886_, 1, v___x_1884_);
lean_ctor_set(v___x_1886_, 2, v___f_1883_);
lean_ctor_set(v___x_1886_, 3, v___f_1882_);
lean_ctor_set(v___x_1886_, 4, v___f_1881_);
lean_ctor_set(v___x_1886_, 5, v___f_1880_);
return v___x_1886_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default___redArg(lean_object* v_inst_1887_){
_start:
{
lean_object* v___f_1888_; lean_object* v___f_1889_; lean_object* v___f_1890_; lean_object* v___f_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; uint8_t v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; 
v___f_1888_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__0));
v___f_1889_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1889_, 0, v_inst_1887_);
v___f_1890_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__1));
v___f_1891_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__2));
v___x_1892_ = lean_box(0);
v___x_1893_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__3);
v___x_1894_ = ((lean_object*)(l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__4));
v___x_1895_ = 0;
v___x_1896_ = lean_box(0);
v___x_1897_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5, &l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___closed__5);
v___x_1898_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1898_, 0, v___x_1892_);
lean_ctor_set(v___x_1898_, 1, v___x_1893_);
lean_ctor_set(v___x_1898_, 2, v___f_1888_);
lean_ctor_set(v___x_1898_, 3, v___f_1889_);
lean_ctor_set(v___x_1898_, 4, v___f_1890_);
lean_ctor_set(v___x_1898_, 5, v___f_1890_);
lean_ctor_set(v___x_1898_, 6, v___x_1894_);
lean_ctor_set(v___x_1898_, 7, v___f_1891_);
lean_ctor_set(v___x_1898_, 8, v___x_1896_);
lean_ctor_set(v___x_1898_, 9, v___x_1897_);
lean_ctor_set_uint8(v___x_1898_, sizeof(void*)*10, v___x_1895_);
lean_ctor_set_uint8(v___x_1898_, sizeof(void*)*10 + 1, v___x_1895_);
v___x_1899_ = lean_obj_once(&l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5, &l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5_once, _init_l_Lean_instInhabitedScopedEnvExtension_default___redArg___closed__5);
v___x_1900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1898_);
lean_ctor_set(v___x_1900_, 1, v___x_1899_);
return v___x_1900_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension_default(lean_object* v_00_u03b1_1901_, lean_object* v_00_u03b2_1902_, lean_object* v_00_u03c3_1903_, lean_object* v_inst_1904_){
_start:
{
lean_object* v___x_1905_; 
v___x_1905_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg(v_inst_1904_);
return v___x_1905_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension___redArg(lean_object* v_inst_1906_){
_start:
{
lean_object* v___x_1907_; 
v___x_1907_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg(v_inst_1906_);
return v___x_1907_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedScopedEnvExtension(lean_object* v_a_1908_, lean_object* v_inst_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_){
_start:
{
lean_object* v___x_1912_; 
v___x_1912_ = l_Lean_instInhabitedScopedEnvExtension_default___redArg(v_inst_1909_);
return v___x_1912_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; 
v___x_1916_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_initFn___closed__0_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_));
v___x_1917_ = lean_st_mk_ref(v___x_1916_);
v___x_1918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1917_);
return v___x_1918_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2____boxed(lean_object* v_a_1919_){
_start:
{
lean_object* v_res_1920_; 
v_res_1920_ = l___private_Lean_ScopedEnvExtension_0__Lean_initFn_00___x40_Lean_ScopedEnvExtension_3284267871____hygCtx___hyg_2_();
return v_res_1920_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0(lean_object* v_x_1921_){
_start:
{
lean_object* v___x_1922_; 
v___x_1922_ = ((lean_object*)(l_Lean_ScopedEnvExtension_exportEntriesFn___redArg___closed__0));
return v___x_1922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0___boxed(lean_object* v_x_1923_){
_start:
{
lean_object* v_res_1924_; 
v_res_1924_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__0(v_x_1923_);
lean_dec_ref(v_x_1923_);
return v_res_1924_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1(lean_object* v_s_1928_){
_start:
{
lean_object* v_newEntries_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; 
v_newEntries_1929_ = lean_ctor_get(v_s_1928_, 2);
v___x_1930_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___closed__1));
v___x_1931_ = l_List_lengthTR___redArg(v_newEntries_1929_);
v___x_1932_ = l_Nat_reprFast(v___x_1931_);
lean_dec(v___x_1931_);
v___x_1933_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1933_, 0, v___x_1932_);
v___x_1934_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1934_, 0, v___x_1930_);
lean_ctor_set(v___x_1934_, 1, v___x_1933_);
return v___x_1934_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1___boxed(lean_object* v_s_1935_){
_start:
{
lean_object* v_res_1936_; 
v_res_1936_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___lam__1(v_s_1935_);
lean_dec_ref(v_s_1935_);
return v_res_1936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(lean_object* v_descr_1941_, lean_object* v_addImported_1942_){
_start:
{
lean_object* v_name_1944_; uint8_t v_trackGen_1945_; uint8_t v_logWrites_1946_; lean_object* v_entryDecl_x3f_1947_; lean_object* v___f_1948_; lean_object* v___f_1949_; 
v_name_1944_ = lean_ctor_get(v_descr_1941_, 0);
v_trackGen_1945_ = lean_ctor_get_uint8(v_descr_1941_, sizeof(void*)*10);
v_logWrites_1946_ = lean_ctor_get_uint8(v_descr_1941_, sizeof(void*)*10 + 1);
v_entryDecl_x3f_1947_ = lean_ctor_get(v_descr_1941_, 8);
v___f_1948_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__0));
v___f_1949_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__1));
if (v_logWrites_1946_ == 0)
{
goto v___jp_1950_;
}
else
{
if (lean_obj_tag(v_entryDecl_x3f_1947_) == 0)
{
lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; 
lean_inc(v_name_1944_);
lean_dec_ref(v_addImported_1942_);
lean_dec_ref(v_descr_1941_);
v___x_1980_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__2));
v___x_1981_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1944_, v_logWrites_1946_);
v___x_1982_ = lean_string_append(v___x_1980_, v___x_1981_);
lean_dec_ref(v___x_1981_);
v___x_1983_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___closed__3));
v___x_1984_ = lean_string_append(v___x_1982_, v___x_1983_);
v___x_1985_ = lean_mk_io_user_error(v___x_1984_);
v___x_1986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1986_, 0, v___x_1985_);
return v___x_1986_;
}
else
{
goto v___jp_1950_;
}
}
v___jp_1950_:
{
lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; 
lean_inc_ref_n(v_descr_1941_, 3);
v___x_1951_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_mkInitial___boxed), 5, 4);
lean_closure_set(v___x_1951_, 0, lean_box(0));
lean_closure_set(v___x_1951_, 1, lean_box(0));
lean_closure_set(v___x_1951_, 2, lean_box(0));
lean_closure_set(v___x_1951_, 3, v_descr_1941_);
v___x_1952_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addEntryFn), 6, 4);
lean_closure_set(v___x_1952_, 0, lean_box(0));
lean_closure_set(v___x_1952_, 1, lean_box(0));
lean_closure_set(v___x_1952_, 2, lean_box(0));
lean_closure_set(v___x_1952_, 3, v_descr_1941_);
v___x_1953_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_exportEntriesFn), 6, 4);
lean_closure_set(v___x_1953_, 0, lean_box(0));
lean_closure_set(v___x_1953_, 1, lean_box(0));
lean_closure_set(v___x_1953_, 2, lean_box(0));
lean_closure_set(v___x_1953_, 3, v_descr_1941_);
v___x_1954_ = lean_box(2);
v___x_1955_ = lean_box(0);
lean_inc(v_name_1944_);
v___x_1956_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_1956_, 0, v_name_1944_);
lean_ctor_set(v___x_1956_, 1, v___x_1951_);
lean_ctor_set(v___x_1956_, 2, v_addImported_1942_);
lean_ctor_set(v___x_1956_, 3, v___x_1952_);
lean_ctor_set(v___x_1956_, 4, v___x_1953_);
lean_ctor_set(v___x_1956_, 5, v___f_1949_);
lean_ctor_set(v___x_1956_, 6, v___x_1954_);
lean_ctor_set(v___x_1956_, 7, v___x_1955_);
lean_ctor_set_uint8(v___x_1956_, sizeof(void*)*8, v_trackGen_1945_);
lean_ctor_set_uint8(v___x_1956_, sizeof(void*)*8 + 1, v_logWrites_1946_);
v___x_1957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1957_, 0, v___x_1956_);
lean_ctor_set(v___x_1957_, 1, v___f_1948_);
v___x_1958_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_1957_);
if (lean_obj_tag(v___x_1958_) == 0)
{
lean_object* v_a_1959_; lean_object* v___x_1961_; uint8_t v_isShared_1962_; uint8_t v_isSharedCheck_1971_; 
v_a_1959_ = lean_ctor_get(v___x_1958_, 0);
v_isSharedCheck_1971_ = !lean_is_exclusive(v___x_1958_);
if (v_isSharedCheck_1971_ == 0)
{
v___x_1961_ = v___x_1958_;
v_isShared_1962_ = v_isSharedCheck_1971_;
goto v_resetjp_1960_;
}
else
{
lean_inc(v_a_1959_);
lean_dec(v___x_1958_);
v___x_1961_ = lean_box(0);
v_isShared_1962_ = v_isSharedCheck_1971_;
goto v_resetjp_1960_;
}
v_resetjp_1960_:
{
lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1969_; 
v___x_1963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1963_, 0, v_descr_1941_);
lean_ctor_set(v___x_1963_, 1, v_a_1959_);
v___x_1964_ = l_Lean_scopedEnvExtensionsRef;
v___x_1965_ = lean_st_ref_take(v___x_1964_);
lean_inc_ref(v___x_1963_);
v___x_1966_ = lean_array_push(v___x_1965_, v___x_1963_);
v___x_1967_ = lean_st_ref_put(v___x_1964_, v___x_1966_);
if (v_isShared_1962_ == 0)
{
lean_ctor_set(v___x_1961_, 0, v___x_1963_);
v___x_1969_ = v___x_1961_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v___x_1963_);
v___x_1969_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
return v___x_1969_;
}
}
}
else
{
lean_object* v_a_1972_; lean_object* v___x_1974_; uint8_t v_isShared_1975_; uint8_t v_isSharedCheck_1979_; 
lean_dec_ref(v_descr_1941_);
v_a_1972_ = lean_ctor_get(v___x_1958_, 0);
v_isSharedCheck_1979_ = !lean_is_exclusive(v___x_1958_);
if (v_isSharedCheck_1979_ == 0)
{
v___x_1974_ = v___x_1958_;
v_isShared_1975_ = v_isSharedCheck_1979_;
goto v_resetjp_1973_;
}
else
{
lean_inc(v_a_1972_);
lean_dec(v___x_1958_);
v___x_1974_ = lean_box(0);
v_isShared_1975_ = v_isSharedCheck_1979_;
goto v_resetjp_1973_;
}
v_resetjp_1973_:
{
lean_object* v___x_1977_; 
if (v_isShared_1975_ == 0)
{
v___x_1977_ = v___x_1974_;
goto v_reusejp_1976_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v_a_1972_);
v___x_1977_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1976_;
}
v_reusejp_1976_:
{
return v___x_1977_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg___boxed(lean_object* v_descr_1987_, lean_object* v_addImported_1988_, lean_object* v_a_1989_){
_start:
{
lean_object* v_res_1990_; 
v_res_1990_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_descr_1987_, v_addImported_1988_);
return v_res_1990_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe(lean_object* v_00_u03b1_1991_, lean_object* v_00_u03b2_1992_, lean_object* v_00_u03c3_1993_, lean_object* v_descr_1994_, lean_object* v_addImported_1995_){
_start:
{
lean_object* v___x_1997_; 
v___x_1997_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_descr_1994_, v_addImported_1995_);
return v___x_1997_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___boxed(lean_object* v_00_u03b1_1998_, lean_object* v_00_u03b2_1999_, lean_object* v_00_u03c3_2000_, lean_object* v_descr_2001_, lean_object* v_addImported_2002_, lean_object* v_a_2003_){
_start:
{
lean_object* v_res_2004_; 
v_res_2004_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe(v_00_u03b1_1998_, v_00_u03b2_1999_, v_00_u03c3_2000_, v_descr_2001_, v_addImported_2002_);
return v_res_2004_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___redArg(lean_object* v_descr_2005_){
_start:
{
lean_object* v___x_2007_; lean_object* v___x_2008_; 
lean_inc_ref(v_descr_2005_);
v___x_2007_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addImportedFn___boxed), 7, 4);
lean_closure_set(v___x_2007_, 0, lean_box(0));
lean_closure_set(v___x_2007_, 1, lean_box(0));
lean_closure_set(v___x_2007_, 2, lean_box(0));
lean_closure_set(v___x_2007_, 3, v_descr_2005_);
v___x_2008_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_descr_2005_, v___x_2007_);
return v___x_2008_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___redArg___boxed(lean_object* v_descr_2009_, lean_object* v_a_2010_){
_start:
{
lean_object* v_res_2011_; 
v_res_2011_ = l_Lean_registerScopedEnvExtension___redArg(v_descr_2009_);
return v_res_2011_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension(lean_object* v_00_u03b1_2012_, lean_object* v_00_u03b2_2013_, lean_object* v_00_u03c3_2014_, lean_object* v_descr_2015_){
_start:
{
lean_object* v___x_2017_; 
v___x_2017_ = l_Lean_registerScopedEnvExtension___redArg(v_descr_2015_);
return v___x_2017_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerScopedEnvExtension___boxed(lean_object* v_00_u03b1_2018_, lean_object* v_00_u03b2_2019_, lean_object* v_00_u03c3_2020_, lean_object* v_descr_2021_, lean_object* v_a_2022_){
_start:
{
lean_object* v_res_2023_; 
v_res_2023_ = l_Lean_registerScopedEnvExtension(v_00_u03b1_2018_, v_00_u03b2_2019_, v_00_u03c3_2020_, v_descr_2021_);
return v_res_2023_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___lam__0(lean_object* v_f_2024_, lean_object* v_ps_2025_){
_start:
{
lean_object* v_importedEntries_2026_; lean_object* v_state_2027_; lean_object* v___x_2029_; uint8_t v_isShared_2030_; uint8_t v_isSharedCheck_2035_; 
v_importedEntries_2026_ = lean_ctor_get(v_ps_2025_, 0);
v_state_2027_ = lean_ctor_get(v_ps_2025_, 1);
v_isSharedCheck_2035_ = !lean_is_exclusive(v_ps_2025_);
if (v_isSharedCheck_2035_ == 0)
{
v___x_2029_ = v_ps_2025_;
v_isShared_2030_ = v_isSharedCheck_2035_;
goto v_resetjp_2028_;
}
else
{
lean_inc(v_state_2027_);
lean_inc(v_importedEntries_2026_);
lean_dec(v_ps_2025_);
v___x_2029_ = lean_box(0);
v_isShared_2030_ = v_isSharedCheck_2035_;
goto v_resetjp_2028_;
}
v_resetjp_2028_:
{
lean_object* v___x_2031_; lean_object* v___x_2033_; 
v___x_2031_ = lean_apply_1(v_f_2024_, v_state_2027_);
if (v_isShared_2030_ == 0)
{
lean_ctor_set(v___x_2029_, 1, v___x_2031_);
v___x_2033_ = v___x_2029_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2034_; 
v_reuseFailAlloc_2034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2034_, 0, v_importedEntries_2026_);
lean_ctor_set(v_reuseFailAlloc_2034_, 1, v___x_2031_);
v___x_2033_ = v_reuseFailAlloc_2034_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
return v___x_2033_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0(lean_object* v_as_2036_, size_t v_i_2037_, size_t v_stop_2038_, lean_object* v_b_2039_){
_start:
{
uint8_t v___x_2040_; 
v___x_2040_ = lean_usize_dec_eq(v_i_2037_, v_stop_2038_);
if (v___x_2040_ == 0)
{
lean_object* v___x_2041_; lean_object* v___x_2042_; size_t v___x_2043_; size_t v___x_2044_; 
v___x_2041_ = lean_array_uget_borrowed(v_as_2036_, v_i_2037_);
lean_inc(v___x_2041_);
v___x_2042_ = l_Lean_Environment_logDeclChange(v_b_2039_, v___x_2041_);
v___x_2043_ = ((size_t)1ULL);
v___x_2044_ = lean_usize_add(v_i_2037_, v___x_2043_);
v_i_2037_ = v___x_2044_;
v_b_2039_ = v___x_2042_;
goto _start;
}
else
{
return v_b_2039_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0___boxed(lean_object* v_as_2046_, lean_object* v_i_2047_, lean_object* v_stop_2048_, lean_object* v_b_2049_){
_start:
{
size_t v_i_boxed_2050_; size_t v_stop_boxed_2051_; lean_object* v_res_2052_; 
v_i_boxed_2050_ = lean_unbox_usize(v_i_2047_);
lean_dec(v_i_2047_);
v_stop_boxed_2051_ = lean_unbox_usize(v_stop_2048_);
lean_dec(v_stop_2048_);
v_res_2052_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0(v_as_2046_, v_i_boxed_2050_, v_stop_boxed_2051_, v_b_2049_);
lean_dec_ref(v_as_2046_);
return v_res_2052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(lean_object* v_ext_2053_, lean_object* v_env_2054_, uint8_t v_changed_2055_, lean_object* v_f_2056_, lean_object* v_changedDecls_2057_){
_start:
{
lean_object* v___f_2058_; uint8_t v___y_2060_; lean_object* v___y_2061_; 
v___f_2058_ = lean_alloc_closure((void*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2058_, 0, v_f_2056_);
if (v_changed_2055_ == 0)
{
v___y_2060_ = v_changed_2055_;
v___y_2061_ = v_env_2054_;
goto v___jp_2059_;
}
else
{
lean_object* v_descr_2067_; uint8_t v___x_2068_; 
v_descr_2067_ = lean_ctor_get(v_ext_2053_, 0);
v___x_2068_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_2067_);
if (v___x_2068_ == 0)
{
v___y_2060_ = v___x_2068_;
v___y_2061_ = v_env_2054_;
goto v___jp_2059_;
}
else
{
uint8_t v_logWrites_2069_; 
v_logWrites_2069_ = lean_ctor_get_uint8(v_descr_2067_, sizeof(void*)*10 + 1);
if (v_logWrites_2069_ == 0)
{
v___y_2060_ = v___x_2068_;
v___y_2061_ = v_env_2054_;
goto v___jp_2059_;
}
else
{
lean_object* v___x_2070_; lean_object* v___x_2071_; uint8_t v___x_2072_; 
v___x_2070_ = lean_unsigned_to_nat(0u);
v___x_2071_ = lean_array_get_size(v_changedDecls_2057_);
v___x_2072_ = lean_nat_dec_lt(v___x_2070_, v___x_2071_);
if (v___x_2072_ == 0)
{
v___y_2060_ = v___x_2068_;
v___y_2061_ = v_env_2054_;
goto v___jp_2059_;
}
else
{
size_t v___x_2073_; size_t v___x_2074_; lean_object* v___x_2075_; 
v___x_2073_ = ((size_t)0ULL);
v___x_2074_ = lean_usize_of_nat(v___x_2071_);
v___x_2075_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes_spec__0(v_changedDecls_2057_, v___x_2073_, v___x_2074_, v_env_2054_);
v___y_2060_ = v___x_2068_;
v___y_2061_ = v___x_2075_;
goto v___jp_2059_;
}
}
}
}
v___jp_2059_:
{
lean_object* v_ext_2062_; lean_object* v_toEnvExtension_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; 
v_ext_2062_ = lean_ctor_get(v_ext_2053_, 1);
lean_inc_ref(v_ext_2062_);
lean_dec_ref(v_ext_2053_);
v_toEnvExtension_2063_ = lean_ctor_get(v_ext_2062_, 0);
lean_inc_ref(v_toEnvExtension_2063_);
lean_dec_ref(v_ext_2062_);
v___x_2064_ = lean_box(1);
v___x_2065_ = lean_box(0);
v___x_2066_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2063_, v___y_2061_, v___f_2058_, v___x_2064_, v___x_2065_, v___y_2060_);
return v___x_2066_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg___boxed(lean_object* v_ext_2076_, lean_object* v_env_2077_, lean_object* v_changed_2078_, lean_object* v_f_2079_, lean_object* v_changedDecls_2080_){
_start:
{
uint8_t v_changed_boxed_2081_; lean_object* v_res_2082_; 
v_changed_boxed_2081_ = lean_unbox(v_changed_2078_);
v_res_2082_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2076_, v_env_2077_, v_changed_boxed_2081_, v_f_2079_, v_changedDecls_2080_);
lean_dec_ref(v_changedDecls_2080_);
return v_res_2082_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes(lean_object* v_00_u03b1_2083_, lean_object* v_00_u03b2_2084_, lean_object* v_00_u03c3_2085_, lean_object* v_ext_2086_, lean_object* v_env_2087_, uint8_t v_changed_2088_, lean_object* v_f_2089_, lean_object* v_changedDecls_2090_){
_start:
{
lean_object* v___x_2091_; 
v___x_2091_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2086_, v_env_2087_, v_changed_2088_, v_f_2089_, v_changedDecls_2090_);
return v___x_2091_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___boxed(lean_object* v_00_u03b1_2092_, lean_object* v_00_u03b2_2093_, lean_object* v_00_u03c3_2094_, lean_object* v_ext_2095_, lean_object* v_env_2096_, lean_object* v_changed_2097_, lean_object* v_f_2098_, lean_object* v_changedDecls_2099_){
_start:
{
uint8_t v_changed_boxed_2100_; lean_object* v_res_2101_; 
v_changed_boxed_2100_ = lean_unbox(v_changed_2097_);
v_res_2101_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes(v_00_u03b1_2092_, v_00_u03b2_2093_, v_00_u03c3_2094_, v_ext_2095_, v_env_2096_, v_changed_boxed_2100_, v_f_2098_, v_changedDecls_2099_);
lean_dec_ref(v_changedDecls_2099_);
return v_res_2101_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0(uint8_t v___x_2102_, lean_object* v_s_2103_){
_start:
{
lean_object* v_stateStack_2104_; 
v_stateStack_2104_ = lean_ctor_get(v_s_2103_, 0);
if (lean_obj_tag(v_stateStack_2104_) == 0)
{
return v_s_2103_;
}
else
{
lean_object* v_head_2105_; lean_object* v_scopedEntries_2106_; lean_object* v_newEntries_2107_; lean_object* v___x_2109_; uint8_t v_isShared_2110_; uint8_t v_isSharedCheck_2127_; 
lean_inc_ref(v_stateStack_2104_);
v_head_2105_ = lean_ctor_get(v_stateStack_2104_, 0);
lean_inc(v_head_2105_);
v_scopedEntries_2106_ = lean_ctor_get(v_s_2103_, 1);
v_newEntries_2107_ = lean_ctor_get(v_s_2103_, 2);
v_isSharedCheck_2127_ = !lean_is_exclusive(v_s_2103_);
if (v_isSharedCheck_2127_ == 0)
{
lean_object* v_unused_2128_; 
v_unused_2128_ = lean_ctor_get(v_s_2103_, 0);
lean_dec(v_unused_2128_);
v___x_2109_ = v_s_2103_;
v_isShared_2110_ = v_isSharedCheck_2127_;
goto v_resetjp_2108_;
}
else
{
lean_inc(v_newEntries_2107_);
lean_inc(v_scopedEntries_2106_);
lean_dec(v_s_2103_);
v___x_2109_ = lean_box(0);
v_isShared_2110_ = v_isSharedCheck_2127_;
goto v_resetjp_2108_;
}
v_resetjp_2108_:
{
lean_object* v_state_2111_; lean_object* v_activeScopes_2112_; lean_object* v___x_2114_; uint8_t v_isShared_2115_; uint8_t v_isSharedCheck_2125_; 
v_state_2111_ = lean_ctor_get(v_head_2105_, 0);
v_activeScopes_2112_ = lean_ctor_get(v_head_2105_, 1);
v_isSharedCheck_2125_ = !lean_is_exclusive(v_head_2105_);
if (v_isSharedCheck_2125_ == 0)
{
lean_object* v_unused_2126_; 
v_unused_2126_ = lean_ctor_get(v_head_2105_, 2);
lean_dec(v_unused_2126_);
v___x_2114_ = v_head_2105_;
v_isShared_2115_ = v_isSharedCheck_2125_;
goto v_resetjp_2113_;
}
else
{
lean_inc(v_activeScopes_2112_);
lean_inc(v_state_2111_);
lean_dec(v_head_2105_);
v___x_2114_ = lean_box(0);
v_isShared_2115_ = v_isSharedCheck_2125_;
goto v_resetjp_2113_;
}
v_resetjp_2113_:
{
uint8_t v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2119_; 
v___x_2116_ = 1;
v___x_2117_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
if (v_isShared_2115_ == 0)
{
lean_ctor_set(v___x_2114_, 2, v___x_2117_);
v___x_2119_ = v___x_2114_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v_state_2111_);
lean_ctor_set(v_reuseFailAlloc_2124_, 1, v_activeScopes_2112_);
lean_ctor_set(v_reuseFailAlloc_2124_, 2, v___x_2117_);
v___x_2119_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
lean_object* v___x_2120_; lean_object* v___x_2122_; 
lean_ctor_set_uint8(v___x_2119_, sizeof(void*)*3, v___x_2116_);
lean_ctor_set_uint8(v___x_2119_, sizeof(void*)*3 + 1, v___x_2102_);
v___x_2120_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2120_, 0, v___x_2119_);
lean_ctor_set(v___x_2120_, 1, v_stateStack_2104_);
if (v_isShared_2110_ == 0)
{
lean_ctor_set(v___x_2109_, 0, v___x_2120_);
v___x_2122_ = v___x_2109_;
goto v_reusejp_2121_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v___x_2120_);
lean_ctor_set(v_reuseFailAlloc_2123_, 1, v_scopedEntries_2106_);
lean_ctor_set(v_reuseFailAlloc_2123_, 2, v_newEntries_2107_);
v___x_2122_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2121_;
}
v_reusejp_2121_:
{
return v___x_2122_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0___boxed(lean_object* v___x_2129_, lean_object* v_s_2130_){
_start:
{
uint8_t v___x_59__boxed_2131_; lean_object* v_res_2132_; 
v___x_59__boxed_2131_ = lean_unbox(v___x_2129_);
v_res_2132_ = l_Lean_ScopedEnvExtension_pushScope___redArg___lam__0(v___x_59__boxed_2131_, v_s_2130_);
return v_res_2132_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope___redArg(lean_object* v_ext_2136_, lean_object* v_env_2137_){
_start:
{
uint8_t v___x_2138_; lean_object* v___f_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; 
v___x_2138_ = 0;
v___f_2139_ = ((lean_object*)(l_Lean_ScopedEnvExtension_pushScope___redArg___closed__0));
v___x_2140_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_2141_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2136_, v_env_2137_, v___x_2138_, v___f_2139_, v___x_2140_);
return v___x_2141_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_pushScope(lean_object* v_00_u03b1_2142_, lean_object* v_00_u03b2_2143_, lean_object* v_00_u03c3_2144_, lean_object* v_ext_2145_, lean_object* v_env_2146_){
_start:
{
lean_object* v___x_2147_; 
v___x_2147_ = l_Lean_ScopedEnvExtension_pushScope___redArg(v_ext_2145_, v_env_2146_);
return v___x_2147_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope___redArg___lam__0(lean_object* v_tail_2148_, lean_object* v_s_2149_){
_start:
{
lean_object* v_scopedEntries_2150_; lean_object* v_newEntries_2151_; lean_object* v___x_2153_; uint8_t v_isShared_2154_; uint8_t v_isSharedCheck_2158_; 
v_scopedEntries_2150_ = lean_ctor_get(v_s_2149_, 1);
v_newEntries_2151_ = lean_ctor_get(v_s_2149_, 2);
v_isSharedCheck_2158_ = !lean_is_exclusive(v_s_2149_);
if (v_isSharedCheck_2158_ == 0)
{
lean_object* v_unused_2159_; 
v_unused_2159_ = lean_ctor_get(v_s_2149_, 0);
lean_dec(v_unused_2159_);
v___x_2153_ = v_s_2149_;
v_isShared_2154_ = v_isSharedCheck_2158_;
goto v_resetjp_2152_;
}
else
{
lean_inc(v_newEntries_2151_);
lean_inc(v_scopedEntries_2150_);
lean_dec(v_s_2149_);
v___x_2153_ = lean_box(0);
v_isShared_2154_ = v_isSharedCheck_2158_;
goto v_resetjp_2152_;
}
v_resetjp_2152_:
{
lean_object* v___x_2156_; 
if (v_isShared_2154_ == 0)
{
lean_ctor_set(v___x_2153_, 0, v_tail_2148_);
v___x_2156_ = v___x_2153_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v_tail_2148_);
lean_ctor_set(v_reuseFailAlloc_2157_, 1, v_scopedEntries_2150_);
lean_ctor_set(v_reuseFailAlloc_2157_, 2, v_newEntries_2151_);
v___x_2156_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
return v___x_2156_;
}
}
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0(void){
_start:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; 
v___x_2160_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0);
v___x_2161_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2160_);
return v___x_2161_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope___redArg(lean_object* v_ext_2162_, lean_object* v_env_2163_){
_start:
{
lean_object* v_ext_2164_; lean_object* v_toEnvExtension_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; uint8_t v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v_state_2171_; lean_object* v_stateStack_2172_; 
v_ext_2164_ = lean_ctor_get(v_ext_2162_, 1);
v_toEnvExtension_2165_ = lean_ctor_get(v_ext_2164_, 0);
v___x_2166_ = lean_box(1);
v___x_2167_ = lean_box(0);
v___x_2168_ = 0;
v___x_2169_ = lean_obj_once(&l_Lean_ScopedEnvExtension_popScope___redArg___closed__0, &l_Lean_ScopedEnvExtension_popScope___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0);
v___x_2170_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2169_, v_toEnvExtension_2165_, v_env_2163_, v___x_2166_, v___x_2167_, v___x_2168_);
v_state_2171_ = lean_ctor_get(v___x_2170_, 1);
lean_inc(v_state_2171_);
lean_dec(v___x_2170_);
v_stateStack_2172_ = lean_ctor_get(v_state_2171_, 0);
lean_inc(v_stateStack_2172_);
lean_dec(v_state_2171_);
if (lean_obj_tag(v_stateStack_2172_) == 1)
{
lean_object* v_tail_2173_; 
v_tail_2173_ = lean_ctor_get(v_stateStack_2172_, 1);
lean_inc(v_tail_2173_);
if (lean_obj_tag(v_tail_2173_) == 1)
{
lean_object* v_head_2174_; uint8_t v_scopeChanged_2175_; lean_object* v_scopeChangedDecls_2176_; lean_object* v___f_2177_; lean_object* v___x_2178_; 
v_head_2174_ = lean_ctor_get(v_stateStack_2172_, 0);
lean_inc(v_head_2174_);
lean_dec_ref_known(v_stateStack_2172_, 2);
v_scopeChanged_2175_ = lean_ctor_get_uint8(v_head_2174_, sizeof(void*)*3 + 1);
v_scopeChangedDecls_2176_ = lean_ctor_get(v_head_2174_, 2);
lean_inc_ref(v_scopeChangedDecls_2176_);
lean_dec(v_head_2174_);
v___f_2177_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_popScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2177_, 0, v_tail_2173_);
v___x_2178_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2162_, v_env_2163_, v_scopeChanged_2175_, v___f_2177_, v_scopeChangedDecls_2176_);
lean_dec_ref(v_scopeChangedDecls_2176_);
return v___x_2178_;
}
else
{
lean_dec_ref_known(v_stateStack_2172_, 2);
lean_dec(v_tail_2173_);
lean_dec_ref(v_ext_2162_);
return v_env_2163_;
}
}
else
{
lean_dec(v_stateStack_2172_);
lean_dec_ref(v_ext_2162_);
return v_env_2163_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_popScope(lean_object* v_00_u03b1_2179_, lean_object* v_00_u03b2_2180_, lean_object* v_00_u03c3_2181_, lean_object* v_ext_2182_, lean_object* v_env_2183_){
_start:
{
lean_object* v___x_2184_; 
v___x_2184_ = l_Lean_ScopedEnvExtension_popScope___redArg(v_ext_2182_, v_env_2183_);
return v___x_2184_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(lean_object* v_a_2185_, lean_object* v_a_2186_){
_start:
{
lean_object* v_zero_2187_; uint8_t v_isZero_2188_; 
v_zero_2187_ = lean_unsigned_to_nat(0u);
v_isZero_2188_ = lean_nat_dec_eq(v_a_2185_, v_zero_2187_);
if (v_isZero_2188_ == 1)
{
return v_a_2186_;
}
else
{
if (lean_obj_tag(v_a_2186_) == 0)
{
return v_a_2186_;
}
else
{
lean_object* v_head_2189_; lean_object* v_tail_2190_; lean_object* v___x_2192_; uint8_t v_isShared_2193_; uint8_t v_isSharedCheck_2211_; 
v_head_2189_ = lean_ctor_get(v_a_2186_, 0);
v_tail_2190_ = lean_ctor_get(v_a_2186_, 1);
v_isSharedCheck_2211_ = !lean_is_exclusive(v_a_2186_);
if (v_isSharedCheck_2211_ == 0)
{
v___x_2192_ = v_a_2186_;
v_isShared_2193_ = v_isSharedCheck_2211_;
goto v_resetjp_2191_;
}
else
{
lean_inc(v_tail_2190_);
lean_inc(v_head_2189_);
lean_dec(v_a_2186_);
v___x_2192_ = lean_box(0);
v_isShared_2193_ = v_isSharedCheck_2211_;
goto v_resetjp_2191_;
}
v_resetjp_2191_:
{
lean_object* v_state_2194_; lean_object* v_activeScopes_2195_; uint8_t v_scopeChanged_2196_; lean_object* v_scopeChangedDecls_2197_; lean_object* v___x_2199_; uint8_t v_isShared_2200_; uint8_t v_isSharedCheck_2210_; 
v_state_2194_ = lean_ctor_get(v_head_2189_, 0);
v_activeScopes_2195_ = lean_ctor_get(v_head_2189_, 1);
v_scopeChanged_2196_ = lean_ctor_get_uint8(v_head_2189_, sizeof(void*)*3 + 1);
v_scopeChangedDecls_2197_ = lean_ctor_get(v_head_2189_, 2);
v_isSharedCheck_2210_ = !lean_is_exclusive(v_head_2189_);
if (v_isSharedCheck_2210_ == 0)
{
v___x_2199_ = v_head_2189_;
v_isShared_2200_ = v_isSharedCheck_2210_;
goto v_resetjp_2198_;
}
else
{
lean_inc(v_scopeChangedDecls_2197_);
lean_inc(v_activeScopes_2195_);
lean_inc(v_state_2194_);
lean_dec(v_head_2189_);
v___x_2199_ = lean_box(0);
v_isShared_2200_ = v_isSharedCheck_2210_;
goto v_resetjp_2198_;
}
v_resetjp_2198_:
{
lean_object* v_one_2201_; lean_object* v_n_2202_; lean_object* v___x_2204_; 
v_one_2201_ = lean_unsigned_to_nat(1u);
v_n_2202_ = lean_nat_sub(v_a_2185_, v_one_2201_);
if (v_isShared_2200_ == 0)
{
v___x_2204_ = v___x_2199_;
goto v_reusejp_2203_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v_state_2194_);
lean_ctor_set(v_reuseFailAlloc_2209_, 1, v_activeScopes_2195_);
lean_ctor_set(v_reuseFailAlloc_2209_, 2, v_scopeChangedDecls_2197_);
lean_ctor_set_uint8(v_reuseFailAlloc_2209_, sizeof(void*)*3 + 1, v_scopeChanged_2196_);
v___x_2204_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2203_;
}
v_reusejp_2203_:
{
lean_object* v___x_2205_; lean_object* v___x_2207_; 
lean_ctor_set_uint8(v___x_2204_, sizeof(void*)*3, v_isZero_2188_);
v___x_2205_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_n_2202_, v_tail_2190_);
lean_dec(v_n_2202_);
if (v_isShared_2193_ == 0)
{
lean_ctor_set(v___x_2192_, 1, v___x_2205_);
lean_ctor_set(v___x_2192_, 0, v___x_2204_);
v___x_2207_ = v___x_2192_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2208_; 
v_reuseFailAlloc_2208_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2208_, 0, v___x_2204_);
lean_ctor_set(v_reuseFailAlloc_2208_, 1, v___x_2205_);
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
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg___boxed(lean_object* v_a_2212_, lean_object* v_a_2213_){
_start:
{
lean_object* v_res_2214_; 
v_res_2214_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_a_2212_, v_a_2213_);
lean_dec(v_a_2212_);
return v_res_2214_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go(lean_object* v_00_u03c3_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_){
_start:
{
lean_object* v___x_2218_; 
v___x_2218_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_a_2216_, v_a_2217_);
return v___x_2218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___boxed(lean_object* v_00_u03c3_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_){
_start:
{
lean_object* v_res_2222_; 
v_res_2222_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go(v_00_u03c3_2219_, v_a_2220_, v_a_2221_);
lean_dec(v_a_2220_);
return v_res_2222_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0(lean_object* v_depth_2223_, lean_object* v_s_2224_){
_start:
{
lean_object* v_stateStack_2225_; lean_object* v_scopedEntries_2226_; lean_object* v_newEntries_2227_; lean_object* v___x_2229_; uint8_t v_isShared_2230_; uint8_t v_isSharedCheck_2235_; 
v_stateStack_2225_ = lean_ctor_get(v_s_2224_, 0);
v_scopedEntries_2226_ = lean_ctor_get(v_s_2224_, 1);
v_newEntries_2227_ = lean_ctor_get(v_s_2224_, 2);
v_isSharedCheck_2235_ = !lean_is_exclusive(v_s_2224_);
if (v_isSharedCheck_2235_ == 0)
{
v___x_2229_ = v_s_2224_;
v_isShared_2230_ = v_isSharedCheck_2235_;
goto v_resetjp_2228_;
}
else
{
lean_inc(v_newEntries_2227_);
lean_inc(v_scopedEntries_2226_);
lean_inc(v_stateStack_2225_);
lean_dec(v_s_2224_);
v___x_2229_ = lean_box(0);
v_isShared_2230_ = v_isSharedCheck_2235_;
goto v_resetjp_2228_;
}
v_resetjp_2228_:
{
lean_object* v___x_2231_; lean_object* v___x_2233_; 
v___x_2231_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_setDelimitsLocal_go___redArg(v_depth_2223_, v_stateStack_2225_);
if (v_isShared_2230_ == 0)
{
lean_ctor_set(v___x_2229_, 0, v___x_2231_);
v___x_2233_ = v___x_2229_;
goto v_reusejp_2232_;
}
else
{
lean_object* v_reuseFailAlloc_2234_; 
v_reuseFailAlloc_2234_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2234_, 0, v___x_2231_);
lean_ctor_set(v_reuseFailAlloc_2234_, 1, v_scopedEntries_2226_);
lean_ctor_set(v_reuseFailAlloc_2234_, 2, v_newEntries_2227_);
v___x_2233_ = v_reuseFailAlloc_2234_;
goto v_reusejp_2232_;
}
v_reusejp_2232_:
{
return v___x_2233_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0___boxed(lean_object* v_depth_2236_, lean_object* v_s_2237_){
_start:
{
lean_object* v_res_2238_; 
v_res_2238_ = l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0(v_depth_2236_, v_s_2237_);
lean_dec(v_depth_2236_);
return v_res_2238_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(lean_object* v_ext_2239_, lean_object* v_env_2240_, lean_object* v_depth_2241_){
_start:
{
lean_object* v___f_2242_; uint8_t v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; 
v___f_2242_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2242_, 0, v_depth_2241_);
v___x_2243_ = 0;
v___x_2244_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___x_2245_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2239_, v_env_2240_, v___x_2243_, v___f_2242_, v___x_2244_);
return v___x_2245_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_setDelimitsLocal(lean_object* v_00_u03b1_2246_, lean_object* v_00_u03b2_2247_, lean_object* v_00_u03c3_2248_, lean_object* v_ext_2249_, lean_object* v_env_2250_, lean_object* v_depth_2251_){
_start:
{
lean_object* v___x_2252_; 
v___x_2252_ = l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(v_ext_2249_, v_env_2250_, v_depth_2251_);
return v___x_2252_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg(lean_object* v_ext_2255_, lean_object* v_b_2256_){
_start:
{
lean_object* v_descr_2257_; lean_object* v_entryDecl_x3f_2258_; 
v_descr_2257_ = lean_ctor_get(v_ext_2255_, 0);
lean_inc_ref(v_descr_2257_);
lean_dec_ref(v_ext_2255_);
v_entryDecl_x3f_2258_ = lean_ctor_get(v_descr_2257_, 8);
lean_inc(v_entryDecl_x3f_2258_);
lean_dec_ref(v_descr_2257_);
if (lean_obj_tag(v_entryDecl_x3f_2258_) == 1)
{
lean_object* v_val_2259_; lean_object* v___x_2261_; uint8_t v_isShared_2262_; uint8_t v_isSharedCheck_2267_; 
v_val_2259_ = lean_ctor_get(v_entryDecl_x3f_2258_, 0);
v_isSharedCheck_2267_ = !lean_is_exclusive(v_entryDecl_x3f_2258_);
if (v_isSharedCheck_2267_ == 0)
{
v___x_2261_ = v_entryDecl_x3f_2258_;
v_isShared_2262_ = v_isSharedCheck_2267_;
goto v_resetjp_2260_;
}
else
{
lean_inc(v_val_2259_);
lean_dec(v_entryDecl_x3f_2258_);
v___x_2261_ = lean_box(0);
v_isShared_2262_ = v_isSharedCheck_2267_;
goto v_resetjp_2260_;
}
v_resetjp_2260_:
{
lean_object* v___x_2263_; lean_object* v___x_2265_; 
v___x_2263_ = lean_apply_1(v_val_2259_, v_b_2256_);
if (v_isShared_2262_ == 0)
{
lean_ctor_set(v___x_2261_, 0, v___x_2263_);
v___x_2265_ = v___x_2261_;
goto v_reusejp_2264_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v___x_2263_);
v___x_2265_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2264_;
}
v_reusejp_2264_:
{
return v___x_2265_;
}
}
}
else
{
lean_object* v___x_2268_; 
lean_dec(v_entryDecl_x3f_2258_);
lean_dec(v_b_2256_);
v___x_2268_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg___closed__0));
return v___x_2268_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog(lean_object* v_00_u03b1_2269_, lean_object* v_00_u03b2_2270_, lean_object* v_00_u03c3_2271_, lean_object* v_ext_2272_, lean_object* v_b_2273_){
_start:
{
lean_object* v_descr_2274_; lean_object* v_entryDecl_x3f_2275_; 
v_descr_2274_ = lean_ctor_get(v_ext_2272_, 0);
lean_inc_ref(v_descr_2274_);
lean_dec_ref(v_ext_2272_);
v_entryDecl_x3f_2275_ = lean_ctor_get(v_descr_2274_, 8);
lean_inc(v_entryDecl_x3f_2275_);
lean_dec_ref(v_descr_2274_);
if (lean_obj_tag(v_entryDecl_x3f_2275_) == 1)
{
lean_object* v_val_2276_; lean_object* v___x_2278_; uint8_t v_isShared_2279_; uint8_t v_isSharedCheck_2284_; 
v_val_2276_ = lean_ctor_get(v_entryDecl_x3f_2275_, 0);
v_isSharedCheck_2284_ = !lean_is_exclusive(v_entryDecl_x3f_2275_);
if (v_isSharedCheck_2284_ == 0)
{
v___x_2278_ = v_entryDecl_x3f_2275_;
v_isShared_2279_ = v_isSharedCheck_2284_;
goto v_resetjp_2277_;
}
else
{
lean_inc(v_val_2276_);
lean_dec(v_entryDecl_x3f_2275_);
v___x_2278_ = lean_box(0);
v_isShared_2279_ = v_isSharedCheck_2284_;
goto v_resetjp_2277_;
}
v_resetjp_2277_:
{
lean_object* v___x_2280_; lean_object* v___x_2282_; 
v___x_2280_ = lean_apply_1(v_val_2276_, v_b_2273_);
if (v_isShared_2279_ == 0)
{
lean_ctor_set(v___x_2278_, 0, v___x_2280_);
v___x_2282_ = v___x_2278_;
goto v_reusejp_2281_;
}
else
{
lean_object* v_reuseFailAlloc_2283_; 
v_reuseFailAlloc_2283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2283_, 0, v___x_2280_);
v___x_2282_ = v_reuseFailAlloc_2283_;
goto v_reusejp_2281_;
}
v_reusejp_2281_:
{
return v___x_2282_;
}
}
}
else
{
lean_object* v___x_2285_; 
lean_dec(v_entryDecl_x3f_2275_);
lean_dec(v_b_2273_);
v___x_2285_ = ((lean_object*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_writeLog___redArg___closed__0));
return v___x_2285_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry___redArg___lam__0(lean_object* v_addEntryFn_2286_, lean_object* v___x_2287_, lean_object* v_s_2288_){
_start:
{
lean_object* v_importedEntries_2289_; lean_object* v_state_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2298_; 
v_importedEntries_2289_ = lean_ctor_get(v_s_2288_, 0);
v_state_2290_ = lean_ctor_get(v_s_2288_, 1);
v_isSharedCheck_2298_ = !lean_is_exclusive(v_s_2288_);
if (v_isSharedCheck_2298_ == 0)
{
v___x_2292_ = v_s_2288_;
v_isShared_2293_ = v_isSharedCheck_2298_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_state_2290_);
lean_inc(v_importedEntries_2289_);
lean_dec(v_s_2288_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2298_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v_state_2294_; lean_object* v___x_2296_; 
v_state_2294_ = lean_apply_2(v_addEntryFn_2286_, v_state_2290_, v___x_2287_);
if (v_isShared_2293_ == 0)
{
lean_ctor_set(v___x_2292_, 1, v_state_2294_);
v___x_2296_ = v___x_2292_;
goto v_reusejp_2295_;
}
else
{
lean_object* v_reuseFailAlloc_2297_; 
v_reuseFailAlloc_2297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2297_, 0, v_importedEntries_2289_);
lean_ctor_set(v_reuseFailAlloc_2297_, 1, v_state_2294_);
v___x_2296_ = v_reuseFailAlloc_2297_;
goto v_reusejp_2295_;
}
v_reusejp_2295_:
{
return v___x_2296_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry___redArg(lean_object* v_ext_2299_, lean_object* v_env_2300_, lean_object* v_b_2301_){
_start:
{
lean_object* v_ext_2302_; lean_object* v_toEnvExtension_2303_; lean_object* v_descr_2304_; lean_object* v_addEntryFn_2305_; lean_object* v_asyncMode_2306_; uint8_t v_logWrites_2307_; lean_object* v_entryDecl_x3f_2308_; lean_object* v___x_2309_; lean_object* v___f_2310_; lean_object* v___x_2311_; lean_object* v_declName_2313_; 
v_ext_2302_ = lean_ctor_get(v_ext_2299_, 1);
lean_inc_ref(v_ext_2302_);
v_toEnvExtension_2303_ = lean_ctor_get(v_ext_2302_, 0);
lean_inc_ref(v_toEnvExtension_2303_);
v_descr_2304_ = lean_ctor_get(v_ext_2299_, 0);
lean_inc_ref(v_descr_2304_);
lean_dec_ref(v_ext_2299_);
v_addEntryFn_2305_ = lean_ctor_get(v_ext_2302_, 3);
lean_inc(v_addEntryFn_2305_);
lean_dec_ref(v_ext_2302_);
v_asyncMode_2306_ = lean_ctor_get(v_toEnvExtension_2303_, 2);
lean_inc(v_asyncMode_2306_);
v_logWrites_2307_ = lean_ctor_get_uint8(v_toEnvExtension_2303_, sizeof(void*)*6);
v_entryDecl_x3f_2308_ = lean_ctor_get(v_descr_2304_, 8);
lean_inc(v_entryDecl_x3f_2308_);
lean_dec_ref(v_descr_2304_);
lean_inc(v_b_2301_);
v___x_2309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2309_, 0, v_b_2301_);
v___f_2310_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addEntry___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2310_, 0, v_addEntryFn_2305_);
lean_closure_set(v___f_2310_, 1, v___x_2309_);
v___x_2311_ = lean_box(0);
if (lean_obj_tag(v_entryDecl_x3f_2308_) == 1)
{
lean_object* v_val_2318_; lean_object* v___x_2319_; 
v_val_2318_ = lean_ctor_get(v_entryDecl_x3f_2308_, 0);
lean_inc(v_val_2318_);
lean_dec_ref_known(v_entryDecl_x3f_2308_, 1);
v___x_2319_ = lean_apply_1(v_val_2318_, v_b_2301_);
v_declName_2313_ = v___x_2319_;
goto v___jp_2312_;
}
else
{
lean_dec(v_entryDecl_x3f_2308_);
lean_dec(v_b_2301_);
v_declName_2313_ = v___x_2311_;
goto v___jp_2312_;
}
v___jp_2312_:
{
uint8_t v___x_2314_; 
v___x_2314_ = 1;
if (v_logWrites_2307_ == 0)
{
lean_object* v___x_2315_; 
lean_dec(v_declName_2313_);
v___x_2315_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2303_, v_env_2300_, v___f_2310_, v_asyncMode_2306_, v___x_2311_, v___x_2314_);
lean_dec(v_asyncMode_2306_);
return v___x_2315_;
}
else
{
lean_object* v___x_2316_; lean_object* v___x_2317_; 
v___x_2316_ = l_Lean_Environment_logDeclChange(v_env_2300_, v_declName_2313_);
v___x_2317_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2303_, v___x_2316_, v___f_2310_, v_asyncMode_2306_, v___x_2311_, v___x_2314_);
lean_dec(v_asyncMode_2306_);
return v___x_2317_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addEntry(lean_object* v_00_u03b1_2320_, lean_object* v_00_u03b2_2321_, lean_object* v_00_u03c3_2322_, lean_object* v_ext_2323_, lean_object* v_env_2324_, lean_object* v_b_2325_){
_start:
{
lean_object* v___x_2326_; 
v___x_2326_ = l_Lean_ScopedEnvExtension_addEntry___redArg(v_ext_2323_, v_env_2324_, v_b_2325_);
return v___x_2326_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addScopedEntry___redArg(lean_object* v_ext_2327_, lean_object* v_env_2328_, lean_object* v_namespaceName_2329_, lean_object* v_b_2330_){
_start:
{
lean_object* v_ext_2331_; lean_object* v_toEnvExtension_2332_; lean_object* v_descr_2333_; lean_object* v___x_2335_; uint8_t v_isShared_2336_; uint8_t v_isSharedCheck_2354_; 
v_ext_2331_ = lean_ctor_get(v_ext_2327_, 1);
lean_inc_ref(v_ext_2331_);
v_toEnvExtension_2332_ = lean_ctor_get(v_ext_2331_, 0);
lean_inc_ref(v_toEnvExtension_2332_);
v_descr_2333_ = lean_ctor_get(v_ext_2327_, 0);
v_isSharedCheck_2354_ = !lean_is_exclusive(v_ext_2327_);
if (v_isSharedCheck_2354_ == 0)
{
lean_object* v_unused_2355_; 
v_unused_2355_ = lean_ctor_get(v_ext_2327_, 1);
lean_dec(v_unused_2355_);
v___x_2335_ = v_ext_2327_;
v_isShared_2336_ = v_isSharedCheck_2354_;
goto v_resetjp_2334_;
}
else
{
lean_inc(v_descr_2333_);
lean_dec(v_ext_2327_);
v___x_2335_ = lean_box(0);
v_isShared_2336_ = v_isSharedCheck_2354_;
goto v_resetjp_2334_;
}
v_resetjp_2334_:
{
lean_object* v_addEntryFn_2337_; lean_object* v_asyncMode_2338_; uint8_t v_logWrites_2339_; lean_object* v_entryDecl_x3f_2340_; lean_object* v___x_2342_; 
v_addEntryFn_2337_ = lean_ctor_get(v_ext_2331_, 3);
lean_inc(v_addEntryFn_2337_);
lean_dec_ref(v_ext_2331_);
v_asyncMode_2338_ = lean_ctor_get(v_toEnvExtension_2332_, 2);
lean_inc(v_asyncMode_2338_);
v_logWrites_2339_ = lean_ctor_get_uint8(v_toEnvExtension_2332_, sizeof(void*)*6);
v_entryDecl_x3f_2340_ = lean_ctor_get(v_descr_2333_, 8);
lean_inc(v_entryDecl_x3f_2340_);
lean_dec_ref(v_descr_2333_);
lean_inc(v_b_2330_);
if (v_isShared_2336_ == 0)
{
lean_ctor_set_tag(v___x_2335_, 1);
lean_ctor_set(v___x_2335_, 1, v_b_2330_);
lean_ctor_set(v___x_2335_, 0, v_namespaceName_2329_);
v___x_2342_ = v___x_2335_;
goto v_reusejp_2341_;
}
else
{
lean_object* v_reuseFailAlloc_2353_; 
v_reuseFailAlloc_2353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2353_, 0, v_namespaceName_2329_);
lean_ctor_set(v_reuseFailAlloc_2353_, 1, v_b_2330_);
v___x_2342_ = v_reuseFailAlloc_2353_;
goto v_reusejp_2341_;
}
v_reusejp_2341_:
{
lean_object* v___f_2343_; lean_object* v___x_2344_; lean_object* v_declName_2346_; 
v___f_2343_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addEntry___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2343_, 0, v_addEntryFn_2337_);
lean_closure_set(v___f_2343_, 1, v___x_2342_);
v___x_2344_ = lean_box(0);
if (lean_obj_tag(v_entryDecl_x3f_2340_) == 1)
{
lean_object* v_val_2351_; lean_object* v___x_2352_; 
v_val_2351_ = lean_ctor_get(v_entryDecl_x3f_2340_, 0);
lean_inc(v_val_2351_);
lean_dec_ref_known(v_entryDecl_x3f_2340_, 1);
v___x_2352_ = lean_apply_1(v_val_2351_, v_b_2330_);
v_declName_2346_ = v___x_2352_;
goto v___jp_2345_;
}
else
{
lean_dec(v_entryDecl_x3f_2340_);
lean_dec(v_b_2330_);
v_declName_2346_ = v___x_2344_;
goto v___jp_2345_;
}
v___jp_2345_:
{
uint8_t v___x_2347_; 
v___x_2347_ = 1;
if (v_logWrites_2339_ == 0)
{
lean_object* v___x_2348_; 
lean_dec(v_declName_2346_);
v___x_2348_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2332_, v_env_2328_, v___f_2343_, v_asyncMode_2338_, v___x_2344_, v___x_2347_);
lean_dec(v_asyncMode_2338_);
return v___x_2348_;
}
else
{
lean_object* v___x_2349_; lean_object* v___x_2350_; 
v___x_2349_ = l_Lean_Environment_logDeclChange(v_env_2328_, v_declName_2346_);
v___x_2350_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2332_, v___x_2349_, v___f_2343_, v_asyncMode_2338_, v___x_2344_, v___x_2347_);
lean_dec(v_asyncMode_2338_);
return v___x_2350_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addScopedEntry(lean_object* v_00_u03b1_2356_, lean_object* v_00_u03b2_2357_, lean_object* v_00_u03c3_2358_, lean_object* v_ext_2359_, lean_object* v_env_2360_, lean_object* v_namespaceName_2361_, lean_object* v_b_2362_){
_start:
{
lean_object* v___x_2363_; 
v___x_2363_ = l_Lean_ScopedEnvExtension_addScopedEntry___redArg(v_ext_2359_, v_env_2360_, v_namespaceName_2361_, v_b_2362_);
return v___x_2363_;
}
}
LEAN_EXPORT lean_object* l_Lean_stateStackModify___redArg___lam__0(lean_object* v_descr_2364_, lean_object* v_b_2365_, lean_object* v_x_2366_){
_start:
{
lean_object* v_addEntry_2367_; lean_object* v___x_2368_; 
v_addEntry_2367_ = lean_ctor_get(v_descr_2364_, 4);
lean_inc(v_addEntry_2367_);
lean_dec_ref(v_descr_2364_);
v___x_2368_ = lean_apply_2(v_addEntry_2367_, v_x_2366_, v_b_2365_);
return v___x_2368_;
}
}
LEAN_EXPORT lean_object* l_Lean_stateStackModify___redArg(lean_object* v_ext_2369_, lean_object* v_states_2370_, lean_object* v_b_2371_){
_start:
{
if (lean_obj_tag(v_states_2370_) == 0)
{
lean_dec(v_b_2371_);
lean_dec_ref(v_ext_2369_);
return v_states_2370_;
}
else
{
lean_object* v_head_2372_; lean_object* v_tail_2373_; lean_object* v___x_2375_; uint8_t v_isShared_2376_; uint8_t v_isSharedCheck_2389_; 
v_head_2372_ = lean_ctor_get(v_states_2370_, 0);
v_tail_2373_ = lean_ctor_get(v_states_2370_, 1);
v_isSharedCheck_2389_ = !lean_is_exclusive(v_states_2370_);
if (v_isSharedCheck_2389_ == 0)
{
v___x_2375_ = v_states_2370_;
v_isShared_2376_ = v_isSharedCheck_2389_;
goto v_resetjp_2374_;
}
else
{
lean_inc(v_tail_2373_);
lean_inc(v_head_2372_);
lean_dec(v_states_2370_);
v___x_2375_ = lean_box(0);
v_isShared_2376_ = v_isSharedCheck_2389_;
goto v_resetjp_2374_;
}
v_resetjp_2374_:
{
lean_object* v_descr_2377_; lean_object* v___f_2378_; lean_object* v___x_2379_; lean_object* v_top_2380_; uint8_t v_delimitsLocal_2381_; 
v_descr_2377_ = lean_ctor_get(v_ext_2369_, 0);
lean_inc_n(v_b_2371_, 2);
lean_inc_ref_n(v_descr_2377_, 2);
v___f_2378_ = lean_alloc_closure((void*)(l_Lean_stateStackModify___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2378_, 0, v_descr_2377_);
lean_closure_set(v___f_2378_, 1, v_b_2371_);
v___x_2379_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_2372_, v___f_2378_);
v_top_2380_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_2377_, v___x_2379_, v_b_2371_);
v_delimitsLocal_2381_ = lean_ctor_get_uint8(v_top_2380_, sizeof(void*)*3);
if (v_delimitsLocal_2381_ == 0)
{
lean_object* v___x_2382_; lean_object* v___x_2384_; 
v___x_2382_ = l_Lean_stateStackModify___redArg(v_ext_2369_, v_tail_2373_, v_b_2371_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 1, v___x_2382_);
lean_ctor_set(v___x_2375_, 0, v_top_2380_);
v___x_2384_ = v___x_2375_;
goto v_reusejp_2383_;
}
else
{
lean_object* v_reuseFailAlloc_2385_; 
v_reuseFailAlloc_2385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2385_, 0, v_top_2380_);
lean_ctor_set(v_reuseFailAlloc_2385_, 1, v___x_2382_);
v___x_2384_ = v_reuseFailAlloc_2385_;
goto v_reusejp_2383_;
}
v_reusejp_2383_:
{
return v___x_2384_;
}
}
else
{
lean_object* v___x_2387_; 
lean_dec(v_b_2371_);
lean_dec_ref(v_ext_2369_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 0, v_top_2380_);
v___x_2387_ = v___x_2375_;
goto v_reusejp_2386_;
}
else
{
lean_object* v_reuseFailAlloc_2388_; 
v_reuseFailAlloc_2388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2388_, 0, v_top_2380_);
lean_ctor_set(v_reuseFailAlloc_2388_, 1, v_tail_2373_);
v___x_2387_ = v_reuseFailAlloc_2388_;
goto v_reusejp_2386_;
}
v_reusejp_2386_:
{
return v___x_2387_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_stateStackModify(lean_object* v_00_u03b1_2390_, lean_object* v_00_u03b2_2391_, lean_object* v_00_u03c3_2392_, lean_object* v_ext_2393_, lean_object* v_states_2394_, lean_object* v_b_2395_){
_start:
{
lean_object* v___x_2396_; 
v___x_2396_ = l_Lean_stateStackModify___redArg(v_ext_2393_, v_states_2394_, v_b_2395_);
return v___x_2396_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry___redArg___lam__0(lean_object* v_ext_2397_, lean_object* v_b_2398_, lean_object* v_ps_2399_){
_start:
{
lean_object* v_state_2400_; lean_object* v_importedEntries_2401_; lean_object* v___x_2403_; uint8_t v_isShared_2404_; uint8_t v_isSharedCheck_2419_; 
v_state_2400_ = lean_ctor_get(v_ps_2399_, 1);
v_importedEntries_2401_ = lean_ctor_get(v_ps_2399_, 0);
v_isSharedCheck_2419_ = !lean_is_exclusive(v_ps_2399_);
if (v_isSharedCheck_2419_ == 0)
{
v___x_2403_ = v_ps_2399_;
v_isShared_2404_ = v_isSharedCheck_2419_;
goto v_resetjp_2402_;
}
else
{
lean_inc(v_state_2400_);
lean_inc(v_importedEntries_2401_);
lean_dec(v_ps_2399_);
v___x_2403_ = lean_box(0);
v_isShared_2404_ = v_isSharedCheck_2419_;
goto v_resetjp_2402_;
}
v_resetjp_2402_:
{
lean_object* v_stateStack_2405_; lean_object* v_scopedEntries_2406_; lean_object* v_newEntries_2407_; lean_object* v___x_2409_; uint8_t v_isShared_2410_; uint8_t v_isSharedCheck_2418_; 
v_stateStack_2405_ = lean_ctor_get(v_state_2400_, 0);
v_scopedEntries_2406_ = lean_ctor_get(v_state_2400_, 1);
v_newEntries_2407_ = lean_ctor_get(v_state_2400_, 2);
v_isSharedCheck_2418_ = !lean_is_exclusive(v_state_2400_);
if (v_isSharedCheck_2418_ == 0)
{
v___x_2409_ = v_state_2400_;
v_isShared_2410_ = v_isSharedCheck_2418_;
goto v_resetjp_2408_;
}
else
{
lean_inc(v_newEntries_2407_);
lean_inc(v_scopedEntries_2406_);
lean_inc(v_stateStack_2405_);
lean_dec(v_state_2400_);
v___x_2409_ = lean_box(0);
v_isShared_2410_ = v_isSharedCheck_2418_;
goto v_resetjp_2408_;
}
v_resetjp_2408_:
{
lean_object* v___x_2411_; lean_object* v___x_2413_; 
v___x_2411_ = l_Lean_stateStackModify___redArg(v_ext_2397_, v_stateStack_2405_, v_b_2398_);
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 0, v___x_2411_);
v___x_2413_ = v___x_2409_;
goto v_reusejp_2412_;
}
else
{
lean_object* v_reuseFailAlloc_2417_; 
v_reuseFailAlloc_2417_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2417_, 0, v___x_2411_);
lean_ctor_set(v_reuseFailAlloc_2417_, 1, v_scopedEntries_2406_);
lean_ctor_set(v_reuseFailAlloc_2417_, 2, v_newEntries_2407_);
v___x_2413_ = v_reuseFailAlloc_2417_;
goto v_reusejp_2412_;
}
v_reusejp_2412_:
{
lean_object* v___x_2415_; 
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 1, v___x_2413_);
v___x_2415_ = v___x_2403_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v_importedEntries_2401_);
lean_ctor_set(v_reuseFailAlloc_2416_, 1, v___x_2413_);
v___x_2415_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
return v___x_2415_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry___redArg(lean_object* v_ext_2420_, lean_object* v_env_2421_, lean_object* v_b_2422_){
_start:
{
lean_object* v_descr_2423_; lean_object* v_ext_2424_; lean_object* v_entryDecl_x3f_2425_; lean_object* v___f_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; uint8_t v___x_2429_; lean_object* v_declName_2431_; 
v_descr_2423_ = lean_ctor_get(v_ext_2420_, 0);
v_ext_2424_ = lean_ctor_get(v_ext_2420_, 1);
lean_inc_ref(v_ext_2424_);
v_entryDecl_x3f_2425_ = lean_ctor_get(v_descr_2423_, 8);
lean_inc(v_entryDecl_x3f_2425_);
lean_inc(v_b_2422_);
v___f_2426_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addLocalEntry___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2426_, 0, v_ext_2420_);
lean_closure_set(v___f_2426_, 1, v_b_2422_);
v___x_2427_ = lean_box(1);
v___x_2428_ = lean_box(0);
v___x_2429_ = 1;
if (lean_obj_tag(v_entryDecl_x3f_2425_) == 1)
{
lean_object* v_val_2437_; lean_object* v___x_2438_; 
v_val_2437_ = lean_ctor_get(v_entryDecl_x3f_2425_, 0);
lean_inc(v_val_2437_);
lean_dec_ref_known(v_entryDecl_x3f_2425_, 1);
v___x_2438_ = lean_apply_1(v_val_2437_, v_b_2422_);
v_declName_2431_ = v___x_2438_;
goto v___jp_2430_;
}
else
{
lean_dec(v_entryDecl_x3f_2425_);
lean_dec(v_b_2422_);
v_declName_2431_ = v___x_2428_;
goto v___jp_2430_;
}
v___jp_2430_:
{
lean_object* v_toEnvExtension_2432_; uint8_t v_logWrites_2433_; 
v_toEnvExtension_2432_ = lean_ctor_get(v_ext_2424_, 0);
lean_inc_ref(v_toEnvExtension_2432_);
lean_dec_ref(v_ext_2424_);
v_logWrites_2433_ = lean_ctor_get_uint8(v_toEnvExtension_2432_, sizeof(void*)*6);
if (v_logWrites_2433_ == 0)
{
lean_object* v___x_2434_; 
lean_dec(v_declName_2431_);
v___x_2434_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2432_, v_env_2421_, v___f_2426_, v___x_2427_, v___x_2428_, v___x_2429_);
return v___x_2434_;
}
else
{
lean_object* v___x_2435_; lean_object* v___x_2436_; 
v___x_2435_ = l_Lean_Environment_logDeclChange(v_env_2421_, v_declName_2431_);
v___x_2436_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2432_, v___x_2435_, v___f_2426_, v___x_2427_, v___x_2428_, v___x_2429_);
return v___x_2436_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addLocalEntry(lean_object* v_00_u03b1_2439_, lean_object* v_00_u03b2_2440_, lean_object* v_00_u03c3_2441_, lean_object* v_ext_2442_, lean_object* v_env_2443_, lean_object* v_b_2444_){
_start:
{
lean_object* v___x_2445_; 
v___x_2445_ = l_Lean_ScopedEnvExtension_addLocalEntry___redArg(v_ext_2442_, v_env_2443_, v_b_2444_);
return v___x_2445_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___redArg(lean_object* v_env_2446_, lean_object* v_ext_2447_, lean_object* v_b_2448_, uint8_t v_kind_2449_, lean_object* v_namespaceName_2450_){
_start:
{
switch(v_kind_2449_)
{
case 0:
{
lean_object* v___x_2451_; 
lean_dec(v_namespaceName_2450_);
v___x_2451_ = l_Lean_ScopedEnvExtension_addEntry___redArg(v_ext_2447_, v_env_2446_, v_b_2448_);
return v___x_2451_;
}
case 1:
{
lean_object* v___x_2452_; 
lean_dec(v_namespaceName_2450_);
v___x_2452_ = l_Lean_ScopedEnvExtension_addLocalEntry___redArg(v_ext_2447_, v_env_2446_, v_b_2448_);
return v___x_2452_;
}
default: 
{
lean_object* v___x_2453_; 
v___x_2453_ = l_Lean_ScopedEnvExtension_addScopedEntry___redArg(v_ext_2447_, v_env_2446_, v_namespaceName_2450_, v_b_2448_);
return v___x_2453_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___redArg___boxed(lean_object* v_env_2454_, lean_object* v_ext_2455_, lean_object* v_b_2456_, lean_object* v_kind_2457_, lean_object* v_namespaceName_2458_){
_start:
{
uint8_t v_kind_boxed_2459_; lean_object* v_res_2460_; 
v_kind_boxed_2459_ = lean_unbox(v_kind_2457_);
v_res_2460_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_2454_, v_ext_2455_, v_b_2456_, v_kind_boxed_2459_, v_namespaceName_2458_);
return v_res_2460_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore(lean_object* v_00_u03b1_2461_, lean_object* v_00_u03b2_2462_, lean_object* v_00_u03c3_2463_, lean_object* v_env_2464_, lean_object* v_ext_2465_, lean_object* v_b_2466_, uint8_t v_kind_2467_, lean_object* v_namespaceName_2468_){
_start:
{
lean_object* v___x_2469_; 
v___x_2469_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_2464_, v_ext_2465_, v_b_2466_, v_kind_2467_, v_namespaceName_2468_);
return v___x_2469_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_addCore___boxed(lean_object* v_00_u03b1_2470_, lean_object* v_00_u03b2_2471_, lean_object* v_00_u03c3_2472_, lean_object* v_env_2473_, lean_object* v_ext_2474_, lean_object* v_b_2475_, lean_object* v_kind_2476_, lean_object* v_namespaceName_2477_){
_start:
{
uint8_t v_kind_boxed_2478_; lean_object* v_res_2479_; 
v_kind_boxed_2478_ = lean_unbox(v_kind_2476_);
v_res_2479_ = l_Lean_ScopedEnvExtension_addCore(v_00_u03b1_2470_, v_00_u03b2_2471_, v_00_u03c3_2472_, v_env_2473_, v_ext_2474_, v_b_2475_, v_kind_boxed_2478_, v_namespaceName_2477_);
return v_res_2479_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__0(lean_object* v_ext_2480_, lean_object* v_b_2481_, uint8_t v_kind_2482_, lean_object* v_ns_2483_, lean_object* v_x_2484_){
_start:
{
lean_object* v___x_2485_; 
v___x_2485_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_x_2484_, v_ext_2480_, v_b_2481_, v_kind_2482_, v_ns_2483_);
return v___x_2485_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__0___boxed(lean_object* v_ext_2486_, lean_object* v_b_2487_, lean_object* v_kind_2488_, lean_object* v_ns_2489_, lean_object* v_x_2490_){
_start:
{
uint8_t v_kind_boxed_2491_; lean_object* v_res_2492_; 
v_kind_boxed_2491_ = lean_unbox(v_kind_2488_);
v_res_2492_ = l_Lean_ScopedEnvExtension_add___redArg___lam__0(v_ext_2486_, v_b_2487_, v_kind_boxed_2491_, v_ns_2489_, v_x_2490_);
return v_res_2492_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__1(lean_object* v_inst_2493_, lean_object* v_ext_2494_, lean_object* v_b_2495_, uint8_t v_kind_2496_, lean_object* v_ns_2497_){
_start:
{
lean_object* v_modifyEnv_2498_; lean_object* v___x_2499_; lean_object* v___f_2500_; lean_object* v___x_2501_; 
v_modifyEnv_2498_ = lean_ctor_get(v_inst_2493_, 1);
lean_inc(v_modifyEnv_2498_);
lean_dec_ref(v_inst_2493_);
v___x_2499_ = lean_box(v_kind_2496_);
v___f_2500_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_add___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2500_, 0, v_ext_2494_);
lean_closure_set(v___f_2500_, 1, v_b_2495_);
lean_closure_set(v___f_2500_, 2, v___x_2499_);
lean_closure_set(v___f_2500_, 3, v_ns_2497_);
v___x_2501_ = lean_apply_1(v_modifyEnv_2498_, v___f_2500_);
return v___x_2501_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___lam__1___boxed(lean_object* v_inst_2502_, lean_object* v_ext_2503_, lean_object* v_b_2504_, lean_object* v_kind_2505_, lean_object* v_ns_2506_){
_start:
{
uint8_t v_kind_boxed_2507_; lean_object* v_res_2508_; 
v_kind_boxed_2507_ = lean_unbox(v_kind_2505_);
v_res_2508_ = l_Lean_ScopedEnvExtension_add___redArg___lam__1(v_inst_2502_, v_ext_2503_, v_b_2504_, v_kind_boxed_2507_, v_ns_2506_);
return v_res_2508_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg(lean_object* v_inst_2509_, lean_object* v_inst_2510_, lean_object* v_inst_2511_, lean_object* v_ext_2512_, lean_object* v_b_2513_, uint8_t v_kind_2514_){
_start:
{
lean_object* v_toBind_2515_; lean_object* v_getCurrNamespace_2516_; lean_object* v___x_2517_; lean_object* v___f_2518_; lean_object* v___x_2519_; 
v_toBind_2515_ = lean_ctor_get(v_inst_2509_, 1);
lean_inc(v_toBind_2515_);
lean_dec_ref(v_inst_2509_);
v_getCurrNamespace_2516_ = lean_ctor_get(v_inst_2510_, 0);
lean_inc(v_getCurrNamespace_2516_);
lean_dec_ref(v_inst_2510_);
v___x_2517_ = lean_box(v_kind_2514_);
v___f_2518_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_add___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_2518_, 0, v_inst_2511_);
lean_closure_set(v___f_2518_, 1, v_ext_2512_);
lean_closure_set(v___f_2518_, 2, v_b_2513_);
lean_closure_set(v___f_2518_, 3, v___x_2517_);
v___x_2519_ = lean_apply_4(v_toBind_2515_, lean_box(0), lean_box(0), v_getCurrNamespace_2516_, v___f_2518_);
return v___x_2519_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___redArg___boxed(lean_object* v_inst_2520_, lean_object* v_inst_2521_, lean_object* v_inst_2522_, lean_object* v_ext_2523_, lean_object* v_b_2524_, lean_object* v_kind_2525_){
_start:
{
uint8_t v_kind_boxed_2526_; lean_object* v_res_2527_; 
v_kind_boxed_2526_ = lean_unbox(v_kind_2525_);
v_res_2527_ = l_Lean_ScopedEnvExtension_add___redArg(v_inst_2520_, v_inst_2521_, v_inst_2522_, v_ext_2523_, v_b_2524_, v_kind_boxed_2526_);
return v_res_2527_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add(lean_object* v_m_2528_, lean_object* v_00_u03b1_2529_, lean_object* v_00_u03b2_2530_, lean_object* v_00_u03c3_2531_, lean_object* v_inst_2532_, lean_object* v_inst_2533_, lean_object* v_inst_2534_, lean_object* v_ext_2535_, lean_object* v_b_2536_, uint8_t v_kind_2537_){
_start:
{
lean_object* v___x_2538_; 
v___x_2538_ = l_Lean_ScopedEnvExtension_add___redArg(v_inst_2532_, v_inst_2533_, v_inst_2534_, v_ext_2535_, v_b_2536_, v_kind_2537_);
return v___x_2538_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___boxed(lean_object* v_m_2539_, lean_object* v_00_u03b1_2540_, lean_object* v_00_u03b2_2541_, lean_object* v_00_u03c3_2542_, lean_object* v_inst_2543_, lean_object* v_inst_2544_, lean_object* v_inst_2545_, lean_object* v_ext_2546_, lean_object* v_b_2547_, lean_object* v_kind_2548_){
_start:
{
uint8_t v_kind_boxed_2549_; lean_object* v_res_2550_; 
v_kind_boxed_2549_ = lean_unbox(v_kind_2548_);
v_res_2550_ = l_Lean_ScopedEnvExtension_add(v_m_2539_, v_00_u03b1_2540_, v_00_u03b2_2541_, v_00_u03c3_2542_, v_inst_2543_, v_inst_2544_, v_inst_2545_, v_ext_2546_, v_b_2547_, v_kind_boxed_2549_);
return v_res_2550_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_getState___redArg___closed__3(void){
_start:
{
lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; 
v___x_2554_ = ((lean_object*)(l_Lean_ScopedEnvExtension_getState___redArg___closed__2));
v___x_2555_ = lean_unsigned_to_nat(16u);
v___x_2556_ = lean_unsigned_to_nat(337u);
v___x_2557_ = ((lean_object*)(l_Lean_ScopedEnvExtension_getState___redArg___closed__1));
v___x_2558_ = ((lean_object*)(l_Lean_ScopedEnvExtension_getState___redArg___closed__0));
v___x_2559_ = l_mkPanicMessageWithDecl(v___x_2558_, v___x_2557_, v___x_2556_, v___x_2555_, v___x_2554_);
return v___x_2559_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___redArg(lean_object* v_inst_2560_, lean_object* v_ext_2561_, lean_object* v_env_2562_, lean_object* v_asyncMode_2563_, uint8_t v_genRecorded_2564_){
_start:
{
lean_object* v_ext_2565_; lean_object* v_toEnvExtension_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v_state_2570_; lean_object* v_stateStack_2571_; 
v_ext_2565_ = lean_ctor_get(v_ext_2561_, 1);
v_toEnvExtension_2566_ = lean_ctor_get(v_ext_2565_, 0);
v___x_2567_ = lean_box(0);
v___x_2568_ = lean_obj_once(&l_Lean_ScopedEnvExtension_popScope___redArg___closed__0, &l_Lean_ScopedEnvExtension_popScope___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0);
v___x_2569_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2568_, v_toEnvExtension_2566_, v_env_2562_, v_asyncMode_2563_, v___x_2567_, v_genRecorded_2564_);
v_state_2570_ = lean_ctor_get(v___x_2569_, 1);
lean_inc(v_state_2570_);
lean_dec(v___x_2569_);
v_stateStack_2571_ = lean_ctor_get(v_state_2570_, 0);
lean_inc(v_stateStack_2571_);
lean_dec(v_state_2570_);
if (lean_obj_tag(v_stateStack_2571_) == 1)
{
lean_object* v_head_2572_; lean_object* v_state_2573_; lean_object* v___x_2574_; 
v_head_2572_ = lean_ctor_get(v_stateStack_2571_, 0);
lean_inc(v_head_2572_);
lean_dec_ref_known(v_stateStack_2571_, 2);
v_state_2573_ = lean_ctor_get(v_head_2572_, 0);
lean_inc_ref(v_state_2573_);
lean_dec(v_head_2572_);
v___x_2574_ = lean_thunk_get_own(v_state_2573_);
lean_dec_ref(v_state_2573_);
return v___x_2574_;
}
else
{
lean_object* v___x_2575_; lean_object* v___x_2576_; 
lean_dec(v_stateStack_2571_);
v___x_2575_ = lean_obj_once(&l_Lean_ScopedEnvExtension_getState___redArg___closed__3, &l_Lean_ScopedEnvExtension_getState___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_getState___redArg___closed__3);
v___x_2576_ = l_panic___redArg(v_inst_2560_, v___x_2575_);
return v___x_2576_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___redArg___boxed(lean_object* v_inst_2577_, lean_object* v_ext_2578_, lean_object* v_env_2579_, lean_object* v_asyncMode_2580_, lean_object* v_genRecorded_2581_){
_start:
{
uint8_t v_genRecorded_boxed_2582_; lean_object* v_res_2583_; 
v_genRecorded_boxed_2582_ = lean_unbox(v_genRecorded_2581_);
v_res_2583_ = l_Lean_ScopedEnvExtension_getState___redArg(v_inst_2577_, v_ext_2578_, v_env_2579_, v_asyncMode_2580_, v_genRecorded_boxed_2582_);
lean_dec(v_asyncMode_2580_);
lean_dec_ref(v_env_2579_);
lean_dec_ref(v_ext_2578_);
lean_dec(v_inst_2577_);
return v_res_2583_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState(lean_object* v_00_u03c3_2584_, lean_object* v_00_u03b1_2585_, lean_object* v_00_u03b2_2586_, lean_object* v_inst_2587_, lean_object* v_ext_2588_, lean_object* v_env_2589_, lean_object* v_asyncMode_2590_, uint8_t v_genRecorded_2591_){
_start:
{
lean_object* v___x_2592_; 
v___x_2592_ = l_Lean_ScopedEnvExtension_getState___redArg(v_inst_2587_, v_ext_2588_, v_env_2589_, v_asyncMode_2590_, v_genRecorded_2591_);
return v___x_2592_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_getState___boxed(lean_object* v_00_u03c3_2593_, lean_object* v_00_u03b1_2594_, lean_object* v_00_u03b2_2595_, lean_object* v_inst_2596_, lean_object* v_ext_2597_, lean_object* v_env_2598_, lean_object* v_asyncMode_2599_, lean_object* v_genRecorded_2600_){
_start:
{
uint8_t v_genRecorded_boxed_2601_; lean_object* v_res_2602_; 
v_genRecorded_boxed_2601_ = lean_unbox(v_genRecorded_2600_);
v_res_2602_ = l_Lean_ScopedEnvExtension_getState(v_00_u03c3_2593_, v_00_u03b1_2594_, v_00_u03b2_2595_, v_inst_2596_, v_ext_2597_, v_env_2598_, v_asyncMode_2599_, v_genRecorded_boxed_2601_);
lean_dec(v_asyncMode_2599_);
lean_dec_ref(v_env_2598_);
lean_dec_ref(v_ext_2597_);
lean_dec(v_inst_2596_);
return v_res_2602_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped___redArg___lam__0(lean_object* v___y_2603_, lean_object* v_tail_2604_, lean_object* v_s_2605_){
_start:
{
lean_object* v_scopedEntries_2606_; lean_object* v_newEntries_2607_; lean_object* v___x_2609_; uint8_t v_isShared_2610_; uint8_t v_isSharedCheck_2615_; 
v_scopedEntries_2606_ = lean_ctor_get(v_s_2605_, 1);
v_newEntries_2607_ = lean_ctor_get(v_s_2605_, 2);
v_isSharedCheck_2615_ = !lean_is_exclusive(v_s_2605_);
if (v_isSharedCheck_2615_ == 0)
{
lean_object* v_unused_2616_; 
v_unused_2616_ = lean_ctor_get(v_s_2605_, 0);
lean_dec(v_unused_2616_);
v___x_2609_ = v_s_2605_;
v_isShared_2610_ = v_isSharedCheck_2615_;
goto v_resetjp_2608_;
}
else
{
lean_inc(v_newEntries_2607_);
lean_inc(v_scopedEntries_2606_);
lean_dec(v_s_2605_);
v___x_2609_ = lean_box(0);
v_isShared_2610_ = v_isSharedCheck_2615_;
goto v_resetjp_2608_;
}
v_resetjp_2608_:
{
lean_object* v___x_2611_; lean_object* v___x_2613_; 
v___x_2611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2611_, 0, v___y_2603_);
lean_ctor_set(v___x_2611_, 1, v_tail_2604_);
if (v_isShared_2610_ == 0)
{
lean_ctor_set(v___x_2609_, 0, v___x_2611_);
v___x_2613_ = v___x_2609_;
goto v_reusejp_2612_;
}
else
{
lean_object* v_reuseFailAlloc_2614_; 
v_reuseFailAlloc_2614_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2614_, 0, v___x_2611_);
lean_ctor_set(v_reuseFailAlloc_2614_, 1, v_scopedEntries_2606_);
lean_ctor_set(v_reuseFailAlloc_2614_, 2, v_newEntries_2607_);
v___x_2613_ = v_reuseFailAlloc_2614_;
goto v_reusejp_2612_;
}
v_reusejp_2612_:
{
return v___x_2613_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___lam__0(lean_object* v_descr_2617_, lean_object* v___x_2618_, lean_object* v_x_2619_){
_start:
{
lean_object* v_addEntry_2620_; lean_object* v___x_2621_; 
v_addEntry_2620_ = lean_ctor_get(v_descr_2617_, 4);
lean_inc(v_addEntry_2620_);
lean_dec_ref(v_descr_2617_);
v___x_2621_ = lean_apply_2(v_addEntry_2620_, v_x_2619_, v___x_2618_);
return v___x_2621_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(lean_object* v_ext_2622_, lean_object* v_as_2623_, size_t v_i_2624_, size_t v_stop_2625_, lean_object* v_b_2626_){
_start:
{
uint8_t v___x_2627_; 
v___x_2627_ = lean_usize_dec_eq(v_i_2624_, v_stop_2625_);
if (v___x_2627_ == 0)
{
lean_object* v_descr_2628_; lean_object* v___x_2629_; lean_object* v___f_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; size_t v___x_2633_; size_t v___x_2634_; 
v_descr_2628_ = lean_ctor_get(v_ext_2622_, 0);
v___x_2629_ = lean_array_uget_borrowed(v_as_2623_, v_i_2624_);
lean_inc_n(v___x_2629_, 2);
lean_inc_ref_n(v_descr_2628_, 2);
v___f_2630_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2630_, 0, v_descr_2628_);
lean_closure_set(v___f_2630_, 1, v___x_2629_);
v___x_2631_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_b_2626_, v___f_2630_);
v___x_2632_ = l_Lean_ScopedEnvExtension_Descr_noteScopeChange___redArg(v_descr_2628_, v___x_2631_, v___x_2629_);
v___x_2633_ = ((size_t)1ULL);
v___x_2634_ = lean_usize_add(v_i_2624_, v___x_2633_);
v_i_2624_ = v___x_2634_;
v_b_2626_ = v___x_2632_;
goto _start;
}
else
{
lean_dec_ref(v_ext_2622_);
return v_b_2626_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg___boxed(lean_object* v_ext_2636_, lean_object* v_as_2637_, lean_object* v_i_2638_, lean_object* v_stop_2639_, lean_object* v_b_2640_){
_start:
{
size_t v_i_boxed_2641_; size_t v_stop_boxed_2642_; lean_object* v_res_2643_; 
v_i_boxed_2641_ = lean_unbox_usize(v_i_2638_);
lean_dec(v_i_2638_);
v_stop_boxed_2642_ = lean_unbox_usize(v_stop_2639_);
lean_dec(v_stop_2639_);
v_res_2643_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2636_, v_as_2637_, v_i_boxed_2641_, v_stop_boxed_2642_, v_b_2640_);
lean_dec_ref(v_as_2637_);
return v_res_2643_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(lean_object* v_ext_2644_, lean_object* v_x_2645_, lean_object* v_x_2646_){
_start:
{
if (lean_obj_tag(v_x_2645_) == 0)
{
lean_object* v_cs_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; uint8_t v___x_2650_; 
v_cs_2647_ = lean_ctor_get(v_x_2645_, 0);
v___x_2648_ = lean_unsigned_to_nat(0u);
v___x_2649_ = lean_array_get_size(v_cs_2647_);
v___x_2650_ = lean_nat_dec_lt(v___x_2648_, v___x_2649_);
if (v___x_2650_ == 0)
{
lean_dec_ref(v_ext_2644_);
return v_x_2646_;
}
else
{
size_t v___x_2651_; size_t v___x_2652_; lean_object* v___x_2653_; 
v___x_2651_ = ((size_t)0ULL);
v___x_2652_ = lean_usize_of_nat(v___x_2649_);
v___x_2653_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_2644_, v_cs_2647_, v___x_2651_, v___x_2652_, v_x_2646_);
return v___x_2653_;
}
}
else
{
lean_object* v_vs_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; uint8_t v___x_2657_; 
v_vs_2654_ = lean_ctor_get(v_x_2645_, 0);
v___x_2655_ = lean_unsigned_to_nat(0u);
v___x_2656_ = lean_array_get_size(v_vs_2654_);
v___x_2657_ = lean_nat_dec_lt(v___x_2655_, v___x_2656_);
if (v___x_2657_ == 0)
{
lean_dec_ref(v_ext_2644_);
return v_x_2646_;
}
else
{
size_t v___x_2658_; size_t v___x_2659_; lean_object* v___x_2660_; 
v___x_2658_ = ((size_t)0ULL);
v___x_2659_ = lean_usize_of_nat(v___x_2656_);
v___x_2660_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2644_, v_vs_2654_, v___x_2658_, v___x_2659_, v_x_2646_);
return v___x_2660_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(lean_object* v_ext_2661_, lean_object* v_as_2662_, size_t v_i_2663_, size_t v_stop_2664_, lean_object* v_b_2665_){
_start:
{
uint8_t v___x_2666_; 
v___x_2666_ = lean_usize_dec_eq(v_i_2663_, v_stop_2664_);
if (v___x_2666_ == 0)
{
lean_object* v___x_2667_; lean_object* v___x_2668_; size_t v___x_2669_; size_t v___x_2670_; 
v___x_2667_ = lean_array_uget_borrowed(v_as_2662_, v_i_2663_);
lean_inc_ref(v_ext_2661_);
v___x_2668_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_2661_, v___x_2667_, v_b_2665_);
v___x_2669_ = ((size_t)1ULL);
v___x_2670_ = lean_usize_add(v_i_2663_, v___x_2669_);
v_i_2663_ = v___x_2670_;
v_b_2665_ = v___x_2668_;
goto _start;
}
else
{
lean_dec_ref(v_ext_2661_);
return v_b_2665_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg___boxed(lean_object* v_ext_2672_, lean_object* v_as_2673_, lean_object* v_i_2674_, lean_object* v_stop_2675_, lean_object* v_b_2676_){
_start:
{
size_t v_i_boxed_2677_; size_t v_stop_boxed_2678_; lean_object* v_res_2679_; 
v_i_boxed_2677_ = lean_unbox_usize(v_i_2674_);
lean_dec(v_i_2674_);
v_stop_boxed_2678_ = lean_unbox_usize(v_stop_2675_);
lean_dec(v_stop_2675_);
v_res_2679_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_2672_, v_as_2673_, v_i_boxed_2677_, v_stop_boxed_2678_, v_b_2676_);
lean_dec_ref(v_as_2673_);
return v_res_2679_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg___boxed(lean_object* v_ext_2680_, lean_object* v_x_2681_, lean_object* v_x_2682_){
_start:
{
lean_object* v_res_2683_; 
v_res_2683_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_2680_, v_x_2681_, v_x_2682_);
lean_dec_ref(v_x_2681_);
return v_res_2683_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_2684_; 
v___x_2684_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_2684_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(lean_object* v_ext_2685_, lean_object* v_x_2686_, size_t v_x_2687_, size_t v_x_2688_, lean_object* v_x_2689_){
_start:
{
if (lean_obj_tag(v_x_2686_) == 0)
{
lean_object* v_cs_2690_; lean_object* v___x_2691_; size_t v___x_2692_; lean_object* v_j_2693_; lean_object* v___x_2694_; size_t v___x_2695_; size_t v___x_2696_; size_t v___x_2697_; size_t v___x_2698_; size_t v___x_2699_; size_t v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; uint8_t v___x_2705_; 
v_cs_2690_ = lean_ctor_get(v_x_2686_, 0);
v___x_2691_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0);
v___x_2692_ = lean_usize_shift_right(v_x_2687_, v_x_2688_);
v_j_2693_ = lean_usize_to_nat(v___x_2692_);
v___x_2694_ = lean_array_get_borrowed(v___x_2691_, v_cs_2690_, v_j_2693_);
v___x_2695_ = ((size_t)1ULL);
v___x_2696_ = lean_usize_shift_left(v___x_2695_, v_x_2688_);
v___x_2697_ = lean_usize_sub(v___x_2696_, v___x_2695_);
v___x_2698_ = lean_usize_land(v_x_2687_, v___x_2697_);
v___x_2699_ = ((size_t)5ULL);
v___x_2700_ = lean_usize_sub(v_x_2688_, v___x_2699_);
lean_inc_ref(v_ext_2685_);
v___x_2701_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_2685_, v___x_2694_, v___x_2698_, v___x_2700_, v_x_2689_);
v___x_2702_ = lean_unsigned_to_nat(1u);
v___x_2703_ = lean_nat_add(v_j_2693_, v___x_2702_);
lean_dec(v_j_2693_);
v___x_2704_ = lean_array_get_size(v_cs_2690_);
v___x_2705_ = lean_nat_dec_lt(v___x_2703_, v___x_2704_);
if (v___x_2705_ == 0)
{
lean_dec(v___x_2703_);
lean_dec_ref(v_ext_2685_);
return v___x_2701_;
}
else
{
size_t v___x_2706_; size_t v___x_2707_; lean_object* v___x_2708_; 
v___x_2706_ = lean_usize_of_nat(v___x_2703_);
lean_dec(v___x_2703_);
v___x_2707_ = lean_usize_of_nat(v___x_2704_);
v___x_2708_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_2685_, v_cs_2690_, v___x_2706_, v___x_2707_, v___x_2701_);
return v___x_2708_;
}
}
else
{
lean_object* v_vs_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; uint8_t v___x_2712_; 
v_vs_2709_ = lean_ctor_get(v_x_2686_, 0);
v___x_2710_ = lean_usize_to_nat(v_x_2687_);
v___x_2711_ = lean_array_get_size(v_vs_2709_);
v___x_2712_ = lean_nat_dec_lt(v___x_2710_, v___x_2711_);
if (v___x_2712_ == 0)
{
lean_dec(v___x_2710_);
lean_dec_ref(v_ext_2685_);
return v_x_2689_;
}
else
{
size_t v___x_2713_; size_t v___x_2714_; lean_object* v___x_2715_; 
v___x_2713_ = lean_usize_of_nat(v___x_2710_);
lean_dec(v___x_2710_);
v___x_2714_ = lean_usize_of_nat(v___x_2711_);
v___x_2715_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2685_, v_vs_2709_, v___x_2713_, v___x_2714_, v_x_2689_);
return v___x_2715_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___boxed(lean_object* v_ext_2716_, lean_object* v_x_2717_, lean_object* v_x_2718_, lean_object* v_x_2719_, lean_object* v_x_2720_){
_start:
{
size_t v_x_2609__boxed_2721_; size_t v_x_2610__boxed_2722_; lean_object* v_res_2723_; 
v_x_2609__boxed_2721_ = lean_unbox_usize(v_x_2718_);
lean_dec(v_x_2718_);
v_x_2610__boxed_2722_ = lean_unbox_usize(v_x_2719_);
lean_dec(v_x_2719_);
v_res_2723_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_2716_, v_x_2717_, v_x_2609__boxed_2721_, v_x_2610__boxed_2722_, v_x_2720_);
lean_dec_ref(v_x_2717_);
return v_res_2723_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(lean_object* v_ext_2724_, lean_object* v_t_2725_, lean_object* v_init_2726_, lean_object* v_start_2727_){
_start:
{
lean_object* v___x_2728_; uint8_t v___x_2729_; 
v___x_2728_ = lean_unsigned_to_nat(0u);
v___x_2729_ = lean_nat_dec_eq(v_start_2727_, v___x_2728_);
if (v___x_2729_ == 0)
{
lean_object* v_root_2730_; lean_object* v_tail_2731_; size_t v_shift_2732_; lean_object* v_tailOff_2733_; uint8_t v___x_2734_; 
v_root_2730_ = lean_ctor_get(v_t_2725_, 0);
v_tail_2731_ = lean_ctor_get(v_t_2725_, 1);
v_shift_2732_ = lean_ctor_get_usize(v_t_2725_, 4);
v_tailOff_2733_ = lean_ctor_get(v_t_2725_, 3);
v___x_2734_ = lean_nat_dec_le(v_tailOff_2733_, v_start_2727_);
if (v___x_2734_ == 0)
{
size_t v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; uint8_t v___x_2738_; 
v___x_2735_ = lean_usize_of_nat(v_start_2727_);
lean_inc_ref(v_ext_2724_);
v___x_2736_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_2724_, v_root_2730_, v___x_2735_, v_shift_2732_, v_init_2726_);
v___x_2737_ = lean_array_get_size(v_tail_2731_);
v___x_2738_ = lean_nat_dec_lt(v___x_2728_, v___x_2737_);
if (v___x_2738_ == 0)
{
lean_dec_ref(v_ext_2724_);
return v___x_2736_;
}
else
{
size_t v___x_2739_; size_t v___x_2740_; lean_object* v___x_2741_; 
v___x_2739_ = ((size_t)0ULL);
v___x_2740_ = lean_usize_of_nat(v___x_2737_);
v___x_2741_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2724_, v_tail_2731_, v___x_2739_, v___x_2740_, v___x_2736_);
return v___x_2741_;
}
}
else
{
lean_object* v___x_2742_; lean_object* v___x_2743_; uint8_t v___x_2744_; 
v___x_2742_ = lean_nat_sub(v_start_2727_, v_tailOff_2733_);
v___x_2743_ = lean_array_get_size(v_tail_2731_);
v___x_2744_ = lean_nat_dec_lt(v___x_2742_, v___x_2743_);
if (v___x_2744_ == 0)
{
lean_dec(v___x_2742_);
lean_dec_ref(v_ext_2724_);
return v_init_2726_;
}
else
{
size_t v___x_2745_; size_t v___x_2746_; lean_object* v___x_2747_; 
v___x_2745_ = lean_usize_of_nat(v___x_2742_);
lean_dec(v___x_2742_);
v___x_2746_ = lean_usize_of_nat(v___x_2743_);
v___x_2747_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2724_, v_tail_2731_, v___x_2745_, v___x_2746_, v_init_2726_);
return v___x_2747_;
}
}
}
else
{
lean_object* v_root_2748_; lean_object* v_tail_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; uint8_t v___x_2752_; 
v_root_2748_ = lean_ctor_get(v_t_2725_, 0);
v_tail_2749_ = lean_ctor_get(v_t_2725_, 1);
lean_inc_ref(v_ext_2724_);
v___x_2750_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_2724_, v_root_2748_, v_init_2726_);
v___x_2751_ = lean_array_get_size(v_tail_2749_);
v___x_2752_ = lean_nat_dec_lt(v___x_2728_, v___x_2751_);
if (v___x_2752_ == 0)
{
lean_dec_ref(v_ext_2724_);
return v___x_2750_;
}
else
{
size_t v___x_2753_; size_t v___x_2754_; lean_object* v___x_2755_; 
v___x_2753_ = ((size_t)0ULL);
v___x_2754_ = lean_usize_of_nat(v___x_2751_);
v___x_2755_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_2724_, v_tail_2749_, v___x_2753_, v___x_2754_, v___x_2750_);
return v___x_2755_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg___boxed(lean_object* v_ext_2756_, lean_object* v_t_2757_, lean_object* v_init_2758_, lean_object* v_start_2759_){
_start:
{
lean_object* v_res_2760_; 
v_res_2760_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(v_ext_2756_, v_t_2757_, v_init_2758_, v_start_2759_);
lean_dec(v_start_2759_);
lean_dec_ref(v_t_2757_);
return v_res_2760_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(lean_object* v_val_2761_, lean_object* v_as_2762_, size_t v_i_2763_, size_t v_stop_2764_, lean_object* v_b_2765_){
_start:
{
uint8_t v___x_2766_; 
v___x_2766_ = lean_usize_dec_eq(v_i_2763_, v_stop_2764_);
if (v___x_2766_ == 0)
{
lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; size_t v___x_2770_; size_t v___x_2771_; 
v___x_2767_ = lean_array_uget_borrowed(v_as_2762_, v_i_2763_);
lean_inc_ref(v_val_2761_);
lean_inc(v___x_2767_);
v___x_2768_ = lean_apply_1(v_val_2761_, v___x_2767_);
v___x_2769_ = lean_array_push(v_b_2765_, v___x_2768_);
v___x_2770_ = ((size_t)1ULL);
v___x_2771_ = lean_usize_add(v_i_2763_, v___x_2770_);
v_i_2763_ = v___x_2771_;
v_b_2765_ = v___x_2769_;
goto _start;
}
else
{
lean_dec_ref(v_val_2761_);
return v_b_2765_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg___boxed(lean_object* v_val_2773_, lean_object* v_as_2774_, lean_object* v_i_2775_, lean_object* v_stop_2776_, lean_object* v_b_2777_){
_start:
{
size_t v_i_boxed_2778_; size_t v_stop_boxed_2779_; lean_object* v_res_2780_; 
v_i_boxed_2778_ = lean_unbox_usize(v_i_2775_);
lean_dec(v_i_2775_);
v_stop_boxed_2779_ = lean_unbox_usize(v_stop_2776_);
lean_dec(v_stop_2776_);
v_res_2780_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2773_, v_as_2774_, v_i_boxed_2778_, v_stop_boxed_2779_, v_b_2777_);
lean_dec_ref(v_as_2774_);
return v_res_2780_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(lean_object* v_val_2781_, lean_object* v_x_2782_, lean_object* v_x_2783_){
_start:
{
if (lean_obj_tag(v_x_2782_) == 0)
{
lean_object* v_cs_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; uint8_t v___x_2787_; 
v_cs_2784_ = lean_ctor_get(v_x_2782_, 0);
v___x_2785_ = lean_unsigned_to_nat(0u);
v___x_2786_ = lean_array_get_size(v_cs_2784_);
v___x_2787_ = lean_nat_dec_lt(v___x_2785_, v___x_2786_);
if (v___x_2787_ == 0)
{
lean_dec_ref(v_val_2781_);
return v_x_2783_;
}
else
{
size_t v___x_2788_; size_t v___x_2789_; lean_object* v___x_2790_; 
v___x_2788_ = ((size_t)0ULL);
v___x_2789_ = lean_usize_of_nat(v___x_2786_);
v___x_2790_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_2781_, v_cs_2784_, v___x_2788_, v___x_2789_, v_x_2783_);
return v___x_2790_;
}
}
else
{
lean_object* v_vs_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; uint8_t v___x_2794_; 
v_vs_2791_ = lean_ctor_get(v_x_2782_, 0);
v___x_2792_ = lean_unsigned_to_nat(0u);
v___x_2793_ = lean_array_get_size(v_vs_2791_);
v___x_2794_ = lean_nat_dec_lt(v___x_2792_, v___x_2793_);
if (v___x_2794_ == 0)
{
lean_dec_ref(v_val_2781_);
return v_x_2783_;
}
else
{
size_t v___x_2795_; size_t v___x_2796_; lean_object* v___x_2797_; 
v___x_2795_ = ((size_t)0ULL);
v___x_2796_ = lean_usize_of_nat(v___x_2793_);
v___x_2797_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2781_, v_vs_2791_, v___x_2795_, v___x_2796_, v_x_2783_);
return v___x_2797_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(lean_object* v_val_2798_, lean_object* v_as_2799_, size_t v_i_2800_, size_t v_stop_2801_, lean_object* v_b_2802_){
_start:
{
uint8_t v___x_2803_; 
v___x_2803_ = lean_usize_dec_eq(v_i_2800_, v_stop_2801_);
if (v___x_2803_ == 0)
{
lean_object* v___x_2804_; lean_object* v___x_2805_; size_t v___x_2806_; size_t v___x_2807_; 
v___x_2804_ = lean_array_uget_borrowed(v_as_2799_, v_i_2800_);
lean_inc_ref(v_val_2798_);
v___x_2805_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_2798_, v___x_2804_, v_b_2802_);
v___x_2806_ = ((size_t)1ULL);
v___x_2807_ = lean_usize_add(v_i_2800_, v___x_2806_);
v_i_2800_ = v___x_2807_;
v_b_2802_ = v___x_2805_;
goto _start;
}
else
{
lean_dec_ref(v_val_2798_);
return v_b_2802_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_val_2809_, lean_object* v_as_2810_, lean_object* v_i_2811_, lean_object* v_stop_2812_, lean_object* v_b_2813_){
_start:
{
size_t v_i_boxed_2814_; size_t v_stop_boxed_2815_; lean_object* v_res_2816_; 
v_i_boxed_2814_ = lean_unbox_usize(v_i_2811_);
lean_dec(v_i_2811_);
v_stop_boxed_2815_ = lean_unbox_usize(v_stop_2812_);
lean_dec(v_stop_2812_);
v_res_2816_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_2809_, v_as_2810_, v_i_boxed_2814_, v_stop_boxed_2815_, v_b_2813_);
lean_dec_ref(v_as_2810_);
return v_res_2816_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg___boxed(lean_object* v_val_2817_, lean_object* v_x_2818_, lean_object* v_x_2819_){
_start:
{
lean_object* v_res_2820_; 
v_res_2820_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_2817_, v_x_2818_, v_x_2819_);
lean_dec_ref(v_x_2818_);
return v_res_2820_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(lean_object* v_val_2821_, lean_object* v_x_2822_, size_t v_x_2823_, size_t v_x_2824_, lean_object* v_x_2825_){
_start:
{
if (lean_obj_tag(v_x_2822_) == 0)
{
lean_object* v_cs_2826_; lean_object* v___x_2827_; size_t v___x_2828_; lean_object* v_j_2829_; lean_object* v___x_2830_; size_t v___x_2831_; size_t v___x_2832_; size_t v___x_2833_; size_t v___x_2834_; size_t v___x_2835_; size_t v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; uint8_t v___x_2841_; 
v_cs_2826_ = lean_ctor_get(v_x_2822_, 0);
v___x_2827_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg___closed__0);
v___x_2828_ = lean_usize_shift_right(v_x_2823_, v_x_2824_);
v_j_2829_ = lean_usize_to_nat(v___x_2828_);
v___x_2830_ = lean_array_get_borrowed(v___x_2827_, v_cs_2826_, v_j_2829_);
v___x_2831_ = ((size_t)1ULL);
v___x_2832_ = lean_usize_shift_left(v___x_2831_, v_x_2824_);
v___x_2833_ = lean_usize_sub(v___x_2832_, v___x_2831_);
v___x_2834_ = lean_usize_land(v_x_2823_, v___x_2833_);
v___x_2835_ = ((size_t)5ULL);
v___x_2836_ = lean_usize_sub(v_x_2824_, v___x_2835_);
lean_inc_ref(v_val_2821_);
v___x_2837_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2821_, v___x_2830_, v___x_2834_, v___x_2836_, v_x_2825_);
v___x_2838_ = lean_unsigned_to_nat(1u);
v___x_2839_ = lean_nat_add(v_j_2829_, v___x_2838_);
lean_dec(v_j_2829_);
v___x_2840_ = lean_array_get_size(v_cs_2826_);
v___x_2841_ = lean_nat_dec_lt(v___x_2839_, v___x_2840_);
if (v___x_2841_ == 0)
{
lean_dec(v___x_2839_);
lean_dec_ref(v_val_2821_);
return v___x_2837_;
}
else
{
size_t v___x_2842_; size_t v___x_2843_; lean_object* v___x_2844_; 
v___x_2842_ = lean_usize_of_nat(v___x_2839_);
lean_dec(v___x_2839_);
v___x_2843_ = lean_usize_of_nat(v___x_2840_);
v___x_2844_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_2821_, v_cs_2826_, v___x_2842_, v___x_2843_, v___x_2837_);
return v___x_2844_;
}
}
else
{
lean_object* v_vs_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; uint8_t v___x_2848_; 
v_vs_2845_ = lean_ctor_get(v_x_2822_, 0);
v___x_2846_ = lean_usize_to_nat(v_x_2823_);
v___x_2847_ = lean_array_get_size(v_vs_2845_);
v___x_2848_ = lean_nat_dec_lt(v___x_2846_, v___x_2847_);
if (v___x_2848_ == 0)
{
lean_dec(v___x_2846_);
lean_dec_ref(v_val_2821_);
return v_x_2825_;
}
else
{
size_t v___x_2849_; size_t v___x_2850_; lean_object* v___x_2851_; 
v___x_2849_ = lean_usize_of_nat(v___x_2846_);
lean_dec(v___x_2846_);
v___x_2850_ = lean_usize_of_nat(v___x_2847_);
v___x_2851_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2821_, v_vs_2845_, v___x_2849_, v___x_2850_, v_x_2825_);
return v___x_2851_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg___boxed(lean_object* v_val_2852_, lean_object* v_x_2853_, lean_object* v_x_2854_, lean_object* v_x_2855_, lean_object* v_x_2856_){
_start:
{
size_t v_x_2787__boxed_2857_; size_t v_x_2788__boxed_2858_; lean_object* v_res_2859_; 
v_x_2787__boxed_2857_ = lean_unbox_usize(v_x_2854_);
lean_dec(v_x_2854_);
v_x_2788__boxed_2858_ = lean_unbox_usize(v_x_2855_);
lean_dec(v_x_2855_);
v_res_2859_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2852_, v_x_2853_, v_x_2787__boxed_2857_, v_x_2788__boxed_2858_, v_x_2856_);
lean_dec_ref(v_x_2853_);
return v_res_2859_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(lean_object* v_val_2860_, lean_object* v_t_2861_, lean_object* v_init_2862_, lean_object* v_start_2863_){
_start:
{
lean_object* v___x_2864_; uint8_t v___x_2865_; 
v___x_2864_ = lean_unsigned_to_nat(0u);
v___x_2865_ = lean_nat_dec_eq(v_start_2863_, v___x_2864_);
if (v___x_2865_ == 0)
{
lean_object* v_root_2866_; lean_object* v_tail_2867_; size_t v_shift_2868_; lean_object* v_tailOff_2869_; uint8_t v___x_2870_; 
v_root_2866_ = lean_ctor_get(v_t_2861_, 0);
v_tail_2867_ = lean_ctor_get(v_t_2861_, 1);
v_shift_2868_ = lean_ctor_get_usize(v_t_2861_, 4);
v_tailOff_2869_ = lean_ctor_get(v_t_2861_, 3);
v___x_2870_ = lean_nat_dec_le(v_tailOff_2869_, v_start_2863_);
if (v___x_2870_ == 0)
{
size_t v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; uint8_t v___x_2874_; 
v___x_2871_ = lean_usize_of_nat(v_start_2863_);
lean_inc_ref(v_val_2860_);
v___x_2872_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2860_, v_root_2866_, v___x_2871_, v_shift_2868_, v_init_2862_);
v___x_2873_ = lean_array_get_size(v_tail_2867_);
v___x_2874_ = lean_nat_dec_lt(v___x_2864_, v___x_2873_);
if (v___x_2874_ == 0)
{
lean_dec_ref(v_val_2860_);
return v___x_2872_;
}
else
{
size_t v___x_2875_; size_t v___x_2876_; lean_object* v___x_2877_; 
v___x_2875_ = ((size_t)0ULL);
v___x_2876_ = lean_usize_of_nat(v___x_2873_);
v___x_2877_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2860_, v_tail_2867_, v___x_2875_, v___x_2876_, v___x_2872_);
return v___x_2877_;
}
}
else
{
lean_object* v___x_2878_; lean_object* v___x_2879_; uint8_t v___x_2880_; 
v___x_2878_ = lean_nat_sub(v_start_2863_, v_tailOff_2869_);
v___x_2879_ = lean_array_get_size(v_tail_2867_);
v___x_2880_ = lean_nat_dec_lt(v___x_2878_, v___x_2879_);
if (v___x_2880_ == 0)
{
lean_dec(v___x_2878_);
lean_dec_ref(v_val_2860_);
return v_init_2862_;
}
else
{
size_t v___x_2881_; size_t v___x_2882_; lean_object* v___x_2883_; 
v___x_2881_ = lean_usize_of_nat(v___x_2878_);
lean_dec(v___x_2878_);
v___x_2882_ = lean_usize_of_nat(v___x_2879_);
v___x_2883_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2860_, v_tail_2867_, v___x_2881_, v___x_2882_, v_init_2862_);
return v___x_2883_;
}
}
}
else
{
lean_object* v_root_2884_; lean_object* v_tail_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; uint8_t v___x_2888_; 
v_root_2884_ = lean_ctor_get(v_t_2861_, 0);
v_tail_2885_ = lean_ctor_get(v_t_2861_, 1);
lean_inc_ref(v_val_2860_);
v___x_2886_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_2860_, v_root_2884_, v_init_2862_);
v___x_2887_ = lean_array_get_size(v_tail_2885_);
v___x_2888_ = lean_nat_dec_lt(v___x_2864_, v___x_2887_);
if (v___x_2888_ == 0)
{
lean_dec_ref(v_val_2860_);
return v___x_2886_;
}
else
{
size_t v___x_2889_; size_t v___x_2890_; lean_object* v___x_2891_; 
v___x_2889_ = ((size_t)0ULL);
v___x_2890_ = lean_usize_of_nat(v___x_2887_);
v___x_2891_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_2860_, v_tail_2885_, v___x_2889_, v___x_2890_, v___x_2886_);
return v___x_2891_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg___boxed(lean_object* v_val_2892_, lean_object* v_t_2893_, lean_object* v_init_2894_, lean_object* v_start_2895_){
_start:
{
lean_object* v_res_2896_; 
v_res_2896_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(v_val_2892_, v_t_2893_, v_init_2894_, v_start_2895_);
lean_dec(v_start_2895_);
lean_dec_ref(v_t_2893_);
return v_res_2896_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped___redArg(lean_object* v_ext_2897_, lean_object* v_env_2898_, lean_object* v_namespaceName_2899_){
_start:
{
lean_object* v_ext_2900_; lean_object* v_descr_2901_; lean_object* v_toEnvExtension_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; uint8_t v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v_state_2908_; lean_object* v_stateStack_2909_; 
v_ext_2900_ = lean_ctor_get(v_ext_2897_, 1);
v_descr_2901_ = lean_ctor_get(v_ext_2897_, 0);
v_toEnvExtension_2902_ = lean_ctor_get(v_ext_2900_, 0);
v___x_2903_ = lean_box(1);
v___x_2904_ = lean_box(0);
v___x_2905_ = 0;
v___x_2906_ = lean_obj_once(&l_Lean_ScopedEnvExtension_popScope___redArg___closed__0, &l_Lean_ScopedEnvExtension_popScope___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_popScope___redArg___closed__0);
v___x_2907_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2906_, v_toEnvExtension_2902_, v_env_2898_, v___x_2903_, v___x_2904_, v___x_2905_);
v_state_2908_ = lean_ctor_get(v___x_2907_, 1);
lean_inc(v_state_2908_);
lean_dec(v___x_2907_);
v_stateStack_2909_ = lean_ctor_get(v_state_2908_, 0);
lean_inc(v_stateStack_2909_);
if (lean_obj_tag(v_stateStack_2909_) == 1)
{
lean_object* v_head_2910_; lean_object* v_scopedEntries_2911_; lean_object* v_tail_2912_; lean_object* v_state_2913_; lean_object* v_activeScopes_2914_; uint8_t v_delimitsLocal_2915_; uint8_t v_scopeChanged_2916_; lean_object* v_scopeChangedDecls_2917_; lean_object* v___x_2919_; uint8_t v_isShared_2920_; uint8_t v_isSharedCheck_2952_; 
v_head_2910_ = lean_ctor_get(v_stateStack_2909_, 0);
lean_inc(v_head_2910_);
v_scopedEntries_2911_ = lean_ctor_get(v_state_2908_, 1);
lean_inc_ref(v_scopedEntries_2911_);
lean_dec(v_state_2908_);
v_tail_2912_ = lean_ctor_get(v_stateStack_2909_, 1);
lean_inc(v_tail_2912_);
lean_dec_ref_known(v_stateStack_2909_, 2);
v_state_2913_ = lean_ctor_get(v_head_2910_, 0);
v_activeScopes_2914_ = lean_ctor_get(v_head_2910_, 1);
v_delimitsLocal_2915_ = lean_ctor_get_uint8(v_head_2910_, sizeof(void*)*3);
v_scopeChanged_2916_ = lean_ctor_get_uint8(v_head_2910_, sizeof(void*)*3 + 1);
v_scopeChangedDecls_2917_ = lean_ctor_get(v_head_2910_, 2);
v_isSharedCheck_2952_ = !lean_is_exclusive(v_head_2910_);
if (v_isSharedCheck_2952_ == 0)
{
v___x_2919_ = v_head_2910_;
v_isShared_2920_ = v_isSharedCheck_2952_;
goto v_resetjp_2918_;
}
else
{
lean_inc(v_scopeChangedDecls_2917_);
lean_inc(v_activeScopes_2914_);
lean_inc(v_state_2913_);
lean_dec(v_head_2910_);
v___x_2919_ = lean_box(0);
v_isShared_2920_ = v_isSharedCheck_2952_;
goto v_resetjp_2918_;
}
v_resetjp_2918_:
{
uint8_t v___x_2921_; 
v___x_2921_ = l_Lean_NameSet_contains(v_activeScopes_2914_, v_namespaceName_2899_);
if (v___x_2921_ == 0)
{
lean_object* v_activeScopes_2922_; lean_object* v_bs_x3f_2923_; lean_object* v___y_2925_; lean_object* v___y_2926_; lean_object* v___y_2931_; lean_object* v___y_2934_; 
lean_inc(v_namespaceName_2899_);
v_activeScopes_2922_ = l_Lean_NameSet_insert(v_activeScopes_2914_, v_namespaceName_2899_);
v_bs_x3f_2923_ = l_Lean_SMap_find_x3f___at___00Lean_ScopedEnvExtension_ScopedEntries_insert_spec__0___redArg(v_scopedEntries_2911_, v_namespaceName_2899_);
lean_dec(v_namespaceName_2899_);
lean_dec_ref(v_scopedEntries_2911_);
if (lean_obj_tag(v_bs_x3f_2923_) == 1)
{
lean_object* v_val_2942_; uint8_t v___x_2943_; lean_object* v___x_2945_; 
v_val_2942_ = lean_ctor_get(v_bs_x3f_2923_, 0);
v___x_2943_ = 1;
if (v_isShared_2920_ == 0)
{
lean_ctor_set(v___x_2919_, 1, v_activeScopes_2922_);
v___x_2945_ = v___x_2919_;
goto v_reusejp_2944_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v_state_2913_);
lean_ctor_set(v_reuseFailAlloc_2948_, 1, v_activeScopes_2922_);
lean_ctor_set(v_reuseFailAlloc_2948_, 2, v_scopeChangedDecls_2917_);
lean_ctor_set_uint8(v_reuseFailAlloc_2948_, sizeof(void*)*3 + 1, v_scopeChanged_2916_);
v___x_2945_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2944_;
}
v_reusejp_2944_:
{
lean_object* v___x_2946_; lean_object* v___x_2947_; 
lean_ctor_set_uint8(v___x_2945_, sizeof(void*)*3, v___x_2943_);
v___x_2946_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_ext_2897_);
v___x_2947_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(v_ext_2897_, v_val_2942_, v___x_2945_, v___x_2946_);
v___y_2934_ = v___x_2947_;
goto v___jp_2933_;
}
}
else
{
lean_object* v___x_2950_; 
if (v_isShared_2920_ == 0)
{
lean_ctor_set(v___x_2919_, 1, v_activeScopes_2922_);
v___x_2950_ = v___x_2919_;
goto v_reusejp_2949_;
}
else
{
lean_object* v_reuseFailAlloc_2951_; 
v_reuseFailAlloc_2951_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2951_, 0, v_state_2913_);
lean_ctor_set(v_reuseFailAlloc_2951_, 1, v_activeScopes_2922_);
lean_ctor_set(v_reuseFailAlloc_2951_, 2, v_scopeChangedDecls_2917_);
lean_ctor_set_uint8(v_reuseFailAlloc_2951_, sizeof(void*)*3, v_delimitsLocal_2915_);
lean_ctor_set_uint8(v_reuseFailAlloc_2951_, sizeof(void*)*3 + 1, v_scopeChanged_2916_);
v___x_2950_ = v_reuseFailAlloc_2951_;
goto v_reusejp_2949_;
}
v_reusejp_2949_:
{
v___y_2934_ = v___x_2950_;
goto v___jp_2933_;
}
}
v___jp_2924_:
{
if (lean_obj_tag(v_bs_x3f_2923_) == 0)
{
lean_object* v___x_2927_; 
v___x_2927_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2897_, v_env_2898_, v___x_2921_, v___y_2925_, v___y_2926_);
lean_dec_ref(v___y_2926_);
return v___x_2927_;
}
else
{
uint8_t v___x_2928_; lean_object* v___x_2929_; 
lean_dec_ref_known(v_bs_x3f_2923_, 1);
v___x_2928_ = 1;
v___x_2929_ = l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_modifyScopes___redArg(v_ext_2897_, v_env_2898_, v___x_2928_, v___y_2925_, v___y_2926_);
lean_dec_ref(v___y_2926_);
return v___x_2929_;
}
}
v___jp_2930_:
{
lean_object* v___x_2932_; 
v___x_2932_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
v___y_2925_ = v___y_2931_;
v___y_2926_ = v___x_2932_;
goto v___jp_2924_;
}
v___jp_2933_:
{
lean_object* v___f_2935_; 
v___f_2935_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_activateScoped___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2935_, 0, v___y_2934_);
lean_closure_set(v___f_2935_, 1, v_tail_2912_);
if (lean_obj_tag(v_bs_x3f_2923_) == 1)
{
lean_object* v_entryDecl_x3f_2936_; 
v_entryDecl_x3f_2936_ = lean_ctor_get(v_descr_2901_, 8);
if (lean_obj_tag(v_entryDecl_x3f_2936_) == 1)
{
lean_object* v_val_2937_; lean_object* v_val_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; 
v_val_2937_ = lean_ctor_get(v_bs_x3f_2923_, 0);
v_val_2938_ = lean_ctor_get(v_entryDecl_x3f_2936_, 0);
v___x_2939_ = lean_unsigned_to_nat(0u);
v___x_2940_ = ((lean_object*)(l_Lean_ScopedEnvExtension_mkInitial___redArg___closed__0));
lean_inc(v_val_2938_);
v___x_2941_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(v_val_2938_, v_val_2937_, v___x_2940_, v___x_2939_);
v___y_2925_ = v___f_2935_;
v___y_2926_ = v___x_2941_;
goto v___jp_2924_;
}
else
{
v___y_2931_ = v___f_2935_;
goto v___jp_2930_;
}
}
else
{
v___y_2931_ = v___f_2935_;
goto v___jp_2930_;
}
}
}
else
{
lean_del_object(v___x_2919_);
lean_dec_ref(v_scopeChangedDecls_2917_);
lean_dec(v_activeScopes_2914_);
lean_dec_ref(v_state_2913_);
lean_dec(v_tail_2912_);
lean_dec_ref(v_scopedEntries_2911_);
lean_dec(v_namespaceName_2899_);
lean_dec_ref(v_ext_2897_);
return v_env_2898_;
}
}
}
else
{
lean_dec(v_stateStack_2909_);
lean_dec(v_state_2908_);
lean_dec(v_namespaceName_2899_);
lean_dec_ref(v_ext_2897_);
return v_env_2898_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_activateScoped(lean_object* v_00_u03b1_2953_, lean_object* v_00_u03b2_2954_, lean_object* v_00_u03c3_2955_, lean_object* v_ext_2956_, lean_object* v_env_2957_, lean_object* v_namespaceName_2958_){
_start:
{
lean_object* v___x_2959_; 
v___x_2959_ = l_Lean_ScopedEnvExtension_activateScoped___redArg(v_ext_2956_, v_env_2957_, v_namespaceName_2958_);
return v___x_2959_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0(lean_object* v_00_u03b2_2960_, lean_object* v_val_2961_, lean_object* v_t_2962_, lean_object* v_init_2963_, lean_object* v_start_2964_){
_start:
{
lean_object* v___x_2965_; 
v___x_2965_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___redArg(v_val_2961_, v_t_2962_, v_init_2963_, v_start_2964_);
return v___x_2965_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0___boxed(lean_object* v_00_u03b2_2966_, lean_object* v_val_2967_, lean_object* v_t_2968_, lean_object* v_init_2969_, lean_object* v_start_2970_){
_start:
{
lean_object* v_res_2971_; 
v_res_2971_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0(v_00_u03b2_2966_, v_val_2967_, v_t_2968_, v_init_2969_, v_start_2970_);
lean_dec(v_start_2970_);
lean_dec_ref(v_t_2968_);
return v_res_2971_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1(lean_object* v_00_u03b2_2972_, lean_object* v_00_u03c3_2973_, lean_object* v_00_u03b1_2974_, lean_object* v_ext_2975_, lean_object* v_t_2976_, lean_object* v_init_2977_, lean_object* v_start_2978_){
_start:
{
lean_object* v___x_2979_; 
v___x_2979_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___redArg(v_ext_2975_, v_t_2976_, v_init_2977_, v_start_2978_);
return v___x_2979_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1___boxed(lean_object* v_00_u03b2_2980_, lean_object* v_00_u03c3_2981_, lean_object* v_00_u03b1_2982_, lean_object* v_ext_2983_, lean_object* v_t_2984_, lean_object* v_init_2985_, lean_object* v_start_2986_){
_start:
{
lean_object* v_res_2987_; 
v_res_2987_ = l_Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1(v_00_u03b2_2980_, v_00_u03c3_2981_, v_00_u03b1_2982_, v_ext_2983_, v_t_2984_, v_init_2985_, v_start_2986_);
lean_dec(v_start_2986_);
lean_dec_ref(v_t_2984_);
return v_res_2987_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0(lean_object* v_00_u03b2_2988_, lean_object* v_val_2989_, lean_object* v_x_2990_, size_t v_x_2991_, size_t v_x_2992_, lean_object* v_x_2993_){
_start:
{
lean_object* v___x_2994_; 
v___x_2994_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___redArg(v_val_2989_, v_x_2990_, v_x_2991_, v_x_2992_, v_x_2993_);
return v___x_2994_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2995_, lean_object* v_val_2996_, lean_object* v_x_2997_, lean_object* v_x_2998_, lean_object* v_x_2999_, lean_object* v_x_3000_){
_start:
{
size_t v_x_2996__boxed_3001_; size_t v_x_2997__boxed_3002_; lean_object* v_res_3003_; 
v_x_2996__boxed_3001_ = lean_unbox_usize(v_x_2998_);
lean_dec(v_x_2998_);
v_x_2997__boxed_3002_ = lean_unbox_usize(v_x_2999_);
lean_dec(v_x_2999_);
v_res_3003_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0(v_00_u03b2_2995_, v_val_2996_, v_x_2997_, v_x_2996__boxed_3001_, v_x_2997__boxed_3002_, v_x_3000_);
lean_dec_ref(v_x_2997_);
return v_res_3003_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1(lean_object* v_00_u03b2_3004_, lean_object* v_val_3005_, lean_object* v_as_3006_, size_t v_i_3007_, size_t v_stop_3008_, lean_object* v_b_3009_){
_start:
{
lean_object* v___x_3010_; 
v___x_3010_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___redArg(v_val_3005_, v_as_3006_, v_i_3007_, v_stop_3008_, v_b_3009_);
return v___x_3010_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3011_, lean_object* v_val_3012_, lean_object* v_as_3013_, lean_object* v_i_3014_, lean_object* v_stop_3015_, lean_object* v_b_3016_){
_start:
{
size_t v_i_boxed_3017_; size_t v_stop_boxed_3018_; lean_object* v_res_3019_; 
v_i_boxed_3017_ = lean_unbox_usize(v_i_3014_);
lean_dec(v_i_3014_);
v_stop_boxed_3018_ = lean_unbox_usize(v_stop_3015_);
lean_dec(v_stop_3015_);
v_res_3019_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__1(v_00_u03b2_3011_, v_val_3012_, v_as_3013_, v_i_boxed_3017_, v_stop_boxed_3018_, v_b_3016_);
lean_dec_ref(v_as_3013_);
return v_res_3019_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2(lean_object* v_00_u03b2_3020_, lean_object* v_val_3021_, lean_object* v_x_3022_, lean_object* v_x_3023_){
_start:
{
lean_object* v___x_3024_; 
v___x_3024_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___redArg(v_val_3021_, v_x_3022_, v_x_3023_);
return v___x_3024_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2___boxed(lean_object* v_00_u03b2_3025_, lean_object* v_val_3026_, lean_object* v_x_3027_, lean_object* v_x_3028_){
_start:
{
lean_object* v_res_3029_; 
v_res_3029_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__2(v_00_u03b2_3025_, v_val_3026_, v_x_3027_, v_x_3028_);
lean_dec_ref(v_x_3027_);
return v_res_3029_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4(lean_object* v_00_u03b2_3030_, lean_object* v_00_u03c3_3031_, lean_object* v_00_u03b1_3032_, lean_object* v_ext_3033_, lean_object* v_x_3034_, size_t v_x_3035_, size_t v_x_3036_, lean_object* v_x_3037_){
_start:
{
lean_object* v___x_3038_; 
v___x_3038_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___redArg(v_ext_3033_, v_x_3034_, v_x_3035_, v_x_3036_, v_x_3037_);
return v___x_3038_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4___boxed(lean_object* v_00_u03b2_3039_, lean_object* v_00_u03c3_3040_, lean_object* v_00_u03b1_3041_, lean_object* v_ext_3042_, lean_object* v_x_3043_, lean_object* v_x_3044_, lean_object* v_x_3045_, lean_object* v_x_3046_){
_start:
{
size_t v_x_3028__boxed_3047_; size_t v_x_3029__boxed_3048_; lean_object* v_res_3049_; 
v_x_3028__boxed_3047_ = lean_unbox_usize(v_x_3044_);
lean_dec(v_x_3044_);
v_x_3029__boxed_3048_ = lean_unbox_usize(v_x_3045_);
lean_dec(v_x_3045_);
v_res_3049_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4(v_00_u03b2_3039_, v_00_u03c3_3040_, v_00_u03b1_3041_, v_ext_3042_, v_x_3043_, v_x_3028__boxed_3047_, v_x_3029__boxed_3048_, v_x_3046_);
lean_dec_ref(v_x_3043_);
return v_res_3049_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5(lean_object* v_00_u03b2_3050_, lean_object* v_00_u03c3_3051_, lean_object* v_00_u03b1_3052_, lean_object* v_ext_3053_, lean_object* v_as_3054_, size_t v_i_3055_, size_t v_stop_3056_, lean_object* v_b_3057_){
_start:
{
lean_object* v___x_3058_; 
v___x_3058_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___redArg(v_ext_3053_, v_as_3054_, v_i_3055_, v_stop_3056_, v_b_3057_);
return v___x_3058_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5___boxed(lean_object* v_00_u03b2_3059_, lean_object* v_00_u03c3_3060_, lean_object* v_00_u03b1_3061_, lean_object* v_ext_3062_, lean_object* v_as_3063_, lean_object* v_i_3064_, lean_object* v_stop_3065_, lean_object* v_b_3066_){
_start:
{
size_t v_i_boxed_3067_; size_t v_stop_boxed_3068_; lean_object* v_res_3069_; 
v_i_boxed_3067_ = lean_unbox_usize(v_i_3064_);
lean_dec(v_i_3064_);
v_stop_boxed_3068_ = lean_unbox_usize(v_stop_3065_);
lean_dec(v_stop_3065_);
v_res_3069_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__5(v_00_u03b2_3059_, v_00_u03c3_3060_, v_00_u03b1_3061_, v_ext_3062_, v_as_3063_, v_i_boxed_3067_, v_stop_boxed_3068_, v_b_3066_);
lean_dec_ref(v_as_3063_);
return v_res_3069_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6(lean_object* v_00_u03b2_3070_, lean_object* v_00_u03c3_3071_, lean_object* v_00_u03b1_3072_, lean_object* v_ext_3073_, lean_object* v_x_3074_, lean_object* v_x_3075_){
_start:
{
lean_object* v___x_3076_; 
v___x_3076_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___redArg(v_ext_3073_, v_x_3074_, v_x_3075_);
return v___x_3076_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6___boxed(lean_object* v_00_u03b2_3077_, lean_object* v_00_u03c3_3078_, lean_object* v_00_u03b1_3079_, lean_object* v_ext_3080_, lean_object* v_x_3081_, lean_object* v_x_3082_){
_start:
{
lean_object* v_res_3083_; 
v_res_3083_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__6(v_00_u03b2_3077_, v_00_u03c3_3078_, v_00_u03b1_3079_, v_ext_3080_, v_x_3081_, v_x_3082_);
lean_dec_ref(v_x_3081_);
return v_res_3083_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3084_, lean_object* v_val_3085_, lean_object* v_as_3086_, size_t v_i_3087_, size_t v_stop_3088_, lean_object* v_b_3089_){
_start:
{
lean_object* v___x_3090_; 
v___x_3090_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___redArg(v_val_3085_, v_as_3086_, v_i_3087_, v_stop_3088_, v_b_3089_);
return v___x_3090_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3091_, lean_object* v_val_3092_, lean_object* v_as_3093_, lean_object* v_i_3094_, lean_object* v_stop_3095_, lean_object* v_b_3096_){
_start:
{
size_t v_i_boxed_3097_; size_t v_stop_boxed_3098_; lean_object* v_res_3099_; 
v_i_boxed_3097_ = lean_unbox_usize(v_i_3094_);
lean_dec(v_i_3094_);
v_stop_boxed_3098_ = lean_unbox_usize(v_stop_3095_);
lean_dec(v_stop_3095_);
v_res_3099_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__0_spec__0_spec__1(v_00_u03b2_3091_, v_val_3092_, v_as_3093_, v_i_boxed_3097_, v_stop_boxed_3098_, v_b_3096_);
lean_dec_ref(v_as_3093_);
return v_res_3099_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6(lean_object* v_00_u03b2_3100_, lean_object* v_00_u03c3_3101_, lean_object* v_00_u03b1_3102_, lean_object* v_ext_3103_, lean_object* v_as_3104_, size_t v_i_3105_, size_t v_stop_3106_, lean_object* v_b_3107_){
_start:
{
lean_object* v___x_3108_; 
v___x_3108_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___redArg(v_ext_3103_, v_as_3104_, v_i_3105_, v_stop_3106_, v_b_3107_);
return v___x_3108_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6___boxed(lean_object* v_00_u03b2_3109_, lean_object* v_00_u03c3_3110_, lean_object* v_00_u03b1_3111_, lean_object* v_ext_3112_, lean_object* v_as_3113_, lean_object* v_i_3114_, lean_object* v_stop_3115_, lean_object* v_b_3116_){
_start:
{
size_t v_i_boxed_3117_; size_t v_stop_boxed_3118_; lean_object* v_res_3119_; 
v_i_boxed_3117_ = lean_unbox_usize(v_i_3114_);
lean_dec(v_i_3114_);
v_stop_boxed_3118_ = lean_unbox_usize(v_stop_3115_);
lean_dec(v_stop_3115_);
v_res_3119_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_ScopedEnvExtension_activateScoped_spec__1_spec__4_spec__6(v_00_u03b2_3109_, v_00_u03c3_3110_, v_00_u03b1_3111_, v_ext_3112_, v_as_3113_, v_i_boxed_3117_, v_stop_boxed_3118_, v_b_3116_);
lean_dec_ref(v_as_3113_);
return v_res_3119_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0(lean_object* v_f_3120_, lean_object* v_descr_3121_, lean_object* v_ps_3122_){
_start:
{
lean_object* v_state_3123_; lean_object* v_stateStack_3124_; 
v_state_3123_ = lean_ctor_get(v_ps_3122_, 1);
lean_inc(v_state_3123_);
v_stateStack_3124_ = lean_ctor_get(v_state_3123_, 0);
lean_inc(v_stateStack_3124_);
if (lean_obj_tag(v_stateStack_3124_) == 1)
{
lean_object* v_importedEntries_3125_; lean_object* v___x_3127_; uint8_t v_isShared_3128_; uint8_t v_isSharedCheck_3167_; 
v_importedEntries_3125_ = lean_ctor_get(v_ps_3122_, 0);
v_isSharedCheck_3167_ = !lean_is_exclusive(v_ps_3122_);
if (v_isSharedCheck_3167_ == 0)
{
lean_object* v_unused_3168_; 
v_unused_3168_ = lean_ctor_get(v_ps_3122_, 1);
lean_dec(v_unused_3168_);
v___x_3127_ = v_ps_3122_;
v_isShared_3128_ = v_isSharedCheck_3167_;
goto v_resetjp_3126_;
}
else
{
lean_inc(v_importedEntries_3125_);
lean_dec(v_ps_3122_);
v___x_3127_ = lean_box(0);
v_isShared_3128_ = v_isSharedCheck_3167_;
goto v_resetjp_3126_;
}
v_resetjp_3126_:
{
lean_object* v_scopedEntries_3129_; lean_object* v_newEntries_3130_; lean_object* v___x_3132_; uint8_t v_isShared_3133_; uint8_t v_isSharedCheck_3165_; 
v_scopedEntries_3129_ = lean_ctor_get(v_state_3123_, 1);
v_newEntries_3130_ = lean_ctor_get(v_state_3123_, 2);
v_isSharedCheck_3165_ = !lean_is_exclusive(v_state_3123_);
if (v_isSharedCheck_3165_ == 0)
{
lean_object* v_unused_3166_; 
v_unused_3166_ = lean_ctor_get(v_state_3123_, 0);
lean_dec(v_unused_3166_);
v___x_3132_ = v_state_3123_;
v_isShared_3133_ = v_isSharedCheck_3165_;
goto v_resetjp_3131_;
}
else
{
lean_inc(v_newEntries_3130_);
lean_inc(v_scopedEntries_3129_);
lean_dec(v_state_3123_);
v___x_3132_ = lean_box(0);
v_isShared_3133_ = v_isSharedCheck_3165_;
goto v_resetjp_3131_;
}
v_resetjp_3131_:
{
lean_object* v_head_3134_; lean_object* v_tail_3135_; lean_object* v___x_3137_; uint8_t v_isShared_3138_; uint8_t v_isSharedCheck_3164_; 
v_head_3134_ = lean_ctor_get(v_stateStack_3124_, 0);
v_tail_3135_ = lean_ctor_get(v_stateStack_3124_, 1);
v_isSharedCheck_3164_ = !lean_is_exclusive(v_stateStack_3124_);
if (v_isSharedCheck_3164_ == 0)
{
v___x_3137_ = v_stateStack_3124_;
v_isShared_3138_ = v_isSharedCheck_3164_;
goto v_resetjp_3136_;
}
else
{
lean_inc(v_tail_3135_);
lean_inc(v_head_3134_);
lean_dec(v_stateStack_3124_);
v___x_3137_ = lean_box(0);
v_isShared_3138_ = v_isSharedCheck_3164_;
goto v_resetjp_3136_;
}
v_resetjp_3136_:
{
uint8_t v___y_3140_; uint8_t v_scopeChanged_3162_; 
v_scopeChanged_3162_ = lean_ctor_get_uint8(v_head_3134_, sizeof(void*)*3 + 1);
if (v_scopeChanged_3162_ == 0)
{
uint8_t v___x_3163_; 
v___x_3163_ = l_Lean_ScopedEnvExtension_Descr_tracksScopes___redArg(v_descr_3121_);
v___y_3140_ = v___x_3163_;
goto v___jp_3139_;
}
else
{
v___y_3140_ = v_scopeChanged_3162_;
goto v___jp_3139_;
}
v___jp_3139_:
{
lean_object* v___x_3141_; lean_object* v_state_3142_; lean_object* v_activeScopes_3143_; uint8_t v_delimitsLocal_3144_; lean_object* v_scopeChangedDecls_3145_; lean_object* v___x_3147_; uint8_t v_isShared_3148_; uint8_t v_isSharedCheck_3161_; 
v___x_3141_ = l_Lean_ScopedEnvExtension_State_modify___redArg(v_head_3134_, v_f_3120_);
v_state_3142_ = lean_ctor_get(v___x_3141_, 0);
v_activeScopes_3143_ = lean_ctor_get(v___x_3141_, 1);
v_delimitsLocal_3144_ = lean_ctor_get_uint8(v___x_3141_, sizeof(void*)*3);
v_scopeChangedDecls_3145_ = lean_ctor_get(v___x_3141_, 2);
v_isSharedCheck_3161_ = !lean_is_exclusive(v___x_3141_);
if (v_isSharedCheck_3161_ == 0)
{
v___x_3147_ = v___x_3141_;
v_isShared_3148_ = v_isSharedCheck_3161_;
goto v_resetjp_3146_;
}
else
{
lean_inc(v_scopeChangedDecls_3145_);
lean_inc(v_activeScopes_3143_);
lean_inc(v_state_3142_);
lean_dec(v___x_3141_);
v___x_3147_ = lean_box(0);
v_isShared_3148_ = v_isSharedCheck_3161_;
goto v_resetjp_3146_;
}
v_resetjp_3146_:
{
lean_object* v___x_3150_; 
if (v_isShared_3148_ == 0)
{
v___x_3150_ = v___x_3147_;
goto v_reusejp_3149_;
}
else
{
lean_object* v_reuseFailAlloc_3160_; 
v_reuseFailAlloc_3160_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_3160_, 0, v_state_3142_);
lean_ctor_set(v_reuseFailAlloc_3160_, 1, v_activeScopes_3143_);
lean_ctor_set(v_reuseFailAlloc_3160_, 2, v_scopeChangedDecls_3145_);
lean_ctor_set_uint8(v_reuseFailAlloc_3160_, sizeof(void*)*3, v_delimitsLocal_3144_);
v___x_3150_ = v_reuseFailAlloc_3160_;
goto v_reusejp_3149_;
}
v_reusejp_3149_:
{
lean_object* v___x_3152_; 
lean_ctor_set_uint8(v___x_3150_, sizeof(void*)*3 + 1, v___y_3140_);
if (v_isShared_3138_ == 0)
{
lean_ctor_set(v___x_3137_, 0, v___x_3150_);
v___x_3152_ = v___x_3137_;
goto v_reusejp_3151_;
}
else
{
lean_object* v_reuseFailAlloc_3159_; 
v_reuseFailAlloc_3159_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3159_, 0, v___x_3150_);
lean_ctor_set(v_reuseFailAlloc_3159_, 1, v_tail_3135_);
v___x_3152_ = v_reuseFailAlloc_3159_;
goto v_reusejp_3151_;
}
v_reusejp_3151_:
{
lean_object* v___x_3154_; 
if (v_isShared_3133_ == 0)
{
lean_ctor_set(v___x_3132_, 0, v___x_3152_);
v___x_3154_ = v___x_3132_;
goto v_reusejp_3153_;
}
else
{
lean_object* v_reuseFailAlloc_3158_; 
v_reuseFailAlloc_3158_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3158_, 0, v___x_3152_);
lean_ctor_set(v_reuseFailAlloc_3158_, 1, v_scopedEntries_3129_);
lean_ctor_set(v_reuseFailAlloc_3158_, 2, v_newEntries_3130_);
v___x_3154_ = v_reuseFailAlloc_3158_;
goto v_reusejp_3153_;
}
v_reusejp_3153_:
{
lean_object* v___x_3156_; 
if (v_isShared_3128_ == 0)
{
lean_ctor_set(v___x_3127_, 1, v___x_3154_);
v___x_3156_ = v___x_3127_;
goto v_reusejp_3155_;
}
else
{
lean_object* v_reuseFailAlloc_3157_; 
v_reuseFailAlloc_3157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3157_, 0, v_importedEntries_3125_);
lean_ctor_set(v_reuseFailAlloc_3157_, 1, v___x_3154_);
v___x_3156_ = v_reuseFailAlloc_3157_;
goto v_reusejp_3155_;
}
v_reusejp_3155_:
{
return v___x_3156_;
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
lean_object* v_importedEntries_3169_; lean_object* v___x_3171_; uint8_t v_isShared_3172_; uint8_t v_isSharedCheck_3176_; 
lean_dec(v_stateStack_3124_);
lean_dec(v_f_3120_);
v_importedEntries_3169_ = lean_ctor_get(v_ps_3122_, 0);
v_isSharedCheck_3176_ = !lean_is_exclusive(v_ps_3122_);
if (v_isSharedCheck_3176_ == 0)
{
lean_object* v_unused_3177_; 
v_unused_3177_ = lean_ctor_get(v_ps_3122_, 1);
lean_dec(v_unused_3177_);
v___x_3171_ = v_ps_3122_;
v_isShared_3172_ = v_isSharedCheck_3176_;
goto v_resetjp_3170_;
}
else
{
lean_inc(v_importedEntries_3169_);
lean_dec(v_ps_3122_);
v___x_3171_ = lean_box(0);
v_isShared_3172_ = v_isSharedCheck_3176_;
goto v_resetjp_3170_;
}
v_resetjp_3170_:
{
lean_object* v___x_3174_; 
if (v_isShared_3172_ == 0)
{
v___x_3174_ = v___x_3171_;
goto v_reusejp_3173_;
}
else
{
lean_object* v_reuseFailAlloc_3175_; 
v_reuseFailAlloc_3175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3175_, 0, v_importedEntries_3169_);
lean_ctor_set(v_reuseFailAlloc_3175_, 1, v_state_3123_);
v___x_3174_ = v_reuseFailAlloc_3175_;
goto v_reusejp_3173_;
}
v_reusejp_3173_:
{
return v___x_3174_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0___boxed(lean_object* v_f_3178_, lean_object* v_descr_3179_, lean_object* v_ps_3180_){
_start:
{
lean_object* v_res_3181_; 
v_res_3181_ = l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0(v_f_3178_, v_descr_3179_, v_ps_3180_);
lean_dec_ref(v_descr_3179_);
return v_res_3181_;
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg(lean_object* v_ext_3182_, lean_object* v_env_3183_, lean_object* v_f_3184_){
_start:
{
lean_object* v_ext_3185_; lean_object* v_toEnvExtension_3186_; lean_object* v_descr_3187_; lean_object* v_asyncMode_3188_; uint8_t v_logWrites_3189_; lean_object* v___f_3190_; lean_object* v___x_3191_; uint8_t v___x_3192_; 
v_ext_3185_ = lean_ctor_get(v_ext_3182_, 1);
v_toEnvExtension_3186_ = lean_ctor_get(v_ext_3185_, 0);
lean_inc_ref(v_toEnvExtension_3186_);
v_descr_3187_ = lean_ctor_get(v_ext_3182_, 0);
lean_inc_ref(v_descr_3187_);
lean_dec_ref(v_ext_3182_);
v_asyncMode_3188_ = lean_ctor_get(v_toEnvExtension_3186_, 2);
lean_inc(v_asyncMode_3188_);
v_logWrites_3189_ = lean_ctor_get_uint8(v_toEnvExtension_3186_, sizeof(void*)*6);
v___f_3190_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_modifyState___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3190_, 0, v_f_3184_);
lean_closure_set(v___f_3190_, 1, v_descr_3187_);
v___x_3191_ = lean_box(0);
v___x_3192_ = 1;
if (v_logWrites_3189_ == 0)
{
lean_object* v___x_3193_; 
v___x_3193_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3186_, v_env_3183_, v___f_3190_, v_asyncMode_3188_, v___x_3191_, v___x_3192_);
lean_dec(v_asyncMode_3188_);
return v___x_3193_;
}
else
{
lean_object* v___x_3194_; lean_object* v___x_3195_; 
lean_inc_ref(v_toEnvExtension_3186_);
v___x_3194_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3186_, v_env_3183_);
lean_dec_ref(v_env_3183_);
v___x_3195_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3186_, v___x_3194_, v___f_3190_, v_asyncMode_3188_, v___x_3191_, v___x_3192_);
lean_dec(v_asyncMode_3188_);
return v___x_3195_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_modifyState(lean_object* v_00_u03b1_3196_, lean_object* v_00_u03b2_3197_, lean_object* v_00_u03c3_3198_, lean_object* v_ext_3199_, lean_object* v_env_3200_, lean_object* v_f_3201_){
_start:
{
lean_object* v___x_3202_; 
v___x_3202_ = l_Lean_ScopedEnvExtension_modifyState___redArg(v_ext_3199_, v_env_3200_, v_f_3201_);
return v___x_3202_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__0(lean_object* v_toPure_3203_, lean_object* v_____s_3204_){
_start:
{
lean_object* v___x_3205_; lean_object* v___x_3206_; 
v___x_3205_ = lean_box(0);
v___x_3206_ = lean_apply_2(v_toPure_3203_, lean_box(0), v___x_3205_);
return v___x_3206_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__1(lean_object* v___x_3207_, lean_object* v_toPure_3208_, lean_object* v_r_3209_){
_start:
{
lean_object* v___x_3210_; lean_object* v___x_3211_; 
v___x_3210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3210_, 0, v___x_3207_);
v___x_3211_ = lean_apply_2(v_toPure_3208_, lean_box(0), v___x_3210_);
return v___x_3211_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__2(lean_object* v_inst_3212_, lean_object* v_toBind_3213_, lean_object* v___f_3214_, lean_object* v_a_3215_, lean_object* v_x_3216_, lean_object* v___y_3217_){
_start:
{
lean_object* v_modifyEnv_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; 
v_modifyEnv_3218_ = lean_ctor_get(v_inst_3212_, 1);
lean_inc(v_modifyEnv_3218_);
lean_dec_ref(v_inst_3212_);
v___x_3219_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_pushScope), 5, 4);
lean_closure_set(v___x_3219_, 0, lean_box(0));
lean_closure_set(v___x_3219_, 1, lean_box(0));
lean_closure_set(v___x_3219_, 2, lean_box(0));
lean_closure_set(v___x_3219_, 3, v_a_3215_);
v___x_3220_ = lean_apply_1(v_modifyEnv_3218_, v___x_3219_);
v___x_3221_ = lean_apply_4(v_toBind_3213_, lean_box(0), lean_box(0), v___x_3220_, v___f_3214_);
return v___x_3221_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg___lam__3(lean_object* v_toPure_3222_, lean_object* v_inst_3223_, lean_object* v_toBind_3224_, lean_object* v_inst_3225_, lean_object* v___f_3226_, lean_object* v_____do__lift_3227_){
_start:
{
lean_object* v___x_3228_; lean_object* v___f_3229_; lean_object* v___f_3230_; size_t v_sz_3231_; size_t v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; 
v___x_3228_ = lean_box(0);
v___f_3229_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3229_, 0, v___x_3228_);
lean_closure_set(v___f_3229_, 1, v_toPure_3222_);
lean_inc(v_toBind_3224_);
v___f_3230_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__2), 6, 3);
lean_closure_set(v___f_3230_, 0, v_inst_3223_);
lean_closure_set(v___f_3230_, 1, v_toBind_3224_);
lean_closure_set(v___f_3230_, 2, v___f_3229_);
v_sz_3231_ = lean_array_size(v_____do__lift_3227_);
v___x_3232_ = ((size_t)0ULL);
v___x_3233_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3225_, v_____do__lift_3227_, v___f_3230_, v_sz_3231_, v___x_3232_, v___x_3228_);
v___x_3234_ = lean_apply_4(v_toBind_3224_, lean_box(0), lean_box(0), v___x_3233_, v___f_3226_);
return v___x_3234_;
}
}
static lean_object* _init_l_Lean_pushScope___redArg___closed__0(void){
_start:
{
lean_object* v___x_3235_; lean_object* v___x_3236_; 
v___x_3235_ = l_Lean_scopedEnvExtensionsRef;
v___x_3236_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3236_, 0, lean_box(0));
lean_closure_set(v___x_3236_, 1, lean_box(0));
lean_closure_set(v___x_3236_, 2, v___x_3235_);
return v___x_3236_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope___redArg(lean_object* v_inst_3237_, lean_object* v_inst_3238_, lean_object* v_inst_3239_){
_start:
{
lean_object* v_toApplicative_3240_; lean_object* v_toBind_3241_; lean_object* v_toPure_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___f_3245_; lean_object* v___f_3246_; lean_object* v___x_3247_; 
v_toApplicative_3240_ = lean_ctor_get(v_inst_3237_, 0);
v_toBind_3241_ = lean_ctor_get(v_inst_3237_, 1);
lean_inc_n(v_toBind_3241_, 2);
v_toPure_3242_ = lean_ctor_get(v_toApplicative_3240_, 1);
lean_inc_n(v_toPure_3242_, 2);
v___x_3243_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3244_ = lean_apply_2(v_inst_3239_, lean_box(0), v___x_3243_);
v___f_3245_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3245_, 0, v_toPure_3242_);
v___f_3246_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__3), 6, 5);
lean_closure_set(v___f_3246_, 0, v_toPure_3242_);
lean_closure_set(v___f_3246_, 1, v_inst_3238_);
lean_closure_set(v___f_3246_, 2, v_toBind_3241_);
lean_closure_set(v___f_3246_, 3, v_inst_3237_);
lean_closure_set(v___f_3246_, 4, v___f_3245_);
v___x_3247_ = lean_apply_4(v_toBind_3241_, lean_box(0), lean_box(0), v___x_3244_, v___f_3246_);
return v___x_3247_;
}
}
LEAN_EXPORT lean_object* l_Lean_pushScope(lean_object* v_m_3248_, lean_object* v_inst_3249_, lean_object* v_inst_3250_, lean_object* v_inst_3251_){
_start:
{
lean_object* v___x_3252_; 
v___x_3252_ = l_Lean_pushScope___redArg(v_inst_3249_, v_inst_3250_, v_inst_3251_);
return v___x_3252_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope___redArg___lam__2(lean_object* v_inst_3253_, lean_object* v_toBind_3254_, lean_object* v___f_3255_, lean_object* v_a_3256_, lean_object* v_x_3257_, lean_object* v___y_3258_){
_start:
{
lean_object* v_modifyEnv_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; 
v_modifyEnv_3259_ = lean_ctor_get(v_inst_3253_, 1);
lean_inc(v_modifyEnv_3259_);
lean_dec_ref(v_inst_3253_);
v___x_3260_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_popScope), 5, 4);
lean_closure_set(v___x_3260_, 0, lean_box(0));
lean_closure_set(v___x_3260_, 1, lean_box(0));
lean_closure_set(v___x_3260_, 2, lean_box(0));
lean_closure_set(v___x_3260_, 3, v_a_3256_);
v___x_3261_ = lean_apply_1(v_modifyEnv_3259_, v___x_3260_);
v___x_3262_ = lean_apply_4(v_toBind_3254_, lean_box(0), lean_box(0), v___x_3261_, v___f_3255_);
return v___x_3262_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope___redArg___lam__0(lean_object* v_toPure_3263_, lean_object* v_inst_3264_, lean_object* v_toBind_3265_, lean_object* v_inst_3266_, lean_object* v___f_3267_, lean_object* v_____do__lift_3268_){
_start:
{
lean_object* v___x_3269_; lean_object* v___f_3270_; lean_object* v___f_3271_; size_t v_sz_3272_; size_t v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; 
v___x_3269_ = lean_box(0);
v___f_3270_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3270_, 0, v___x_3269_);
lean_closure_set(v___f_3270_, 1, v_toPure_3263_);
lean_inc(v_toBind_3265_);
v___f_3271_ = lean_alloc_closure((void*)(l_Lean_popScope___redArg___lam__2), 6, 3);
lean_closure_set(v___f_3271_, 0, v_inst_3264_);
lean_closure_set(v___f_3271_, 1, v_toBind_3265_);
lean_closure_set(v___f_3271_, 2, v___f_3270_);
v_sz_3272_ = lean_array_size(v_____do__lift_3268_);
v___x_3273_ = ((size_t)0ULL);
v___x_3274_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3266_, v_____do__lift_3268_, v___f_3271_, v_sz_3272_, v___x_3273_, v___x_3269_);
v___x_3275_ = lean_apply_4(v_toBind_3265_, lean_box(0), lean_box(0), v___x_3274_, v___f_3267_);
return v___x_3275_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope___redArg(lean_object* v_inst_3276_, lean_object* v_inst_3277_, lean_object* v_inst_3278_){
_start:
{
lean_object* v_toApplicative_3279_; lean_object* v_toBind_3280_; lean_object* v_toPure_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___f_3284_; lean_object* v___f_3285_; lean_object* v___x_3286_; 
v_toApplicative_3279_ = lean_ctor_get(v_inst_3276_, 0);
v_toBind_3280_ = lean_ctor_get(v_inst_3276_, 1);
lean_inc_n(v_toBind_3280_, 2);
v_toPure_3281_ = lean_ctor_get(v_toApplicative_3279_, 1);
lean_inc_n(v_toPure_3281_, 2);
v___x_3282_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3283_ = lean_apply_2(v_inst_3278_, lean_box(0), v___x_3282_);
v___f_3284_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3284_, 0, v_toPure_3281_);
v___f_3285_ = lean_alloc_closure((void*)(l_Lean_popScope___redArg___lam__0), 6, 5);
lean_closure_set(v___f_3285_, 0, v_toPure_3281_);
lean_closure_set(v___f_3285_, 1, v_inst_3277_);
lean_closure_set(v___f_3285_, 2, v_toBind_3280_);
lean_closure_set(v___f_3285_, 3, v_inst_3276_);
lean_closure_set(v___f_3285_, 4, v___f_3284_);
v___x_3286_ = lean_apply_4(v_toBind_3280_, lean_box(0), lean_box(0), v___x_3283_, v___f_3285_);
return v___x_3286_;
}
}
LEAN_EXPORT lean_object* l_Lean_popScope(lean_object* v_m_3287_, lean_object* v_inst_3288_, lean_object* v_inst_3289_, lean_object* v_inst_3290_){
_start:
{
lean_object* v___x_3291_; 
v___x_3291_ = l_Lean_popScope___redArg(v_inst_3288_, v_inst_3289_, v_inst_3290_);
return v___x_3291_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__2(lean_object* v_a_3292_, lean_object* v_depth_3293_, lean_object* v_x_3294_){
_start:
{
lean_object* v___x_3295_; 
v___x_3295_ = l_Lean_ScopedEnvExtension_setDelimitsLocal___redArg(v_a_3292_, v_x_3294_, v_depth_3293_);
return v___x_3295_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__0(lean_object* v_inst_3296_, lean_object* v_depth_3297_, lean_object* v_toBind_3298_, lean_object* v___f_3299_, lean_object* v_a_3300_, lean_object* v_x_3301_, lean_object* v___y_3302_){
_start:
{
lean_object* v_modifyEnv_3303_; lean_object* v___f_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; 
v_modifyEnv_3303_ = lean_ctor_get(v_inst_3296_, 1);
lean_inc(v_modifyEnv_3303_);
lean_dec_ref(v_inst_3296_);
v___f_3304_ = lean_alloc_closure((void*)(l_Lean_setDelimitsLocal___redArg___lam__2), 3, 2);
lean_closure_set(v___f_3304_, 0, v_a_3300_);
lean_closure_set(v___f_3304_, 1, v_depth_3297_);
v___x_3305_ = lean_apply_1(v_modifyEnv_3303_, v___f_3304_);
v___x_3306_ = lean_apply_4(v_toBind_3298_, lean_box(0), lean_box(0), v___x_3305_, v___f_3299_);
return v___x_3306_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg___lam__1(lean_object* v_toPure_3307_, lean_object* v_inst_3308_, lean_object* v_depth_3309_, lean_object* v_toBind_3310_, lean_object* v_inst_3311_, lean_object* v___f_3312_, lean_object* v_____do__lift_3313_){
_start:
{
lean_object* v___x_3314_; lean_object* v___f_3315_; lean_object* v___f_3316_; size_t v_sz_3317_; size_t v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; 
v___x_3314_ = lean_box(0);
v___f_3315_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3315_, 0, v___x_3314_);
lean_closure_set(v___f_3315_, 1, v_toPure_3307_);
lean_inc(v_toBind_3310_);
v___f_3316_ = lean_alloc_closure((void*)(l_Lean_setDelimitsLocal___redArg___lam__0), 7, 4);
lean_closure_set(v___f_3316_, 0, v_inst_3308_);
lean_closure_set(v___f_3316_, 1, v_depth_3309_);
lean_closure_set(v___f_3316_, 2, v_toBind_3310_);
lean_closure_set(v___f_3316_, 3, v___f_3315_);
v_sz_3317_ = lean_array_size(v_____do__lift_3313_);
v___x_3318_ = ((size_t)0ULL);
v___x_3319_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3311_, v_____do__lift_3313_, v___f_3316_, v_sz_3317_, v___x_3318_, v___x_3314_);
v___x_3320_ = lean_apply_4(v_toBind_3310_, lean_box(0), lean_box(0), v___x_3319_, v___f_3312_);
return v___x_3320_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal___redArg(lean_object* v_inst_3321_, lean_object* v_inst_3322_, lean_object* v_inst_3323_, lean_object* v_depth_3324_){
_start:
{
lean_object* v_toApplicative_3325_; lean_object* v_toBind_3326_; lean_object* v_toPure_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___f_3330_; lean_object* v___f_3331_; lean_object* v___x_3332_; 
v_toApplicative_3325_ = lean_ctor_get(v_inst_3321_, 0);
v_toBind_3326_ = lean_ctor_get(v_inst_3321_, 1);
lean_inc_n(v_toBind_3326_, 2);
v_toPure_3327_ = lean_ctor_get(v_toApplicative_3325_, 1);
lean_inc_n(v_toPure_3327_, 2);
v___x_3328_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3329_ = lean_apply_2(v_inst_3323_, lean_box(0), v___x_3328_);
v___f_3330_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3330_, 0, v_toPure_3327_);
v___f_3331_ = lean_alloc_closure((void*)(l_Lean_setDelimitsLocal___redArg___lam__1), 7, 6);
lean_closure_set(v___f_3331_, 0, v_toPure_3327_);
lean_closure_set(v___f_3331_, 1, v_inst_3322_);
lean_closure_set(v___f_3331_, 2, v_depth_3324_);
lean_closure_set(v___f_3331_, 3, v_toBind_3326_);
lean_closure_set(v___f_3331_, 4, v_inst_3321_);
lean_closure_set(v___f_3331_, 5, v___f_3330_);
v___x_3332_ = lean_apply_4(v_toBind_3326_, lean_box(0), lean_box(0), v___x_3329_, v___f_3331_);
return v___x_3332_;
}
}
LEAN_EXPORT lean_object* l_Lean_setDelimitsLocal(lean_object* v_m_3333_, lean_object* v_inst_3334_, lean_object* v_inst_3335_, lean_object* v_inst_3336_, lean_object* v_depth_3337_){
_start:
{
lean_object* v___x_3338_; 
v___x_3338_ = l_Lean_setDelimitsLocal___redArg(v_inst_3334_, v_inst_3335_, v_inst_3336_, v_depth_3337_);
return v___x_3338_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__2(lean_object* v_a_3339_, lean_object* v_namespaceName_3340_, lean_object* v_x_3341_){
_start:
{
lean_object* v___x_3342_; 
v___x_3342_ = l_Lean_ScopedEnvExtension_activateScoped___redArg(v_a_3339_, v_x_3341_, v_namespaceName_3340_);
return v___x_3342_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__0(lean_object* v_inst_3343_, lean_object* v_namespaceName_3344_, lean_object* v_toBind_3345_, lean_object* v___f_3346_, lean_object* v_a_3347_, lean_object* v_x_3348_, lean_object* v___y_3349_){
_start:
{
lean_object* v_modifyEnv_3350_; lean_object* v___f_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; 
v_modifyEnv_3350_ = lean_ctor_get(v_inst_3343_, 1);
lean_inc(v_modifyEnv_3350_);
lean_dec_ref(v_inst_3343_);
v___f_3351_ = lean_alloc_closure((void*)(l_Lean_activateScoped___redArg___lam__2), 3, 2);
lean_closure_set(v___f_3351_, 0, v_a_3347_);
lean_closure_set(v___f_3351_, 1, v_namespaceName_3344_);
v___x_3352_ = lean_apply_1(v_modifyEnv_3350_, v___f_3351_);
v___x_3353_ = lean_apply_4(v_toBind_3345_, lean_box(0), lean_box(0), v___x_3352_, v___f_3346_);
return v___x_3353_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg___lam__1(lean_object* v_toPure_3354_, lean_object* v_inst_3355_, lean_object* v_namespaceName_3356_, lean_object* v_toBind_3357_, lean_object* v_inst_3358_, lean_object* v___f_3359_, lean_object* v_____do__lift_3360_){
_start:
{
lean_object* v___x_3361_; lean_object* v___f_3362_; lean_object* v___f_3363_; size_t v_sz_3364_; size_t v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; 
v___x_3361_ = lean_box(0);
v___f_3362_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3362_, 0, v___x_3361_);
lean_closure_set(v___f_3362_, 1, v_toPure_3354_);
lean_inc(v_toBind_3357_);
v___f_3363_ = lean_alloc_closure((void*)(l_Lean_activateScoped___redArg___lam__0), 7, 4);
lean_closure_set(v___f_3363_, 0, v_inst_3355_);
lean_closure_set(v___f_3363_, 1, v_namespaceName_3356_);
lean_closure_set(v___f_3363_, 2, v_toBind_3357_);
lean_closure_set(v___f_3363_, 3, v___f_3362_);
v_sz_3364_ = lean_array_size(v_____do__lift_3360_);
v___x_3365_ = ((size_t)0ULL);
v___x_3366_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3358_, v_____do__lift_3360_, v___f_3363_, v_sz_3364_, v___x_3365_, v___x_3361_);
v___x_3367_ = lean_apply_4(v_toBind_3357_, lean_box(0), lean_box(0), v___x_3366_, v___f_3359_);
return v___x_3367_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped___redArg(lean_object* v_inst_3368_, lean_object* v_inst_3369_, lean_object* v_inst_3370_, lean_object* v_namespaceName_3371_){
_start:
{
lean_object* v_toApplicative_3372_; lean_object* v_toBind_3373_; lean_object* v_toPure_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___f_3377_; lean_object* v___f_3378_; lean_object* v___x_3379_; 
v_toApplicative_3372_ = lean_ctor_get(v_inst_3368_, 0);
v_toBind_3373_ = lean_ctor_get(v_inst_3368_, 1);
lean_inc_n(v_toBind_3373_, 2);
v_toPure_3374_ = lean_ctor_get(v_toApplicative_3372_, 1);
lean_inc_n(v_toPure_3374_, 2);
v___x_3375_ = lean_obj_once(&l_Lean_pushScope___redArg___closed__0, &l_Lean_pushScope___redArg___closed__0_once, _init_l_Lean_pushScope___redArg___closed__0);
v___x_3376_ = lean_apply_2(v_inst_3370_, lean_box(0), v___x_3375_);
v___f_3377_ = lean_alloc_closure((void*)(l_Lean_pushScope___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3377_, 0, v_toPure_3374_);
v___f_3378_ = lean_alloc_closure((void*)(l_Lean_activateScoped___redArg___lam__1), 7, 6);
lean_closure_set(v___f_3378_, 0, v_toPure_3374_);
lean_closure_set(v___f_3378_, 1, v_inst_3369_);
lean_closure_set(v___f_3378_, 2, v_namespaceName_3371_);
lean_closure_set(v___f_3378_, 3, v_toBind_3373_);
lean_closure_set(v___f_3378_, 4, v_inst_3368_);
lean_closure_set(v___f_3378_, 5, v___f_3377_);
v___x_3379_ = lean_apply_4(v_toBind_3373_, lean_box(0), lean_box(0), v___x_3376_, v___f_3378_);
return v___x_3379_;
}
}
LEAN_EXPORT lean_object* l_Lean_activateScoped(lean_object* v_m_3380_, lean_object* v_inst_3381_, lean_object* v_inst_3382_, lean_object* v_inst_3383_, lean_object* v_namespaceName_3384_){
_start:
{
lean_object* v___x_3385_; 
v___x_3385_ = l_Lean_activateScoped___redArg(v_inst_3381_, v_inst_3382_, v_inst_3383_, v_namespaceName_3384_);
return v___x_3385_;
}
}
static lean_object* _init_l_Lean_SimpleScopedEnvExtension_Descr_name___autoParam(void){
_start:
{
lean_object* v___x_3386_; 
v___x_3386_ = lean_obj_once(&l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28, &l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28_once, _init_l_Lean_ScopedEnvExtension_Descr_name___autoParam___closed__28);
return v___x_3386_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0(lean_object* v___y_3387_){
_start:
{
lean_inc(v___y_3387_);
return v___y_3387_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0___boxed(lean_object* v___y_3388_){
_start:
{
lean_object* v_res_3389_; 
v_res_3389_ = l_Lean_registerSimpleScopedEnvExtension___redArg___lam__0(v___y_3388_);
lean_dec(v___y_3388_);
return v_res_3389_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1(lean_object* v_x_3390_, lean_object* v_a_3391_, lean_object* v___y_3392_){
_start:
{
lean_object* v___x_3394_; 
v___x_3394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3394_, 0, v_a_3391_);
return v___x_3394_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1___boxed(lean_object* v_x_3395_, lean_object* v_a_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_){
_start:
{
lean_object* v_res_3399_; 
v_res_3399_ = l_Lean_registerSimpleScopedEnvExtension___redArg___lam__1(v_x_3395_, v_a_3396_, v___y_3397_);
lean_dec_ref(v___y_3397_);
lean_dec(v_x_3395_);
return v_res_3399_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2(lean_object* v_initial_3400_){
_start:
{
lean_object* v___x_3402_; 
v___x_3402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3402_, 0, v_initial_3400_);
return v___x_3402_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2___boxed(lean_object* v_initial_3403_, lean_object* v___y_3404_){
_start:
{
lean_object* v_res_3405_; 
v_res_3405_ = l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2(v_initial_3403_);
return v_res_3405_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg(lean_object* v_descr_3408_){
_start:
{
lean_object* v_name_3410_; lean_object* v_addEntry_3411_; lean_object* v_addImportedEntry_3412_; lean_object* v_initial_3413_; lean_object* v_finalizeImport_3414_; lean_object* v_exportEntry_x3f_3415_; uint8_t v_trackGen_3416_; uint8_t v_logWrites_3417_; lean_object* v_entryDecl_x3f_3418_; lean_object* v_importGlobals_x3f_3419_; lean_object* v___f_3420_; lean_object* v___f_3421_; lean_object* v___f_3422_; 
v_name_3410_ = lean_ctor_get(v_descr_3408_, 0);
lean_inc(v_name_3410_);
v_addEntry_3411_ = lean_ctor_get(v_descr_3408_, 1);
lean_inc(v_addEntry_3411_);
v_addImportedEntry_3412_ = lean_ctor_get(v_descr_3408_, 2);
lean_inc(v_addImportedEntry_3412_);
v_initial_3413_ = lean_ctor_get(v_descr_3408_, 3);
lean_inc_n(v_initial_3413_, 2);
v_finalizeImport_3414_ = lean_ctor_get(v_descr_3408_, 4);
lean_inc(v_finalizeImport_3414_);
v_exportEntry_x3f_3415_ = lean_ctor_get(v_descr_3408_, 5);
lean_inc_ref(v_exportEntry_x3f_3415_);
v_trackGen_3416_ = lean_ctor_get_uint8(v_descr_3408_, sizeof(void*)*8);
v_logWrites_3417_ = lean_ctor_get_uint8(v_descr_3408_, sizeof(void*)*8 + 1);
v_entryDecl_x3f_3418_ = lean_ctor_get(v_descr_3408_, 6);
lean_inc(v_entryDecl_x3f_3418_);
v_importGlobals_x3f_3419_ = lean_ctor_get(v_descr_3408_, 7);
lean_inc(v_importGlobals_x3f_3419_);
lean_dec_ref(v_descr_3408_);
v___f_3420_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtension___redArg___closed__0));
v___f_3421_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtension___redArg___closed__1));
v___f_3422_ = lean_alloc_closure((void*)(l_Lean_registerSimpleScopedEnvExtension___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_3422_, 0, v_initial_3413_);
if (lean_obj_tag(v_importGlobals_x3f_3419_) == 0)
{
lean_object* v___x_3423_; lean_object* v_coreDescr_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; 
lean_inc_n(v_addImportedEntry_3412_, 2);
lean_inc_ref(v___f_3422_);
v___x_3423_ = lean_alloc_closure((void*)(l_Lean_ScopedEnvExtension_addImportedGlobals___boxed), 9, 6);
lean_closure_set(v___x_3423_, 0, lean_box(0));
lean_closure_set(v___x_3423_, 1, lean_box(0));
lean_closure_set(v___x_3423_, 2, lean_box(0));
lean_closure_set(v___x_3423_, 3, v___f_3422_);
lean_closure_set(v___x_3423_, 4, v___f_3421_);
lean_closure_set(v___x_3423_, 5, v_addImportedEntry_3412_);
lean_inc(v_finalizeImport_3414_);
v_coreDescr_3424_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_coreDescr_3424_, 0, v_name_3410_);
lean_ctor_set(v_coreDescr_3424_, 1, v___f_3422_);
lean_ctor_set(v_coreDescr_3424_, 2, v___f_3421_);
lean_ctor_set(v_coreDescr_3424_, 3, v___f_3420_);
lean_ctor_set(v_coreDescr_3424_, 4, v_addEntry_3411_);
lean_ctor_set(v_coreDescr_3424_, 5, v_addImportedEntry_3412_);
lean_ctor_set(v_coreDescr_3424_, 6, v_finalizeImport_3414_);
lean_ctor_set(v_coreDescr_3424_, 7, v_exportEntry_x3f_3415_);
lean_ctor_set(v_coreDescr_3424_, 8, v_entryDecl_x3f_3418_);
lean_ctor_set(v_coreDescr_3424_, 9, v___x_3423_);
lean_ctor_set_uint8(v_coreDescr_3424_, sizeof(void*)*10, v_trackGen_3416_);
lean_ctor_set_uint8(v_coreDescr_3424_, sizeof(void*)*10 + 1, v_logWrites_3417_);
v___x_3425_ = lean_alloc_closure((void*)(l___private_Lean_ScopedEnvExtension_0__Lean_ScopedEnvExtension_addImportedFnLazy___boxed), 8, 5);
lean_closure_set(v___x_3425_, 0, lean_box(0));
lean_closure_set(v___x_3425_, 1, lean_box(0));
lean_closure_set(v___x_3425_, 2, v_initial_3413_);
lean_closure_set(v___x_3425_, 3, v_addImportedEntry_3412_);
lean_closure_set(v___x_3425_, 4, v_finalizeImport_3414_);
v___x_3426_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerScopedEnvExtensionCoreUnsafe___redArg(v_coreDescr_3424_, v___x_3425_);
return v___x_3426_;
}
else
{
lean_object* v_val_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; 
lean_dec(v_initial_3413_);
v_val_3427_ = lean_ctor_get(v_importGlobals_x3f_3419_, 0);
lean_inc(v_val_3427_);
lean_dec_ref_known(v_importGlobals_x3f_3419_, 1);
v___x_3428_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_3428_, 0, v_name_3410_);
lean_ctor_set(v___x_3428_, 1, v___f_3422_);
lean_ctor_set(v___x_3428_, 2, v___f_3421_);
lean_ctor_set(v___x_3428_, 3, v___f_3420_);
lean_ctor_set(v___x_3428_, 4, v_addEntry_3411_);
lean_ctor_set(v___x_3428_, 5, v_addImportedEntry_3412_);
lean_ctor_set(v___x_3428_, 6, v_finalizeImport_3414_);
lean_ctor_set(v___x_3428_, 7, v_exportEntry_x3f_3415_);
lean_ctor_set(v___x_3428_, 8, v_entryDecl_x3f_3418_);
lean_ctor_set(v___x_3428_, 9, v_val_3427_);
lean_ctor_set_uint8(v___x_3428_, sizeof(void*)*10, v_trackGen_3416_);
lean_ctor_set_uint8(v___x_3428_, sizeof(void*)*10 + 1, v_logWrites_3417_);
v___x_3429_ = l_Lean_registerScopedEnvExtension___redArg(v___x_3428_);
return v___x_3429_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___redArg___boxed(lean_object* v_descr_3430_, lean_object* v_a_3431_){
_start:
{
lean_object* v_res_3432_; 
v_res_3432_ = l_Lean_registerSimpleScopedEnvExtension___redArg(v_descr_3430_);
return v_res_3432_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension(lean_object* v_00_u03b1_3433_, lean_object* v_00_u03c3_3434_, lean_object* v_descr_3435_){
_start:
{
lean_object* v___x_3437_; 
v___x_3437_ = l_Lean_registerSimpleScopedEnvExtension___redArg(v_descr_3435_);
return v___x_3437_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtension___boxed(lean_object* v_00_u03b1_3438_, lean_object* v_00_u03c3_3439_, lean_object* v_descr_3440_, lean_object* v_a_3441_){
_start:
{
lean_object* v_res_3442_; 
v_res_3442_ = l_Lean_registerSimpleScopedEnvExtension(v_00_u03b1_3438_, v_00_u03c3_3439_, v_descr_3440_);
return v_res_3442_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg(lean_object* v_summary_x3f_3443_){
_start:
{
lean_inc(v_summary_x3f_3443_);
return v_summary_x3f_3443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg___boxed(lean_object* v_summary_x3f_3444_){
_start:
{
lean_object* v_res_3445_; 
v_res_3445_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___redArg(v_summary_x3f_3444_);
lean_dec(v_summary_x3f_3444_);
return v_res_3445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1(lean_object* v_00_u03b9_3446_, lean_object* v_summary_x3f_3447_){
_start:
{
lean_inc(v_summary_x3f_3447_);
return v_summary_x3f_3447_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1___boxed(lean_object* v_00_u03b9_3448_, lean_object* v_summary_x3f_3449_){
_start:
{
lean_object* v_res_3450_; 
v_res_3450_ = l___private_Lean_ScopedEnvExtension_0__Lean_registerSimpleScopedEnvExtensionWithSummaries_unsafe__1(v_00_u03b9_3448_, v_summary_x3f_3449_);
lean_dec(v_summary_x3f_3449_);
return v_res_3450_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__0(lean_object* v_s_3451_, lean_object* v_x_3452_){
_start:
{
return v_s_3451_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__1(lean_object* v_x_3453_){
_start:
{
lean_object* v___x_3454_; 
v___x_3454_ = lean_box(0);
return v___x_3454_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2(lean_object* v_x_3457_){
_start:
{
lean_object* v___x_3458_; 
v___x_3458_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0));
return v___x_3458_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0(lean_object* v_summaryName_3462_, lean_object* v_as_3463_, size_t v_sz_3464_, size_t v_i_3465_, lean_object* v_b_3466_){
_start:
{
uint8_t v___x_3467_; 
v___x_3467_ = lean_usize_dec_lt(v_i_3465_, v_sz_3464_);
if (v___x_3467_ == 0)
{
lean_inc_ref(v_b_3466_);
return v_b_3466_;
}
else
{
lean_object* v_a_3468_; lean_object* v_name_3469_; lean_object* v___x_3470_; uint8_t v___x_3471_; 
v_a_3468_ = lean_array_uget_borrowed(v_as_3463_, v_i_3465_);
v_name_3469_ = lean_ctor_get(v_a_3468_, 1);
v___x_3470_ = lean_box(0);
v___x_3471_ = lean_name_eq(v_name_3469_, v_summaryName_3462_);
if (v___x_3471_ == 0)
{
lean_object* v___x_3472_; size_t v___x_3473_; size_t v___x_3474_; 
v___x_3472_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___closed__0));
v___x_3473_ = ((size_t)1ULL);
v___x_3474_ = lean_usize_add(v_i_3465_, v___x_3473_);
v_i_3465_ = v___x_3474_;
v_b_3466_ = v___x_3472_;
goto _start;
}
else
{
lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___x_3478_; 
lean_inc(v_a_3468_);
v___x_3476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3476_, 0, v_a_3468_);
v___x_3477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3477_, 0, v___x_3476_);
v___x_3478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3478_, 0, v___x_3477_);
lean_ctor_set(v___x_3478_, 1, v___x_3470_);
return v___x_3478_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___boxed(lean_object* v_summaryName_3479_, lean_object* v_as_3480_, lean_object* v_sz_3481_, lean_object* v_i_3482_, lean_object* v_b_3483_){
_start:
{
size_t v_sz_boxed_3484_; size_t v_i_boxed_3485_; lean_object* v_res_3486_; 
v_sz_boxed_3484_ = lean_unbox_usize(v_sz_3481_);
lean_dec(v_sz_3481_);
v_i_boxed_3485_ = lean_unbox_usize(v_i_3482_);
lean_dec(v_i_3482_);
v_res_3486_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0(v_summaryName_3479_, v_as_3480_, v_sz_boxed_3484_, v_i_boxed_3485_, v_b_3483_);
lean_dec_ref(v_b_3483_);
lean_dec_ref(v_as_3480_);
lean_dec(v_summaryName_3479_);
return v_res_3486_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_3487_; 
v___x_3487_ = l_Array_instInhabited___redArg();
return v___x_3487_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(lean_object* v___x_3491_, size_t v_sz_3492_, size_t v_i_3493_, lean_object* v_bs_3494_){
_start:
{
uint8_t v___x_3495_; 
v___x_3495_ = lean_usize_dec_lt(v_i_3493_, v_sz_3492_);
if (v___x_3495_ == 0)
{
return v_bs_3494_;
}
else
{
lean_object* v___x_3496_; lean_object* v_v_3497_; lean_object* v___x_3498_; lean_object* v_bs_x27_3499_; lean_object* v___y_3501_; lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; uint8_t v___x_3509_; 
v___x_3496_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__0);
v_v_3497_ = lean_array_uget(v_bs_3494_, v_i_3493_);
v___x_3498_ = lean_unsigned_to_nat(0u);
v_bs_x27_3499_ = lean_array_uset(v_bs_3494_, v_i_3493_, v___x_3498_);
v___x_3506_ = lean_usize_to_nat(v_i_3493_);
v___x_3507_ = lean_array_get_borrowed(v___x_3496_, v___x_3491_, v___x_3506_);
lean_dec(v___x_3506_);
v___x_3508_ = lean_array_get_size(v___x_3507_);
v___x_3509_ = lean_nat_dec_lt(v___x_3498_, v___x_3508_);
if (v___x_3509_ == 0)
{
lean_object* v___x_3510_; uint8_t v___x_3511_; 
v___x_3510_ = lean_array_get_size(v_v_3497_);
v___x_3511_ = lean_nat_dec_eq(v___x_3510_, v___x_3498_);
if (v___x_3511_ == 0)
{
lean_object* v___x_3512_; lean_object* v___x_3513_; 
v___x_3512_ = lean_box(0);
v___x_3513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3513_, 0, v___x_3512_);
lean_ctor_set(v___x_3513_, 1, v_v_3497_);
v___y_3501_ = v___x_3513_;
goto v___jp_3500_;
}
else
{
lean_object* v___x_3514_; 
lean_dec(v_v_3497_);
v___x_3514_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___closed__1));
v___y_3501_ = v___x_3514_;
goto v___jp_3500_;
}
}
else
{
lean_object* v___x_3515_; lean_object* v___x_3516_; lean_object* v___x_3517_; 
v___x_3515_ = lean_array_fget_borrowed(v___x_3507_, v___x_3498_);
lean_inc(v___x_3515_);
v___x_3516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3516_, 0, v___x_3515_);
v___x_3517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3517_, 0, v___x_3516_);
lean_ctor_set(v___x_3517_, 1, v_v_3497_);
v___y_3501_ = v___x_3517_;
goto v___jp_3500_;
}
v___jp_3500_:
{
size_t v___x_3502_; size_t v___x_3503_; lean_object* v___x_3504_; 
v___x_3502_ = ((size_t)1ULL);
v___x_3503_ = lean_usize_add(v_i_3493_, v___x_3502_);
v___x_3504_ = lean_array_uset(v_bs_x27_3499_, v_i_3493_, v___y_3501_);
v_i_3493_ = v___x_3503_;
v_bs_3494_ = v___x_3504_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg___boxed(lean_object* v___x_3518_, lean_object* v_sz_3519_, lean_object* v_i_3520_, lean_object* v_bs_3521_){
_start:
{
size_t v_sz_boxed_3522_; size_t v_i_boxed_3523_; lean_object* v_res_3524_; 
v_sz_boxed_3522_ = lean_unbox_usize(v_sz_3519_);
lean_dec(v_sz_3519_);
v_i_boxed_3523_ = lean_unbox_usize(v_i_3520_);
lean_dec(v_i_3520_);
v_res_3524_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(v___x_3518_, v_sz_boxed_3522_, v_i_boxed_3523_, v_bs_3521_);
lean_dec_ref(v___x_3518_);
return v_res_3524_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3(lean_object* v_summaryName_3527_, lean_object* v___x_3528_, lean_object* v_addImported_3529_, lean_object* v_initial_3530_, lean_object* v_as_3531_, lean_object* v___y_3532_){
_start:
{
lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3545_; size_t v_sz_3546_; size_t v___x_3547_; lean_object* v___x_3548_; lean_object* v_fst_3549_; 
v___x_3534_ = l_Lean_persistentEnvExtensionsRef;
v___x_3535_ = lean_st_ref_get(v___x_3534_);
v___x_3545_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0___closed__0));
v_sz_3546_ = lean_array_size(v___x_3535_);
v___x_3547_ = ((size_t)0ULL);
v___x_3548_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__0(v_summaryName_3527_, v___x_3535_, v_sz_3546_, v___x_3547_, v___x_3545_);
lean_dec(v___x_3535_);
v_fst_3549_ = lean_ctor_get(v___x_3548_, 0);
lean_inc(v_fst_3549_);
lean_dec_ref(v___x_3548_);
if (lean_obj_tag(v_fst_3549_) == 0)
{
lean_dec_ref(v_as_3531_);
lean_dec(v_initial_3530_);
lean_dec_ref(v_addImported_3529_);
goto v___jp_3536_;
}
else
{
lean_object* v_val_3550_; 
v_val_3550_ = lean_ctor_get(v_fst_3549_, 0);
lean_inc(v_val_3550_);
lean_dec_ref_known(v_fst_3549_, 1);
if (lean_obj_tag(v_val_3550_) == 1)
{
lean_object* v_val_3551_; lean_object* v_env_3552_; lean_object* v_toEnvExtension_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; uint8_t v___x_3556_; lean_object* v___x_3557_; lean_object* v_importedEntries_3558_; size_t v_sz_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; 
lean_dec(v_summaryName_3527_);
v_val_3551_ = lean_ctor_get(v_val_3550_, 0);
lean_inc(v_val_3551_);
lean_dec_ref_known(v_val_3550_, 1);
v_env_3552_ = lean_ctor_get(v___y_3532_, 0);
v_toEnvExtension_3553_ = lean_ctor_get(v_val_3551_, 0);
lean_inc_ref(v_toEnvExtension_3553_);
lean_dec(v_val_3551_);
v___x_3554_ = lean_box(1);
v___x_3555_ = lean_box(0);
v___x_3556_ = 0;
v___x_3557_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3528_, v_toEnvExtension_3553_, v_env_3552_, v___x_3554_, v___x_3555_, v___x_3556_);
lean_dec_ref(v_toEnvExtension_3553_);
v_importedEntries_3558_ = lean_ctor_get(v___x_3557_, 0);
lean_inc_ref(v_importedEntries_3558_);
lean_dec(v___x_3557_);
v_sz_3559_ = lean_array_size(v_as_3531_);
v___x_3560_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(v_importedEntries_3558_, v_sz_3559_, v___x_3547_, v_as_3531_);
lean_dec_ref(v_importedEntries_3558_);
lean_inc_ref(v___y_3532_);
v___x_3561_ = lean_apply_4(v_addImported_3529_, v_initial_3530_, v___x_3560_, v___y_3532_, lean_box(0));
return v___x_3561_;
}
else
{
lean_dec(v_val_3550_);
lean_dec_ref(v_as_3531_);
lean_dec(v_initial_3530_);
lean_dec_ref(v_addImported_3529_);
goto v___jp_3536_;
}
}
v___jp_3536_:
{
lean_object* v___x_3537_; uint8_t v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; 
v___x_3537_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__0));
v___x_3538_ = 1;
v___x_3539_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_summaryName_3527_, v___x_3538_);
v___x_3540_ = lean_string_append(v___x_3537_, v___x_3539_);
lean_dec_ref(v___x_3539_);
v___x_3541_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___closed__1));
v___x_3542_ = lean_string_append(v___x_3540_, v___x_3541_);
v___x_3543_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_3543_, 0, v___x_3542_);
v___x_3544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3544_, 0, v___x_3543_);
return v___x_3544_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___boxed(lean_object* v_summaryName_3562_, lean_object* v___x_3563_, lean_object* v_addImported_3564_, lean_object* v_initial_3565_, lean_object* v_as_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_){
_start:
{
lean_object* v_res_3569_; 
v_res_3569_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3(v_summaryName_3562_, v___x_3563_, v_addImported_3564_, v_initial_3565_, v_as_3566_, v___y_3567_);
lean_dec_ref(v___y_3567_);
lean_dec_ref(v___x_3563_);
return v_res_3569_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(lean_object* v_as_3570_, size_t v_i_3571_, size_t v_stop_3572_, lean_object* v_b_3573_){
_start:
{
lean_object* v___y_3575_; uint8_t v___x_3579_; 
v___x_3579_ = lean_usize_dec_eq(v_i_3571_, v_stop_3572_);
if (v___x_3579_ == 0)
{
lean_object* v___x_3580_; 
v___x_3580_ = lean_array_uget_borrowed(v_as_3570_, v_i_3571_);
if (lean_obj_tag(v___x_3580_) == 0)
{
lean_object* v_a_3581_; lean_object* v___x_3582_; 
v_a_3581_ = lean_ctor_get(v___x_3580_, 0);
lean_inc(v_a_3581_);
v___x_3582_ = lean_array_push(v_b_3573_, v_a_3581_);
v___y_3575_ = v___x_3582_;
goto v___jp_3574_;
}
else
{
v___y_3575_ = v_b_3573_;
goto v___jp_3574_;
}
}
else
{
return v_b_3573_;
}
v___jp_3574_:
{
size_t v___x_3576_; size_t v___x_3577_; 
v___x_3576_ = ((size_t)1ULL);
v___x_3577_ = lean_usize_add(v_i_3571_, v___x_3576_);
v_i_3571_ = v___x_3577_;
v_b_3573_ = v___y_3575_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg___boxed(lean_object* v_as_3583_, lean_object* v_i_3584_, lean_object* v_stop_3585_, lean_object* v_b_3586_){
_start:
{
size_t v_i_boxed_3587_; size_t v_stop_boxed_3588_; lean_object* v_res_3589_; 
v_i_boxed_3587_ = lean_unbox_usize(v_i_3584_);
lean_dec(v_i_3584_);
v_stop_boxed_3588_ = lean_unbox_usize(v_stop_3585_);
lean_dec(v_stop_3585_);
v_res_3589_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3583_, v_i_boxed_3587_, v_stop_boxed_3588_, v_b_3586_);
lean_dec_ref(v_as_3583_);
return v_res_3589_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(lean_object* v_as_3590_, lean_object* v_start_3591_, lean_object* v_stop_3592_){
_start:
{
lean_object* v___x_3593_; uint8_t v___x_3594_; 
v___x_3593_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0));
v___x_3594_ = lean_nat_dec_lt(v_start_3591_, v_stop_3592_);
if (v___x_3594_ == 0)
{
return v___x_3593_;
}
else
{
lean_object* v___x_3595_; uint8_t v___x_3596_; 
v___x_3595_ = lean_array_get_size(v_as_3590_);
v___x_3596_ = lean_nat_dec_le(v_stop_3592_, v___x_3595_);
if (v___x_3596_ == 0)
{
uint8_t v___x_3597_; 
v___x_3597_ = lean_nat_dec_lt(v_start_3591_, v___x_3595_);
if (v___x_3597_ == 0)
{
return v___x_3593_;
}
else
{
size_t v___x_3598_; size_t v___x_3599_; lean_object* v___x_3600_; 
v___x_3598_ = lean_usize_of_nat(v_start_3591_);
v___x_3599_ = lean_usize_of_nat(v___x_3595_);
v___x_3600_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3590_, v___x_3598_, v___x_3599_, v___x_3593_);
return v___x_3600_;
}
}
else
{
size_t v___x_3601_; size_t v___x_3602_; lean_object* v___x_3603_; 
v___x_3601_ = lean_usize_of_nat(v_start_3591_);
v___x_3602_ = lean_usize_of_nat(v_stop_3592_);
v___x_3603_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3590_, v___x_3601_, v___x_3602_, v___x_3593_);
return v___x_3603_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg___boxed(lean_object* v_as_3604_, lean_object* v_start_3605_, lean_object* v_stop_3606_){
_start:
{
lean_object* v_res_3607_; 
v_res_3607_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(v_as_3604_, v_start_3605_, v_stop_3606_);
lean_dec(v_stop_3606_);
lean_dec(v_start_3605_);
lean_dec_ref(v_as_3604_);
return v_res_3607_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(lean_object* v_build_3608_, lean_object* v_env_3609_, lean_object* v_es_3610_){
_start:
{
lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; uint8_t v___x_3615_; 
v___x_3611_ = lean_unsigned_to_nat(0u);
v___x_3612_ = lean_array_get_size(v_es_3610_);
v___x_3613_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(v_es_3610_, v___x_3611_, v___x_3612_);
v___x_3614_ = lean_array_get_size(v___x_3613_);
v___x_3615_ = lean_nat_dec_eq(v___x_3614_, v___x_3611_);
if (v___x_3615_ == 0)
{
lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; 
v___x_3616_ = lean_apply_2(v_build_3608_, v_env_3609_, v___x_3613_);
v___x_3617_ = lean_unsigned_to_nat(1u);
v___x_3618_ = lean_mk_empty_array_with_capacity(v___x_3617_);
v___x_3619_ = lean_array_push(v___x_3618_, v___x_3616_);
return v___x_3619_;
}
else
{
lean_object* v___x_3620_; 
lean_dec_ref(v___x_3613_);
lean_dec_ref(v_env_3609_);
lean_dec(v_build_3608_);
v___x_3620_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__2___closed__0));
return v___x_3620_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4___boxed(lean_object* v_build_3621_, lean_object* v_env_3622_, lean_object* v_es_3623_){
_start:
{
lean_object* v_res_3624_; 
v_res_3624_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3621_, v_env_3622_, v_es_3623_);
lean_dec_ref(v_es_3623_);
return v_res_3624_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__5(lean_object* v_a_3625_, lean_object* v___x_3626_, lean_object* v_build_3627_, lean_object* v_env_3628_, lean_object* v_x_3629_){
_start:
{
lean_object* v_ext_3630_; lean_object* v_toEnvExtension_3631_; lean_object* v_descr_3632_; lean_object* v_asyncMode_3633_; lean_object* v___x_3634_; uint8_t v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v_state_3638_; lean_object* v___x_3639_; lean_object* v_exported_3640_; lean_object* v_server_3641_; lean_object* v_private_3642_; lean_object* v___x_3644_; uint8_t v_isShared_3645_; uint8_t v_isSharedCheck_3652_; 
v_ext_3630_ = lean_ctor_get(v_a_3625_, 1);
v_toEnvExtension_3631_ = lean_ctor_get(v_ext_3630_, 0);
lean_inc_ref(v_toEnvExtension_3631_);
v_descr_3632_ = lean_ctor_get(v_a_3625_, 0);
lean_inc_ref(v_descr_3632_);
lean_dec_ref(v_a_3625_);
v_asyncMode_3633_ = lean_ctor_get(v_toEnvExtension_3631_, 2);
lean_inc(v_asyncMode_3633_);
v___x_3634_ = lean_box(0);
v___x_3635_ = 0;
v___x_3636_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3626_);
v___x_3637_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3636_, v_toEnvExtension_3631_, v_env_3628_, v_asyncMode_3633_, v___x_3634_, v___x_3635_);
lean_dec(v_asyncMode_3633_);
lean_dec_ref(v_toEnvExtension_3631_);
lean_dec_ref(v___x_3636_);
v_state_3638_ = lean_ctor_get(v___x_3637_, 1);
lean_inc(v_state_3638_);
lean_dec(v___x_3637_);
lean_inc_ref(v_env_3628_);
v___x_3639_ = l_Lean_ScopedEnvExtension_exportEntriesFn___redArg(v_descr_3632_, v_env_3628_, v_state_3638_);
v_exported_3640_ = lean_ctor_get(v___x_3639_, 0);
v_server_3641_ = lean_ctor_get(v___x_3639_, 1);
v_private_3642_ = lean_ctor_get(v___x_3639_, 2);
v_isSharedCheck_3652_ = !lean_is_exclusive(v___x_3639_);
if (v_isSharedCheck_3652_ == 0)
{
v___x_3644_ = v___x_3639_;
v_isShared_3645_ = v_isSharedCheck_3652_;
goto v_resetjp_3643_;
}
else
{
lean_inc(v_private_3642_);
lean_inc(v_server_3641_);
lean_inc(v_exported_3640_);
lean_dec(v___x_3639_);
v___x_3644_ = lean_box(0);
v_isShared_3645_ = v_isSharedCheck_3652_;
goto v_resetjp_3643_;
}
v_resetjp_3643_:
{
lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; lean_object* v___x_3650_; 
lean_inc_ref_n(v_env_3628_, 2);
lean_inc_n(v_build_3627_, 2);
v___x_3646_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3627_, v_env_3628_, v_exported_3640_);
lean_dec(v_exported_3640_);
v___x_3647_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3627_, v_env_3628_, v_server_3641_);
lean_dec(v_server_3641_);
v___x_3648_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__4(v_build_3627_, v_env_3628_, v_private_3642_);
lean_dec(v_private_3642_);
if (v_isShared_3645_ == 0)
{
lean_ctor_set(v___x_3644_, 2, v___x_3648_);
lean_ctor_set(v___x_3644_, 1, v___x_3647_);
lean_ctor_set(v___x_3644_, 0, v___x_3646_);
v___x_3650_ = v___x_3644_;
goto v_reusejp_3649_;
}
else
{
lean_object* v_reuseFailAlloc_3651_; 
v_reuseFailAlloc_3651_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3651_, 0, v___x_3646_);
lean_ctor_set(v_reuseFailAlloc_3651_, 1, v___x_3647_);
lean_ctor_set(v_reuseFailAlloc_3651_, 2, v___x_3648_);
v___x_3650_ = v_reuseFailAlloc_3651_;
goto v_reusejp_3649_;
}
v_reusejp_3649_:
{
return v___x_3650_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6(lean_object* v___x_3653_){
_start:
{
lean_object* v___x_3655_; 
v___x_3655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3655_, 0, v___x_3653_);
return v___x_3655_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6___boxed(lean_object* v___x_3656_, lean_object* v___y_3657_){
_start:
{
lean_object* v_res_3658_; 
v_res_3658_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__6(v___x_3656_);
return v_res_3658_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7(lean_object* v___x_3659_, lean_object* v_x_3660_, lean_object* v___y_3661_){
_start:
{
lean_object* v___x_3663_; 
v___x_3663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3663_, 0, v___x_3659_);
return v___x_3663_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7___boxed(lean_object* v___x_3664_, lean_object* v_x_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_){
_start:
{
lean_object* v_res_3668_; 
v_res_3668_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__7(v___x_3664_, v_x_3665_, v___y_3666_);
lean_dec_ref(v___y_3666_);
lean_dec_ref(v_x_3665_);
return v_res_3668_;
}
}
static lean_object* _init_l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3(void){
_start:
{
lean_object* v___x_3672_; lean_object* v___x_3673_; 
v___x_3672_ = l_Lean_instInhabitedEnvExtensionState;
v___x_3673_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3672_);
return v___x_3673_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(lean_object* v_descr_3681_, lean_object* v_build_3682_, lean_object* v_addImported_3683_){
_start:
{
lean_object* v_name_3685_; lean_object* v_addEntry_3686_; lean_object* v_addImportedEntry_3687_; lean_object* v_initial_3688_; lean_object* v_finalizeImport_3689_; lean_object* v_exportEntry_x3f_3690_; uint8_t v_trackGen_3691_; uint8_t v_logWrites_3692_; lean_object* v_entryDecl_x3f_3693_; lean_object* v___x_3695_; uint8_t v_isShared_3696_; uint8_t v_isSharedCheck_3736_; 
v_name_3685_ = lean_ctor_get(v_descr_3681_, 0);
v_addEntry_3686_ = lean_ctor_get(v_descr_3681_, 1);
v_addImportedEntry_3687_ = lean_ctor_get(v_descr_3681_, 2);
v_initial_3688_ = lean_ctor_get(v_descr_3681_, 3);
v_finalizeImport_3689_ = lean_ctor_get(v_descr_3681_, 4);
v_exportEntry_x3f_3690_ = lean_ctor_get(v_descr_3681_, 5);
v_trackGen_3691_ = lean_ctor_get_uint8(v_descr_3681_, sizeof(void*)*8);
v_logWrites_3692_ = lean_ctor_get_uint8(v_descr_3681_, sizeof(void*)*8 + 1);
v_entryDecl_x3f_3693_ = lean_ctor_get(v_descr_3681_, 6);
v_isSharedCheck_3736_ = !lean_is_exclusive(v_descr_3681_);
if (v_isSharedCheck_3736_ == 0)
{
lean_object* v_unused_3737_; 
v_unused_3737_ = lean_ctor_get(v_descr_3681_, 7);
lean_dec(v_unused_3737_);
v___x_3695_ = v_descr_3681_;
v_isShared_3696_ = v_isSharedCheck_3736_;
goto v_resetjp_3694_;
}
else
{
lean_inc(v_entryDecl_x3f_3693_);
lean_inc(v_exportEntry_x3f_3690_);
lean_inc(v_finalizeImport_3689_);
lean_inc(v_initial_3688_);
lean_inc(v_addImportedEntry_3687_);
lean_inc(v_addEntry_3686_);
lean_inc(v_name_3685_);
lean_dec(v_descr_3681_);
v___x_3695_ = lean_box(0);
v_isShared_3696_ = v_isSharedCheck_3736_;
goto v_resetjp_3694_;
}
v_resetjp_3694_:
{
lean_object* v___f_3697_; lean_object* v___f_3698_; lean_object* v___f_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v_summaryName_3702_; lean_object* v___f_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3707_; 
v___f_3697_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__0));
v___f_3698_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__1));
v___f_3699_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__2));
v___x_3700_ = lean_obj_once(&l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3, &l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3_once, _init_l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__3);
v___x_3701_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__5));
lean_inc(v_name_3685_);
v_summaryName_3702_ = l_Lean_Name_append(v_name_3685_, v___x_3701_);
lean_inc(v_initial_3688_);
lean_inc(v_summaryName_3702_);
v___f_3703_ = lean_alloc_closure((void*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__3___boxed), 7, 4);
lean_closure_set(v___f_3703_, 0, v_summaryName_3702_);
lean_closure_set(v___f_3703_, 1, v___x_3700_);
lean_closure_set(v___f_3703_, 2, v_addImported_3683_);
lean_closure_set(v___f_3703_, 3, v_initial_3688_);
v___x_3704_ = lean_obj_once(&l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0, &l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0_once, _init_l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___closed__0);
v___x_3705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3705_, 0, v___f_3703_);
if (v_isShared_3696_ == 0)
{
lean_ctor_set(v___x_3695_, 7, v___x_3705_);
v___x_3707_ = v___x_3695_;
goto v_reusejp_3706_;
}
else
{
lean_object* v_reuseFailAlloc_3735_; 
v_reuseFailAlloc_3735_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_3735_, 0, v_name_3685_);
lean_ctor_set(v_reuseFailAlloc_3735_, 1, v_addEntry_3686_);
lean_ctor_set(v_reuseFailAlloc_3735_, 2, v_addImportedEntry_3687_);
lean_ctor_set(v_reuseFailAlloc_3735_, 3, v_initial_3688_);
lean_ctor_set(v_reuseFailAlloc_3735_, 4, v_finalizeImport_3689_);
lean_ctor_set(v_reuseFailAlloc_3735_, 5, v_exportEntry_x3f_3690_);
lean_ctor_set(v_reuseFailAlloc_3735_, 6, v_entryDecl_x3f_3693_);
lean_ctor_set(v_reuseFailAlloc_3735_, 7, v___x_3705_);
lean_ctor_set_uint8(v_reuseFailAlloc_3735_, sizeof(void*)*8, v_trackGen_3691_);
lean_ctor_set_uint8(v_reuseFailAlloc_3735_, sizeof(void*)*8 + 1, v_logWrites_3692_);
v___x_3707_ = v_reuseFailAlloc_3735_;
goto v_reusejp_3706_;
}
v_reusejp_3706_:
{
lean_object* v___x_3708_; 
v___x_3708_ = l_Lean_registerSimpleScopedEnvExtension___redArg(v___x_3707_);
if (lean_obj_tag(v___x_3708_) == 0)
{
lean_object* v_a_3709_; lean_object* v___f_3710_; lean_object* v___f_3711_; lean_object* v___f_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; uint8_t v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; 
v_a_3709_ = lean_ctor_get(v___x_3708_, 0);
lean_inc_n(v_a_3709_, 2);
lean_dec_ref_known(v___x_3708_, 1);
v___f_3710_ = lean_alloc_closure((void*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___lam__5), 5, 3);
lean_closure_set(v___f_3710_, 0, v_a_3709_);
lean_closure_set(v___f_3710_, 1, v___x_3704_);
lean_closure_set(v___f_3710_, 2, v_build_3682_);
v___f_3711_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__6));
v___f_3712_ = ((lean_object*)(l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___closed__7));
v___x_3713_ = lean_box(2);
v___x_3714_ = lean_box(0);
v___x_3715_ = 0;
v___x_3716_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_3716_, 0, v_summaryName_3702_);
lean_ctor_set(v___x_3716_, 1, v___f_3711_);
lean_ctor_set(v___x_3716_, 2, v___f_3712_);
lean_ctor_set(v___x_3716_, 3, v___f_3697_);
lean_ctor_set(v___x_3716_, 4, v___f_3710_);
lean_ctor_set(v___x_3716_, 5, v___f_3698_);
lean_ctor_set(v___x_3716_, 6, v___x_3713_);
lean_ctor_set(v___x_3716_, 7, v___x_3714_);
lean_ctor_set_uint8(v___x_3716_, sizeof(void*)*8, v___x_3715_);
lean_ctor_set_uint8(v___x_3716_, sizeof(void*)*8 + 1, v___x_3715_);
v___x_3717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3717_, 0, v___x_3716_);
lean_ctor_set(v___x_3717_, 1, v___f_3699_);
v___x_3718_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_3717_);
if (lean_obj_tag(v___x_3718_) == 0)
{
lean_object* v___x_3720_; uint8_t v_isShared_3721_; uint8_t v_isSharedCheck_3725_; 
v_isSharedCheck_3725_ = !lean_is_exclusive(v___x_3718_);
if (v_isSharedCheck_3725_ == 0)
{
lean_object* v_unused_3726_; 
v_unused_3726_ = lean_ctor_get(v___x_3718_, 0);
lean_dec(v_unused_3726_);
v___x_3720_ = v___x_3718_;
v_isShared_3721_ = v_isSharedCheck_3725_;
goto v_resetjp_3719_;
}
else
{
lean_dec(v___x_3718_);
v___x_3720_ = lean_box(0);
v_isShared_3721_ = v_isSharedCheck_3725_;
goto v_resetjp_3719_;
}
v_resetjp_3719_:
{
lean_object* v___x_3723_; 
if (v_isShared_3721_ == 0)
{
lean_ctor_set(v___x_3720_, 0, v_a_3709_);
v___x_3723_ = v___x_3720_;
goto v_reusejp_3722_;
}
else
{
lean_object* v_reuseFailAlloc_3724_; 
v_reuseFailAlloc_3724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3724_, 0, v_a_3709_);
v___x_3723_ = v_reuseFailAlloc_3724_;
goto v_reusejp_3722_;
}
v_reusejp_3722_:
{
return v___x_3723_;
}
}
}
else
{
lean_object* v_a_3727_; lean_object* v___x_3729_; uint8_t v_isShared_3730_; uint8_t v_isSharedCheck_3734_; 
lean_dec(v_a_3709_);
v_a_3727_ = lean_ctor_get(v___x_3718_, 0);
v_isSharedCheck_3734_ = !lean_is_exclusive(v___x_3718_);
if (v_isSharedCheck_3734_ == 0)
{
v___x_3729_ = v___x_3718_;
v_isShared_3730_ = v_isSharedCheck_3734_;
goto v_resetjp_3728_;
}
else
{
lean_inc(v_a_3727_);
lean_dec(v___x_3718_);
v___x_3729_ = lean_box(0);
v_isShared_3730_ = v_isSharedCheck_3734_;
goto v_resetjp_3728_;
}
v_resetjp_3728_:
{
lean_object* v___x_3732_; 
if (v_isShared_3730_ == 0)
{
v___x_3732_ = v___x_3729_;
goto v_reusejp_3731_;
}
else
{
lean_object* v_reuseFailAlloc_3733_; 
v_reuseFailAlloc_3733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3733_, 0, v_a_3727_);
v___x_3732_ = v_reuseFailAlloc_3733_;
goto v_reusejp_3731_;
}
v_reusejp_3731_:
{
return v___x_3732_;
}
}
}
}
else
{
lean_dec(v_summaryName_3702_);
lean_dec(v_build_3682_);
return v___x_3708_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg___boxed(lean_object* v_descr_3738_, lean_object* v_build_3739_, lean_object* v_addImported_3740_, lean_object* v_a_3741_){
_start:
{
lean_object* v_res_3742_; 
v_res_3742_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(v_descr_3738_, v_build_3739_, v_addImported_3740_);
return v_res_3742_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries(lean_object* v_00_u03b1_3743_, lean_object* v_00_u03c3_3744_, lean_object* v_00_u03b9_3745_, lean_object* v_descr_3746_, lean_object* v_build_3747_, lean_object* v_addImported_3748_){
_start:
{
lean_object* v___x_3750_; 
v___x_3750_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries___redArg(v_descr_3746_, v_build_3747_, v_addImported_3748_);
return v___x_3750_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimpleScopedEnvExtensionWithSummaries___boxed(lean_object* v_00_u03b1_3751_, lean_object* v_00_u03c3_3752_, lean_object* v_00_u03b9_3753_, lean_object* v_descr_3754_, lean_object* v_build_3755_, lean_object* v_addImported_3756_, lean_object* v_a_3757_){
_start:
{
lean_object* v_res_3758_; 
v_res_3758_ = l_Lean_registerSimpleScopedEnvExtensionWithSummaries(v_00_u03b1_3751_, v_00_u03c3_3752_, v_00_u03b9_3753_, v_descr_3754_, v_build_3755_, v_addImported_3756_);
return v_res_3758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1(lean_object* v_00_u03b1_3759_, lean_object* v_00_u03b9_3760_, lean_object* v___x_3761_, lean_object* v_as_3762_, size_t v_sz_3763_, size_t v_i_3764_, lean_object* v_bs_3765_){
_start:
{
lean_object* v___x_3766_; 
v___x_3766_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___redArg(v___x_3761_, v_sz_3763_, v_i_3764_, v_bs_3765_);
return v___x_3766_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1___boxed(lean_object* v_00_u03b1_3767_, lean_object* v_00_u03b9_3768_, lean_object* v___x_3769_, lean_object* v_as_3770_, lean_object* v_sz_3771_, lean_object* v_i_3772_, lean_object* v_bs_3773_){
_start:
{
size_t v_sz_boxed_3774_; size_t v_i_boxed_3775_; lean_object* v_res_3776_; 
v_sz_boxed_3774_ = lean_unbox_usize(v_sz_3771_);
lean_dec(v_sz_3771_);
v_i_boxed_3775_ = lean_unbox_usize(v_i_3772_);
lean_dec(v_i_3772_);
v_res_3776_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__1(v_00_u03b1_3767_, v_00_u03b9_3768_, v___x_3769_, v_as_3770_, v_sz_boxed_3774_, v_i_boxed_3775_, v_bs_3773_);
lean_dec_ref(v_as_3770_);
lean_dec_ref(v___x_3769_);
return v_res_3776_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2(lean_object* v_00_u03b1_3777_, lean_object* v_as_3778_, lean_object* v_start_3779_, lean_object* v_stop_3780_){
_start:
{
lean_object* v___x_3781_; 
v___x_3781_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___redArg(v_as_3778_, v_start_3779_, v_stop_3780_);
return v___x_3781_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2___boxed(lean_object* v_00_u03b1_3782_, lean_object* v_as_3783_, lean_object* v_start_3784_, lean_object* v_stop_3785_){
_start:
{
lean_object* v_res_3786_; 
v_res_3786_ = l_Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2(v_00_u03b1_3782_, v_as_3783_, v_start_3784_, v_stop_3785_);
lean_dec(v_stop_3785_);
lean_dec(v_start_3784_);
lean_dec_ref(v_as_3783_);
return v_res_3786_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2(lean_object* v_00_u03b1_3787_, lean_object* v_as_3788_, size_t v_i_3789_, size_t v_stop_3790_, lean_object* v_b_3791_){
_start:
{
lean_object* v___x_3792_; 
v___x_3792_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___redArg(v_as_3788_, v_i_3789_, v_stop_3790_, v_b_3791_);
return v___x_3792_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2___boxed(lean_object* v_00_u03b1_3793_, lean_object* v_as_3794_, lean_object* v_i_3795_, lean_object* v_stop_3796_, lean_object* v_b_3797_){
_start:
{
size_t v_i_boxed_3798_; size_t v_stop_boxed_3799_; lean_object* v_res_3800_; 
v_i_boxed_3798_ = lean_unbox_usize(v_i_3795_);
lean_dec(v_i_3795_);
v_stop_boxed_3799_ = lean_unbox_usize(v_stop_3796_);
lean_dec(v_stop_3796_);
v_res_3800_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerSimpleScopedEnvExtensionWithSummaries_spec__2_spec__2(v_00_u03b1_3793_, v_as_3794_, v_i_boxed_3798_, v_stop_boxed_3799_, v_b_3797_);
lean_dec_ref(v_as_3794_);
return v_res_3800_;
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
