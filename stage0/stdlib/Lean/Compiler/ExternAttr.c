// Lean compiler output
// Module: Lean.Compiler.ExternAttr
// Imports: public import Lean.ProjFns public import Lean.Attributes import Init.Data.String.Lemmas.Order import Init.Data.String.OrderInstances import Init.Data.Order.Lemmas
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
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Syntax_isNone(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_isStrLit_x3f(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Syntax_getId(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_List_intersperseTR___redArg(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_List_getD___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_string_hash(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Environment_isProjectionFn(lean_object*, lean_object*);
uint8_t l_Lean_Environment_isConstructor(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_asyncPrefix_x3f(lean_object*);
lean_object* l_Lean_compileDecls(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_registerParametricAttribute___redArg(lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_adhoc_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_adhoc_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_inline_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_inline_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_standard_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_standard_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_opaque_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_opaque_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instBEqExternEntry_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqExternEntry_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqExternEntry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqExternEntry_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqExternEntry___closed__0 = (const lean_object*)&l_Lean_instBEqExternEntry___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqExternEntry = (const lean_object*)&l_Lean_instBEqExternEntry___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_instHashableExternEntry_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instHashableExternEntry_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableExternEntry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableExternEntry_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableExternEntry___closed__0 = (const lean_object*)&l_Lean_instHashableExternEntry___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableExternEntry = (const lean_object*)&l_Lean_instHashableExternEntry___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedExternAttrData_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedExternAttrData;
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_instBEqExternAttrData_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_instBEqExternAttrData_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instBEqExternAttrData_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqExternAttrData_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqExternAttrData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqExternAttrData_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqExternAttrData___closed__0 = (const lean_object*)&l_Lean_instBEqExternAttrData___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqExternAttrData = (const lean_object*)&l_Lean_instBEqExternAttrData___closed__0_value;
LEAN_EXPORT uint64_t l_List_foldl___at___00Lean_instHashableExternAttrData_hash_spec__0(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_instHashableExternAttrData_hash_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_instHashableExternAttrData_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instHashableExternAttrData_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableExternAttrData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableExternAttrData_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableExternAttrData___closed__0 = (const lean_object*)&l_Lean_instHashableExternAttrData___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableExternAttrData = (const lean_object*)&l_Lean_instHashableExternAttrData___closed__0_value;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__5;
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "string literal expected"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "all"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(135, 186, 94, 176, 136, 38, 52, 11)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__3_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___closed__0 = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__3_value)}};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___closed__1 = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___closed__1_value;
static const lean_ctor_object l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___closed__2 = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_ExternAttr_0__Lean_canApplyExternAfterDeclaration(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_canApplyExternAfterDeclaration___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "The `[extern]` attribute must be attached to the declaration of `"};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__4_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "Cannot apply `[extern]` during asynchronous elaboration of `"};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__4_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__4_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__5_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__5_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "externAttr"};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 152, 26, 79, 119, 188, 216, 230)}};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "extern"};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(146, 128, 231, 207, 24, 58, 115, 13)}};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "builtin and foreign functions"};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(2, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__11_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__11_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__11_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_externAttr;
LEAN_EXPORT lean_object* l_Lean_getExternAttrData_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExternAttrData_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_parseOptNum(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_parseOptNum___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_expandExternPatternAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_expandExternPatternAux___closed__0 = (const lean_object*)&l_Lean_expandExternPatternAux___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_expandExternPatternAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_expandExternPatternAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_expandExternPattern(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_expandExternPattern___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkSimpleFnCall_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkSimpleFnCall_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkSimpleFnCall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_mkSimpleFnCall___closed__0 = (const lean_object*)&l_Lean_mkSimpleFnCall___closed__0_value;
static const lean_string_object l_Lean_mkSimpleFnCall___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_mkSimpleFnCall___closed__1 = (const lean_object*)&l_Lean_mkSimpleFnCall___closed__1_value;
static const lean_string_object l_Lean_mkSimpleFnCall___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_mkSimpleFnCall___closed__2 = (const lean_object*)&l_Lean_mkSimpleFnCall___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_mkSimpleFnCall(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_backend(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_backend___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_getExternEntryForAux_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_getExternEntryForAux_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExternEntryForAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExternEntryForAux___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExternEntryFor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExternEntryFor___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_isExtern(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isExtern___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_isExternC(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isExternC___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExternNameFor(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExternNameFor___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExternEntry_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_ExternEntry_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
switch(lean_obj_tag(v_t_5_))
{
case 0:
{
lean_object* v_backend_7_; lean_object* v___x_8_; 
v_backend_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_backend_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_backend_7_);
return v___x_8_;
}
case 3:
{
return v_k_6_;
}
default: 
{
lean_object* v_backend_9_; lean_object* v_pattern_10_; lean_object* v___x_11_; 
v_backend_9_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_backend_9_);
v_pattern_10_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_pattern_10_);
lean_dec(v_t_5_);
v___x_11_ = lean_apply_2(v_k_6_, v_backend_9_, v_pattern_10_);
return v___x_11_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_ctorElim(lean_object* v_motive_12_, lean_object* v_ctorIdx_13_, lean_object* v_t_14_, lean_object* v_h_15_, lean_object* v_k_16_){
_start:
{
lean_object* v___x_17_; 
v___x_17_ = l_Lean_ExternEntry_ctorElim___redArg(v_t_14_, v_k_16_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_ctorElim___boxed(lean_object* v_motive_18_, lean_object* v_ctorIdx_19_, lean_object* v_t_20_, lean_object* v_h_21_, lean_object* v_k_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l_Lean_ExternEntry_ctorElim(v_motive_18_, v_ctorIdx_19_, v_t_20_, v_h_21_, v_k_22_);
lean_dec(v_ctorIdx_19_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_adhoc_elim___redArg(lean_object* v_t_24_, lean_object* v_adhoc_25_){
_start:
{
lean_object* v___x_26_; 
v___x_26_ = l_Lean_ExternEntry_ctorElim___redArg(v_t_24_, v_adhoc_25_);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_adhoc_elim(lean_object* v_motive_27_, lean_object* v_t_28_, lean_object* v_h_29_, lean_object* v_adhoc_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_ExternEntry_ctorElim___redArg(v_t_28_, v_adhoc_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_inline_elim___redArg(lean_object* v_t_32_, lean_object* v_inline_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l_Lean_ExternEntry_ctorElim___redArg(v_t_32_, v_inline_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_inline_elim(lean_object* v_motive_35_, lean_object* v_t_36_, lean_object* v_h_37_, lean_object* v_inline_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_ExternEntry_ctorElim___redArg(v_t_36_, v_inline_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_standard_elim___redArg(lean_object* v_t_40_, lean_object* v_standard_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l_Lean_ExternEntry_ctorElim___redArg(v_t_40_, v_standard_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_standard_elim(lean_object* v_motive_43_, lean_object* v_t_44_, lean_object* v_h_45_, lean_object* v_standard_46_){
_start:
{
lean_object* v___x_47_; 
v___x_47_ = l_Lean_ExternEntry_ctorElim___redArg(v_t_44_, v_standard_46_);
return v___x_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_opaque_elim___redArg(lean_object* v_t_48_, lean_object* v_opaque_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l_Lean_ExternEntry_ctorElim___redArg(v_t_48_, v_opaque_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_opaque_elim(lean_object* v_motive_51_, lean_object* v_t_52_, lean_object* v_h_53_, lean_object* v_opaque_54_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = l_Lean_ExternEntry_ctorElim___redArg(v_t_52_, v_opaque_54_);
return v___x_55_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqExternEntry_beq(lean_object* v_x_56_, lean_object* v_x_57_){
_start:
{
lean_object* v_a_59_; lean_object* v_a_60_; lean_object* v_b_61_; lean_object* v_b_62_; 
switch(lean_obj_tag(v_x_56_))
{
case 0:
{
if (lean_obj_tag(v_x_57_) == 0)
{
lean_object* v_backend_65_; lean_object* v_backend_66_; uint8_t v___x_67_; 
v_backend_65_ = lean_ctor_get(v_x_56_, 0);
v_backend_66_ = lean_ctor_get(v_x_57_, 0);
v___x_67_ = lean_name_eq(v_backend_65_, v_backend_66_);
return v___x_67_;
}
else
{
uint8_t v___x_68_; 
v___x_68_ = 0;
return v___x_68_;
}
}
case 1:
{
if (lean_obj_tag(v_x_57_) == 1)
{
lean_object* v_backend_69_; lean_object* v_pattern_70_; lean_object* v_backend_71_; lean_object* v_pattern_72_; 
v_backend_69_ = lean_ctor_get(v_x_56_, 0);
v_pattern_70_ = lean_ctor_get(v_x_56_, 1);
v_backend_71_ = lean_ctor_get(v_x_57_, 0);
v_pattern_72_ = lean_ctor_get(v_x_57_, 1);
v_a_59_ = v_backend_69_;
v_a_60_ = v_pattern_70_;
v_b_61_ = v_backend_71_;
v_b_62_ = v_pattern_72_;
goto v___jp_58_;
}
else
{
uint8_t v___x_73_; 
v___x_73_ = 0;
return v___x_73_;
}
}
case 2:
{
if (lean_obj_tag(v_x_57_) == 2)
{
lean_object* v_backend_74_; lean_object* v_fn_75_; lean_object* v_backend_76_; lean_object* v_fn_77_; 
v_backend_74_ = lean_ctor_get(v_x_56_, 0);
v_fn_75_ = lean_ctor_get(v_x_56_, 1);
v_backend_76_ = lean_ctor_get(v_x_57_, 0);
v_fn_77_ = lean_ctor_get(v_x_57_, 1);
v_a_59_ = v_backend_74_;
v_a_60_ = v_fn_75_;
v_b_61_ = v_backend_76_;
v_b_62_ = v_fn_77_;
goto v___jp_58_;
}
else
{
uint8_t v___x_78_; 
v___x_78_ = 0;
return v___x_78_;
}
}
case 3:
{
if (lean_obj_tag(v_x_57_) == 3)
{
uint8_t v___x_79_; 
v___x_79_ = 1;
return v___x_79_;
}
else
{
uint8_t v___x_80_; 
v___x_80_ = 0;
return v___x_80_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_58_:
{
uint8_t v___x_63_; 
v___x_63_ = lean_name_eq(v_a_59_, v_b_61_);
if (v___x_63_ == 0)
{
return v___x_63_;
}
else
{
uint8_t v___x_64_; 
v___x_64_ = lean_string_dec_eq(v_a_60_, v_b_62_);
return v___x_64_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqExternEntry_beq___boxed(lean_object* v_x_81_, lean_object* v_x_82_){
_start:
{
uint8_t v_res_83_; lean_object* v_r_84_; 
v_res_83_ = l_Lean_instBEqExternEntry_beq(v_x_81_, v_x_82_);
lean_dec(v_x_82_);
lean_dec(v_x_81_);
v_r_84_ = lean_box(v_res_83_);
return v_r_84_;
}
}
LEAN_EXPORT uint64_t l_Lean_instHashableExternEntry_hash(lean_object* v_t_87_){
_start:
{
switch(lean_obj_tag(v_t_87_))
{
case 0:
{
lean_object* v_backend_88_; uint64_t v___x_89_; 
v_backend_88_ = lean_ctor_get(v_t_87_, 0);
v___x_89_ = 0ULL;
if (lean_obj_tag(v_backend_88_) == 0)
{
uint64_t v___x_90_; 
v___x_90_ = 8934034000889494153ULL;
return v___x_90_;
}
else
{
uint64_t v_hash_91_; uint64_t v___x_92_; 
v_hash_91_ = lean_ctor_get_uint64(v_backend_88_, sizeof(void*)*2);
v___x_92_ = lean_uint64_mix_hash(v___x_89_, v_hash_91_);
return v___x_92_;
}
}
case 1:
{
lean_object* v_backend_93_; lean_object* v_pattern_94_; uint64_t v___x_95_; uint64_t v___y_97_; 
v_backend_93_ = lean_ctor_get(v_t_87_, 0);
v_pattern_94_ = lean_ctor_get(v_t_87_, 1);
v___x_95_ = 1ULL;
if (lean_obj_tag(v_backend_93_) == 0)
{
uint64_t v___x_101_; 
v___x_101_ = 1723ULL;
v___y_97_ = v___x_101_;
goto v___jp_96_;
}
else
{
uint64_t v_hash_102_; 
v_hash_102_ = lean_ctor_get_uint64(v_backend_93_, sizeof(void*)*2);
v___y_97_ = v_hash_102_;
goto v___jp_96_;
}
v___jp_96_:
{
uint64_t v___x_98_; uint64_t v___x_99_; uint64_t v___x_100_; 
v___x_98_ = lean_uint64_mix_hash(v___x_95_, v___y_97_);
v___x_99_ = lean_string_hash(v_pattern_94_);
v___x_100_ = lean_uint64_mix_hash(v___x_98_, v___x_99_);
return v___x_100_;
}
}
case 2:
{
lean_object* v_backend_103_; lean_object* v_fn_104_; uint64_t v___x_105_; uint64_t v___y_107_; 
v_backend_103_ = lean_ctor_get(v_t_87_, 0);
v_fn_104_ = lean_ctor_get(v_t_87_, 1);
v___x_105_ = 2ULL;
if (lean_obj_tag(v_backend_103_) == 0)
{
uint64_t v___x_111_; 
v___x_111_ = 1723ULL;
v___y_107_ = v___x_111_;
goto v___jp_106_;
}
else
{
uint64_t v_hash_112_; 
v_hash_112_ = lean_ctor_get_uint64(v_backend_103_, sizeof(void*)*2);
v___y_107_ = v_hash_112_;
goto v___jp_106_;
}
v___jp_106_:
{
uint64_t v___x_108_; uint64_t v___x_109_; uint64_t v___x_110_; 
v___x_108_ = lean_uint64_mix_hash(v___x_105_, v___y_107_);
v___x_109_ = lean_string_hash(v_fn_104_);
v___x_110_ = lean_uint64_mix_hash(v___x_108_, v___x_109_);
return v___x_110_;
}
}
case 3:
{
uint64_t v___x_113_; 
v___x_113_ = 3ULL;
return v___x_113_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableExternEntry_hash___boxed(lean_object* v_t_114_){
_start:
{
uint64_t v_res_115_; lean_object* v_r_116_; 
v_res_115_ = l_Lean_instHashableExternEntry_hash(v_t_114_);
lean_dec(v_t_114_);
v_r_116_ = lean_box_uint64(v_res_115_);
return v_r_116_;
}
}
static lean_object* _init_l_Lean_instInhabitedExternAttrData_default(void){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = lean_box(0);
return v___x_119_;
}
}
static lean_object* _init_l_Lean_instInhabitedExternAttrData(void){
_start:
{
lean_object* v___x_120_; 
v___x_120_ = lean_box(0);
return v___x_120_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_instBEqExternAttrData_beq_spec__0(lean_object* v_x_121_, lean_object* v_x_122_){
_start:
{
if (!lean_is_scalar(v_x_121_))
{
if (!lean_is_scalar(v_x_122_))
{
lean_object* v_head_126_; lean_object* v_tail_127_; lean_object* v_head_128_; lean_object* v_tail_129_; uint8_t v___x_130_; 
v_head_126_ = lean_ctor_get(v_x_121_, 0);
v_tail_127_ = lean_ctor_get(v_x_121_, 1);
v_head_128_ = lean_ctor_get(v_x_122_, 0);
v_tail_129_ = lean_ctor_get(v_x_122_, 1);
v___x_130_ = l_Lean_instBEqExternEntry_beq(v_head_126_, v_head_128_);
if (v___x_130_ == 0)
{
return v___x_130_;
}
else
{
v_x_121_ = v_tail_127_;
v_x_122_ = v_tail_129_;
goto _start;
}
}
else
{
uint8_t v___x_125_; 
v___x_125_ = 0;
return v___x_125_;
}
}
else
{
if (!lean_is_scalar(v_x_122_))
{
uint8_t v___x_124_; 
v___x_124_ = 0;
return v___x_124_;
}
else
{
uint8_t v___x_123_; 
v___x_123_ = 1;
return v___x_123_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_instBEqExternAttrData_beq_spec__0___boxed(lean_object* v_x_132_, lean_object* v_x_133_){
_start:
{
uint8_t v_res_134_; lean_object* v_r_135_; 
v_res_134_ = l_List_beq___at___00Lean_instBEqExternAttrData_beq_spec__0(v_x_132_, v_x_133_);
lean_dec(v_x_133_);
lean_dec(v_x_132_);
v_r_135_ = lean_box(v_res_134_);
return v_r_135_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqExternAttrData_beq(lean_object* v_x_136_, lean_object* v_x_137_){
_start:
{
uint8_t v___x_138_; 
v___x_138_ = l_List_beq___at___00Lean_instBEqExternAttrData_beq_spec__0(v_x_136_, v_x_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqExternAttrData_beq___boxed(lean_object* v_x_139_, lean_object* v_x_140_){
_start:
{
uint8_t v_res_141_; lean_object* v_r_142_; 
v_res_141_ = l_Lean_instBEqExternAttrData_beq(v_x_139_, v_x_140_);
lean_dec(v_x_140_);
lean_dec(v_x_139_);
v_r_142_ = lean_box(v_res_141_);
return v_r_142_;
}
}
LEAN_EXPORT uint64_t l_List_foldl___at___00Lean_instHashableExternAttrData_hash_spec__0(uint64_t v_x_145_, lean_object* v_x_146_){
_start:
{
if (!lean_is_scalar(v_x_146_))
{
lean_object* v_head_147_; lean_object* v_tail_148_; uint64_t v___x_149_; uint64_t v___x_150_; 
v_head_147_ = lean_ctor_get(v_x_146_, 0);
v_tail_148_ = lean_ctor_get(v_x_146_, 1);
v___x_149_ = l_Lean_instHashableExternEntry_hash(v_head_147_);
v___x_150_ = lean_uint64_mix_hash(v_x_145_, v___x_149_);
v_x_145_ = v___x_150_;
v_x_146_ = v_tail_148_;
goto _start;
}
else
{
return v_x_145_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_instHashableExternAttrData_hash_spec__0___boxed(lean_object* v_x_152_, lean_object* v_x_153_){
_start:
{
uint64_t v_x_36__boxed_154_; uint64_t v_res_155_; lean_object* v_r_156_; 
v_x_36__boxed_154_ = lean_unbox_uint64(v_x_152_);
lean_dec_ref(v_x_152_);
v_res_155_ = l_List_foldl___at___00Lean_instHashableExternAttrData_hash_spec__0(v_x_36__boxed_154_, v_x_153_);
lean_dec(v_x_153_);
v_r_156_ = lean_box_uint64(v_res_155_);
return v_r_156_;
}
}
LEAN_EXPORT uint64_t l_Lean_instHashableExternAttrData_hash(lean_object* v_t_157_){
_start:
{
uint64_t v___x_158_; uint64_t v___x_159_; 
v___x_158_ = 7ULL;
v___x_159_ = l_List_foldl___at___00Lean_instHashableExternAttrData_hash_spec__0(v___x_158_, v_t_157_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableExternAttrData_hash___boxed(lean_object* v_t_160_){
_start:
{
uint64_t v_res_161_; lean_object* v_r_162_; 
v_res_161_ = l_Lean_instHashableExternAttrData_hash(v_t_160_);
lean_dec(v_t_160_);
v_r_162_ = lean_box_uint64(v_res_161_);
return v_r_162_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_165_; 
v___x_165_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_165_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_166_; lean_object* v___x_167_; 
v___x_166_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__0);
v___x_167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_167_, 0, v___x_166_);
return v___x_167_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__2(void){
_start:
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; 
v___x_168_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__1);
v___x_169_ = lean_unsigned_to_nat(0u);
v___x_170_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_170_, 0, v___x_169_);
lean_ctor_set(v___x_170_, 1, v___x_169_);
lean_ctor_set(v___x_170_, 2, v___x_169_);
lean_ctor_set(v___x_170_, 3, v___x_169_);
lean_ctor_set(v___x_170_, 4, v___x_168_);
lean_ctor_set(v___x_170_, 5, v___x_168_);
lean_ctor_set(v___x_170_, 6, v___x_168_);
lean_ctor_set(v___x_170_, 7, v___x_168_);
lean_ctor_set(v___x_170_, 8, v___x_168_);
lean_ctor_set(v___x_170_, 9, v___x_168_);
lean_ctor_set(v___x_170_, 10, v___x_168_);
return v___x_170_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__3(void){
_start:
{
lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v___x_171_ = lean_unsigned_to_nat(32u);
v___x_172_ = lean_mk_empty_array_with_capacity(v___x_171_);
v___x_173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
return v___x_173_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__4(void){
_start:
{
size_t v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_174_ = ((size_t)5ULL);
v___x_175_ = lean_unsigned_to_nat(0u);
v___x_176_ = lean_unsigned_to_nat(32u);
v___x_177_ = lean_mk_empty_array_with_capacity(v___x_176_);
v___x_178_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__3);
v___x_179_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_179_, 0, v___x_178_);
lean_ctor_set(v___x_179_, 1, v___x_177_);
lean_ctor_set(v___x_179_, 2, v___x_175_);
lean_ctor_set(v___x_179_, 3, v___x_175_);
lean_ctor_set_usize(v___x_179_, 4, v___x_174_);
return v___x_179_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__5(void){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_180_ = lean_box(1);
v___x_181_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__4);
v___x_182_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__1);
v___x_183_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_183_, 0, v___x_182_);
lean_ctor_set(v___x_183_, 1, v___x_181_);
lean_ctor_set(v___x_183_, 2, v___x_180_);
return v___x_183_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1(lean_object* v_msgData_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
lean_object* v___x_188_; lean_object* v_toCold_189_; lean_object* v_env_190_; lean_object* v_options_191_; uint8_t v___x_192_; lean_object* v_env_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
v___x_188_ = lean_st_ref_get(v___y_186_);
v_toCold_189_ = lean_ctor_get(v___y_185_, 0);
v_env_190_ = lean_ctor_get(v___x_188_, 0);
lean_inc_ref(v_env_190_);
lean_dec(v___x_188_);
v_options_191_ = lean_ctor_get(v_toCold_189_, 2);
v___x_192_ = 0;
v_env_193_ = l_Lean_Environment_setRecordingDeps(v_env_190_, v___x_192_);
v___x_194_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__2);
v___x_195_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__5);
lean_inc_ref(v_options_191_);
v___x_196_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_196_, 0, v_env_193_);
lean_ctor_set(v___x_196_, 1, v___x_194_);
lean_ctor_set(v___x_196_, 2, v___x_195_);
lean_ctor_set(v___x_196_, 3, v_options_191_);
v___x_197_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_197_, 0, v___x_196_);
lean_ctor_set(v___x_197_, 1, v_msgData_184_);
v___x_198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_198_, 0, v___x_197_);
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_){
_start:
{
lean_object* v_res_203_; 
v_res_203_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1(v_msgData_199_, v___y_200_, v___y_201_);
lean_dec(v___y_201_);
lean_dec_ref(v___y_200_);
return v_res_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0___redArg(lean_object* v_msg_204_, lean_object* v___y_205_, lean_object* v___y_206_){
_start:
{
lean_object* v_ref_208_; lean_object* v___x_209_; lean_object* v_a_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_218_; 
v_ref_208_ = lean_ctor_get(v___y_205_, 2);
v___x_209_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1(v_msg_204_, v___y_205_, v___y_206_);
v_a_210_ = lean_ctor_get(v___x_209_, 0);
v_isSharedCheck_218_ = !lean_is_exclusive(v___x_209_);
if (v_isSharedCheck_218_ == 0)
{
v___x_212_ = v___x_209_;
v_isShared_213_ = v_isSharedCheck_218_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_a_210_);
lean_dec(v___x_209_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_218_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v___x_214_; lean_object* v___x_216_; 
lean_inc(v_ref_208_);
v___x_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_214_, 0, v_ref_208_);
lean_ctor_set(v___x_214_, 1, v_a_210_);
if (v_isShared_213_ == 0)
{
lean_ctor_set_tag(v___x_212_, 1);
lean_ctor_set(v___x_212_, 0, v___x_214_);
v___x_216_ = v___x_212_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v___x_214_);
v___x_216_ = v_reuseFailAlloc_217_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
return v___x_216_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0___redArg___boxed(lean_object* v_msg_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_){
_start:
{
lean_object* v_res_223_; 
v_res_223_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0___redArg(v_msg_219_, v___y_220_, v___y_221_);
lean_dec(v___y_221_);
lean_dec_ref(v___y_220_);
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0___redArg(lean_object* v_ref_224_, lean_object* v_msg_225_, lean_object* v___y_226_, lean_object* v___y_227_){
_start:
{
lean_object* v_toCold_229_; lean_object* v_currRecDepth_230_; lean_object* v_ref_231_; uint16_t v_optionFlags_232_; uint8_t v_suppressElabErrors_233_; uint8_t v_checkDeprecated_234_; uint8_t v_isRecordingDeps_235_; lean_object* v_ref_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
v_toCold_229_ = lean_ctor_get(v___y_226_, 0);
v_currRecDepth_230_ = lean_ctor_get(v___y_226_, 1);
v_ref_231_ = lean_ctor_get(v___y_226_, 2);
v_optionFlags_232_ = lean_ctor_get_uint16(v___y_226_, sizeof(void*)*3);
v_suppressElabErrors_233_ = lean_ctor_get_uint8(v___y_226_, sizeof(void*)*3 + 2);
v_checkDeprecated_234_ = lean_ctor_get_uint8(v___y_226_, sizeof(void*)*3 + 3);
v_isRecordingDeps_235_ = lean_ctor_get_uint8(v___y_226_, sizeof(void*)*3 + 4);
v_ref_236_ = l_Lean_replaceRef(v_ref_224_, v_ref_231_);
lean_inc(v_currRecDepth_230_);
lean_inc_ref(v_toCold_229_);
v___x_237_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_237_, 0, v_toCold_229_);
lean_ctor_set(v___x_237_, 1, v_currRecDepth_230_);
lean_ctor_set(v___x_237_, 2, v_ref_236_);
lean_ctor_set_uint16(v___x_237_, sizeof(void*)*3, v_optionFlags_232_);
lean_ctor_set_uint8(v___x_237_, sizeof(void*)*3 + 2, v_suppressElabErrors_233_);
lean_ctor_set_uint8(v___x_237_, sizeof(void*)*3 + 3, v_checkDeprecated_234_);
lean_ctor_set_uint8(v___x_237_, sizeof(void*)*3 + 4, v_isRecordingDeps_235_);
v___x_238_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0___redArg(v_msg_225_, v___x_237_, v___y_227_);
lean_dec_ref_known(v___x_237_, 3);
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0___redArg___boxed(lean_object* v_ref_239_, lean_object* v_msg_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_){
_start:
{
lean_object* v_res_244_; 
v_res_244_ = l_Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0___redArg(v_ref_239_, v_msg_240_, v___y_241_, v___y_242_);
lean_dec(v___y_242_);
lean_dec_ref(v___y_241_);
lean_dec(v_ref_239_);
return v_res_244_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__1(void){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_246_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__0));
v___x_247_ = l_Lean_stringToMessageData(v___x_246_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1(lean_object* v_as_251_, size_t v_sz_252_, size_t v_i_253_, lean_object* v_b_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
lean_object* v_a_259_; uint8_t v___x_263_; 
v___x_263_ = lean_usize_dec_lt(v_i_253_, v_sz_252_);
if (v___x_263_ == 0)
{
lean_object* v___x_264_; 
v___x_264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_264_, 0, v_b_254_);
return v___x_264_;
}
else
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v_a_267_; lean_object* v___y_269_; lean_object* v_str_270_; lean_object* v___y_278_; lean_object* v___x_294_; uint8_t v___x_295_; 
v___x_265_ = lean_unsigned_to_nat(1u);
v___x_266_ = lean_unsigned_to_nat(0u);
v_a_267_ = lean_array_uget_borrowed(v_as_251_, v_i_253_);
v___x_294_ = l_Lean_Syntax_getArg(v_a_267_, v___x_266_);
v___x_295_ = l_Lean_Syntax_isNone(v___x_294_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_296_ = l_Lean_Syntax_getArg(v___x_294_, v___x_266_);
lean_dec(v___x_294_);
v___x_297_ = l_Lean_Syntax_getId(v___x_296_);
lean_dec(v___x_296_);
v___y_278_ = v___x_297_;
goto v___jp_277_;
}
else
{
lean_object* v___x_298_; 
lean_dec(v___x_294_);
v___x_298_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__3));
v___y_278_ = v___x_298_;
goto v___jp_277_;
}
v___jp_268_:
{
lean_object* v___x_271_; uint8_t v___x_272_; 
v___x_271_ = l_Lean_Syntax_getArg(v_a_267_, v___x_265_);
v___x_272_ = l_Lean_Syntax_isNone(v___x_271_);
lean_dec(v___x_271_);
if (v___x_272_ == 0)
{
lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_273_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_273_, 0, v___y_269_);
lean_ctor_set(v___x_273_, 1, v_str_270_);
v___x_274_ = lean_array_push(v_b_254_, v___x_273_);
v_a_259_ = v___x_274_;
goto v___jp_258_;
}
else
{
lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_275_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_275_, 0, v___y_269_);
lean_ctor_set(v___x_275_, 1, v_str_270_);
v___x_276_ = lean_array_push(v_b_254_, v___x_275_);
v_a_259_ = v___x_276_;
goto v___jp_258_;
}
}
v___jp_277_:
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_279_ = lean_unsigned_to_nat(2u);
v___x_280_ = l_Lean_Syntax_getArg(v_a_267_, v___x_279_);
v___x_281_ = l_Lean_Syntax_isStrLit_x3f(v___x_280_);
if (!lean_is_scalar(v___x_281_))
{
lean_object* v_val_293_; 
lean_dec(v___x_280_);
v_val_293_ = lean_ctor_get(v___x_281_, 0);
lean_inc(v_val_293_);
lean_dec_ref_known(v___x_281_, 1);
v___y_269_ = v___y_278_;
v_str_270_ = v_val_293_;
goto v___jp_268_;
}
else
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__1);
v___x_283_ = l_Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0___redArg(v___x_280_, v___x_282_, v___y_255_, v___y_256_);
lean_dec(v___x_280_);
if (lean_ptr_tag(v___x_283_) == 0)
{
lean_object* v_a_284_; 
v_a_284_ = lean_ctor_get(v___x_283_, 0);
lean_inc(v_a_284_);
lean_dec_ref_known(v___x_283_, 1);
v___y_269_ = v___y_278_;
v_str_270_ = v_a_284_;
goto v___jp_268_;
}
else
{
lean_object* v_a_285_; lean_object* v___x_287_; uint8_t v_isShared_288_; uint8_t v_isSharedCheck_292_; 
lean_dec(v___y_278_);
lean_dec_ref(v_b_254_);
v_a_285_ = lean_ctor_get(v___x_283_, 0);
v_isSharedCheck_292_ = !lean_is_exclusive(v___x_283_);
if (v_isSharedCheck_292_ == 0)
{
v___x_287_ = v___x_283_;
v_isShared_288_ = v_isSharedCheck_292_;
goto v_resetjp_286_;
}
else
{
lean_inc(v_a_285_);
lean_dec(v___x_283_);
v___x_287_ = lean_box(0);
v_isShared_288_ = v_isSharedCheck_292_;
goto v_resetjp_286_;
}
v_resetjp_286_:
{
lean_object* v___x_290_; 
if (v_isShared_288_ == 0)
{
v___x_290_ = v___x_287_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v_a_285_);
v___x_290_ = v_reuseFailAlloc_291_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
return v___x_290_;
}
}
}
}
}
}
v___jp_258_:
{
size_t v___x_260_; size_t v___x_261_; 
v___x_260_ = ((size_t)1ULL);
v___x_261_ = lean_usize_add(v_i_253_, v___x_260_);
v_i_253_ = v___x_261_;
v_b_254_ = v_a_259_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___boxed(lean_object* v_as_299_, lean_object* v_sz_300_, lean_object* v_i_301_, lean_object* v_b_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_){
_start:
{
size_t v_sz_boxed_306_; size_t v_i_boxed_307_; lean_object* v_res_308_; 
v_sz_boxed_306_ = lean_unbox_usize(v_sz_300_);
lean_dec(v_sz_300_);
v_i_boxed_307_ = lean_unbox_usize(v_i_301_);
lean_dec(v_i_301_);
v_res_308_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1(v_as_299_, v_sz_boxed_306_, v_i_boxed_307_, v_b_302_, v___y_303_, v___y_304_);
lean_dec(v___y_304_);
lean_dec_ref(v___y_303_);
lean_dec_ref(v_as_299_);
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData(lean_object* v_stx_316_, lean_object* v_a_317_, lean_object* v_a_318_){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v_entriesStx_322_; lean_object* v___x_323_; lean_object* v___x_324_; uint8_t v___x_325_; 
v___x_320_ = lean_unsigned_to_nat(1u);
v___x_321_ = l_Lean_Syntax_getArg(v_stx_316_, v___x_320_);
v_entriesStx_322_ = l_Lean_Syntax_getArgs(v___x_321_);
lean_dec(v___x_321_);
v___x_323_ = lean_array_get_size(v_entriesStx_322_);
v___x_324_ = lean_unsigned_to_nat(0u);
v___x_325_ = lean_nat_dec_eq(v___x_323_, v___x_324_);
if (v___x_325_ == 0)
{
lean_object* v_entries_326_; size_t v_sz_327_; size_t v___x_328_; lean_object* v___x_329_; 
v_entries_326_ = ((lean_object*)(l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___closed__0));
v_sz_327_ = lean_array_size(v_entriesStx_322_);
v___x_328_ = ((size_t)0ULL);
v___x_329_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1(v_entriesStx_322_, v_sz_327_, v___x_328_, v_entries_326_, v_a_317_, v_a_318_);
lean_dec_ref(v_entriesStx_322_);
if (lean_ptr_tag(v___x_329_) == 0)
{
lean_object* v_a_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_338_; 
v_a_330_ = lean_ctor_get(v___x_329_, 0);
v_isSharedCheck_338_ = !lean_is_exclusive(v___x_329_);
if (v_isSharedCheck_338_ == 0)
{
v___x_332_ = v___x_329_;
v_isShared_333_ = v_isSharedCheck_338_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_a_330_);
lean_dec(v___x_329_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_338_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___x_334_; lean_object* v___x_336_; 
v___x_334_ = lean_array_to_list(v_a_330_);
if (v_isShared_333_ == 0)
{
lean_ctor_set(v___x_332_, 0, v___x_334_);
v___x_336_ = v___x_332_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v___x_334_);
v___x_336_ = v_reuseFailAlloc_337_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
return v___x_336_;
}
}
}
else
{
lean_object* v_a_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_346_; 
v_a_339_ = lean_ctor_get(v___x_329_, 0);
v_isSharedCheck_346_ = !lean_is_exclusive(v___x_329_);
if (v_isSharedCheck_346_ == 0)
{
v___x_341_ = v___x_329_;
v_isShared_342_ = v_isSharedCheck_346_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_a_339_);
lean_dec(v___x_329_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_346_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v___x_344_; 
if (v_isShared_342_ == 0)
{
v___x_344_ = v___x_341_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v_a_339_);
v___x_344_ = v_reuseFailAlloc_345_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
return v___x_344_;
}
}
}
}
else
{
lean_object* v___x_347_; lean_object* v___x_348_; 
lean_dec_ref(v_entriesStx_322_);
v___x_347_ = ((lean_object*)(l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___closed__2));
v___x_348_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_348_, 0, v___x_347_);
return v___x_348_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData___boxed(lean_object* v_stx_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_){
_start:
{
lean_object* v_res_353_; 
v_res_353_ = l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData(v_stx_349_, v_a_350_, v_a_351_);
lean_dec(v_a_351_);
lean_dec_ref(v_a_350_);
lean_dec(v_stx_349_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0(lean_object* v_00_u03b1_354_, lean_object* v_ref_355_, lean_object* v_msg_356_, lean_object* v___y_357_, lean_object* v___y_358_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l_Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0___redArg(v_ref_355_, v_msg_356_, v___y_357_, v___y_358_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0___boxed(lean_object* v_00_u03b1_361_, lean_object* v_ref_362_, lean_object* v_msg_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l_Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0(v_00_u03b1_361_, v_ref_362_, v_msg_363_, v___y_364_, v___y_365_);
lean_dec(v___y_365_);
lean_dec_ref(v___y_364_);
lean_dec(v_ref_362_);
return v_res_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0(lean_object* v_00_u03b1_368_, lean_object* v_msg_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
lean_object* v___x_373_; 
v___x_373_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0___redArg(v_msg_369_, v___y_370_, v___y_371_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0___boxed(lean_object* v_00_u03b1_374_, lean_object* v_msg_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0(v_00_u03b1_374_, v_msg_375_, v___y_376_, v___y_377_);
lean_dec(v___y_377_);
lean_dec_ref(v___y_376_);
return v_res_379_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_ExternAttr_0__Lean_canApplyExternAfterDeclaration(lean_object* v_env_380_, lean_object* v_declName_381_){
_start:
{
uint8_t v___x_382_; 
lean_inc(v_declName_381_);
v___x_382_ = l_Lean_Environment_isProjectionFn(v_env_380_, v_declName_381_);
if (v___x_382_ == 0)
{
uint8_t v___x_383_; 
v___x_383_ = l_Lean_Environment_isConstructor(v_env_380_, v_declName_381_);
lean_dec(v_declName_381_);
return v___x_383_;
}
else
{
lean_dec(v_declName_381_);
return v___x_382_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_canApplyExternAfterDeclaration___boxed(lean_object* v_env_384_, lean_object* v_declName_385_){
_start:
{
uint8_t v_res_386_; lean_object* v_r_387_; 
v_res_386_ = l___private_Lean_Compiler_ExternAttr_0__Lean_canApplyExternAfterDeclaration(v_env_384_, v_declName_385_);
lean_dec_ref(v_env_384_);
v_r_387_ = lean_box(v_res_386_);
return v_r_387_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(lean_object* v_env_388_, lean_object* v_n_389_, lean_object* v_x_390_){
_start:
{
uint8_t v___x_391_; uint8_t v___x_392_; 
v___x_391_ = 1;
v___x_392_ = l_Lean_Environment_contains(v_env_388_, v_n_389_, v___x_391_);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed(lean_object* v_env_393_, lean_object* v_n_394_, lean_object* v_x_395_){
_start:
{
uint8_t v_res_396_; lean_object* v_r_397_; 
v_res_396_ = l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(v_env_393_, v_n_394_, v_x_395_);
lean_dec(v_x_395_);
lean_dec(v_n_394_);
lean_dec_ref(v_env_393_);
v_r_397_ = lean_box(v_res_396_);
return v_r_397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(lean_object* v_declName_398_, lean_object* v_externAttrData_399_, lean_object* v___y_400_, lean_object* v___y_401_){
_start:
{
lean_object* v___x_403_; lean_object* v_env_404_; uint8_t v___x_405_; lean_object* v___y_407_; lean_object* v___y_408_; 
v___x_403_ = lean_st_ref_get(v___y_401_);
v_env_404_ = lean_ctor_get(v___x_403_, 0);
lean_inc_ref(v_env_404_);
lean_dec(v___x_403_);
lean_inc(v_declName_398_);
v___x_405_ = l___private_Lean_Compiler_ExternAttr_0__Lean_canApplyExternAfterDeclaration(v_env_404_, v_declName_398_);
if (v___x_405_ == 0)
{
lean_object* v___x_413_; lean_object* v___x_414_; 
lean_dec_ref(v_env_404_);
lean_dec(v_declName_398_);
v___x_413_ = lean_box(0);
v___x_414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_414_, 0, v___x_413_);
return v___x_414_;
}
else
{
uint8_t v___x_415_; lean_object* v___x_416_; 
v___x_415_ = 0;
v___x_416_ = l_Lean_Environment_find_x3f(v_env_404_, v_declName_398_, v___x_415_);
lean_dec_ref(v_env_404_);
if (lean_obj_tag(v___x_416_) == 1)
{
lean_object* v_val_417_; 
v_val_417_ = lean_ctor_get(v___x_416_, 0);
lean_inc(v_val_417_);
lean_dec_ref_known(v___x_416_, 1);
if (lean_obj_tag(v_val_417_) == 2)
{
lean_object* v___x_419_; uint8_t v_isShared_420_; uint8_t v_isSharedCheck_425_; 
lean_dec(v_declName_398_);
v_isSharedCheck_425_ = !lean_is_exclusive(v_val_417_);
if (v_isSharedCheck_425_ == 0)
{
lean_object* v_unused_426_; 
v_unused_426_ = lean_ctor_get(v_val_417_, 0);
lean_dec(v_unused_426_);
v___x_419_ = v_val_417_;
v_isShared_420_ = v_isSharedCheck_425_;
goto v_resetjp_418_;
}
else
{
lean_dec(v_val_417_);
v___x_419_ = lean_box(0);
v_isShared_420_ = v_isSharedCheck_425_;
goto v_resetjp_418_;
}
v_resetjp_418_:
{
lean_object* v___x_421_; lean_object* v___x_423_; 
v___x_421_ = lean_box(0);
if (v_isShared_420_ == 0)
{
lean_ctor_set_tag(v___x_419_, 0);
lean_ctor_set(v___x_419_, 0, v___x_421_);
v___x_423_ = v___x_419_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_421_);
v___x_423_ = v_reuseFailAlloc_424_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
return v___x_423_;
}
}
}
else
{
lean_dec(v_val_417_);
v___y_407_ = v___y_400_;
v___y_408_ = v___y_401_;
goto v___jp_406_;
}
}
else
{
lean_dec(v___x_416_);
v___y_407_ = v___y_400_;
v___y_408_ = v___y_401_;
goto v___jp_406_;
}
}
v___jp_406_:
{
lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_409_ = lean_unsigned_to_nat(1u);
v___x_410_ = lean_mk_empty_array_with_capacity(v___x_409_);
v___x_411_ = lean_array_push(v___x_410_, v_declName_398_);
v___x_412_ = l_Lean_compileDecls(v___x_411_, v___x_405_, v___y_407_, v___y_408_);
return v___x_412_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed(lean_object* v_declName_427_, lean_object* v_externAttrData_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(v_declName_427_, v_externAttrData_428_, v___y_429_, v___y_430_);
lean_dec(v___y_430_);
lean_dec_ref(v___y_429_);
lean_dec(v_externAttrData_428_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
lean_object* v___x_436_; lean_object* v_env_437_; lean_object* v___x_438_; 
v___x_436_ = lean_st_ref_get(v___y_434_);
v_env_437_ = lean_ctor_get(v___x_436_, 0);
lean_inc_ref(v_env_437_);
lean_dec(v___x_436_);
v___x_438_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_438_, 0, v_env_437_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed(lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_){
_start:
{
lean_object* v_res_442_; 
v_res_442_ = l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(v___y_439_, v___y_440_);
lean_dec(v___y_440_);
lean_dec_ref(v___y_439_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___lam__0(lean_object* v___y_443_, uint8_t v_isExporting_444_, lean_object* v___x_445_, lean_object* v_a_x3f_446_){
_start:
{
lean_object* v___x_448_; lean_object* v_env_449_; lean_object* v_nextMacroScope_450_; lean_object* v_ngen_451_; lean_object* v_auxDeclNGen_452_; lean_object* v_traceState_453_; lean_object* v_recordedDeps_454_; lean_object* v_messages_455_; lean_object* v_infoState_456_; lean_object* v_snapshotTasks_457_; lean_object* v___x_459_; uint8_t v_isShared_460_; uint8_t v_isSharedCheck_468_; 
v___x_448_ = lean_st_ref_take(v___y_443_);
v_env_449_ = lean_ctor_get(v___x_448_, 0);
v_nextMacroScope_450_ = lean_ctor_get(v___x_448_, 1);
v_ngen_451_ = lean_ctor_get(v___x_448_, 2);
v_auxDeclNGen_452_ = lean_ctor_get(v___x_448_, 3);
v_traceState_453_ = lean_ctor_get(v___x_448_, 4);
v_recordedDeps_454_ = lean_ctor_get(v___x_448_, 6);
v_messages_455_ = lean_ctor_get(v___x_448_, 7);
v_infoState_456_ = lean_ctor_get(v___x_448_, 8);
v_snapshotTasks_457_ = lean_ctor_get(v___x_448_, 9);
v_isSharedCheck_468_ = !lean_is_exclusive(v___x_448_);
if (v_isSharedCheck_468_ == 0)
{
lean_object* v_unused_469_; 
v_unused_469_ = lean_ctor_get(v___x_448_, 5);
lean_dec(v_unused_469_);
v___x_459_ = v___x_448_;
v_isShared_460_ = v_isSharedCheck_468_;
goto v_resetjp_458_;
}
else
{
lean_inc(v_snapshotTasks_457_);
lean_inc(v_infoState_456_);
lean_inc(v_messages_455_);
lean_inc(v_recordedDeps_454_);
lean_inc(v_traceState_453_);
lean_inc(v_auxDeclNGen_452_);
lean_inc(v_ngen_451_);
lean_inc(v_nextMacroScope_450_);
lean_inc(v_env_449_);
lean_dec(v___x_448_);
v___x_459_ = lean_box(0);
v_isShared_460_ = v_isSharedCheck_468_;
goto v_resetjp_458_;
}
v_resetjp_458_:
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_464_; 
v___x_461_ = lean_box(0);
v___x_462_ = l_Lean_Environment_setExporting(v_env_449_, v_isExporting_444_);
if (v_isShared_460_ == 0)
{
lean_ctor_set(v___x_459_, 5, v___x_445_);
lean_ctor_set(v___x_459_, 0, v___x_462_);
v___x_464_ = v___x_459_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v___x_462_);
lean_ctor_set(v_reuseFailAlloc_467_, 1, v_nextMacroScope_450_);
lean_ctor_set(v_reuseFailAlloc_467_, 2, v_ngen_451_);
lean_ctor_set(v_reuseFailAlloc_467_, 3, v_auxDeclNGen_452_);
lean_ctor_set(v_reuseFailAlloc_467_, 4, v_traceState_453_);
lean_ctor_set(v_reuseFailAlloc_467_, 5, v___x_445_);
lean_ctor_set(v_reuseFailAlloc_467_, 6, v_recordedDeps_454_);
lean_ctor_set(v_reuseFailAlloc_467_, 7, v_messages_455_);
lean_ctor_set(v_reuseFailAlloc_467_, 8, v_infoState_456_);
lean_ctor_set(v_reuseFailAlloc_467_, 9, v_snapshotTasks_457_);
v___x_464_ = v_reuseFailAlloc_467_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_465_ = lean_st_ref_put(v___y_443_, v___x_464_);
v___x_466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_466_, 0, v___x_461_);
return v___x_466_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___lam__0___boxed(lean_object* v___y_470_, lean_object* v_isExporting_471_, lean_object* v___x_472_, lean_object* v_a_x3f_473_, lean_object* v___y_474_){
_start:
{
uint8_t v_isExporting_boxed_475_; lean_object* v_res_476_; 
v_isExporting_boxed_475_ = lean_unbox(v_isExporting_471_);
v_res_476_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___lam__0(v___y_470_, v_isExporting_boxed_475_, v___x_472_, v_a_x3f_473_);
lean_dec(v_a_x3f_473_);
lean_dec(v___y_470_);
return v_res_476_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_477_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0_spec__1___closed__0);
v___x_478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_478_, 0, v___x_477_);
return v___x_478_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_479_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0);
v___x_480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
lean_ctor_set(v___x_480_, 1, v___x_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object* v_x_481_, uint8_t v_isExporting_482_, lean_object* v___y_483_, lean_object* v___y_484_){
_start:
{
lean_object* v___x_486_; lean_object* v_env_487_; lean_object* v___x_488_; uint8_t v_isModule_489_; 
v___x_486_ = lean_st_ref_get(v___y_484_);
v_env_487_ = lean_ctor_get(v___x_486_, 0);
lean_inc_ref(v_env_487_);
lean_dec(v___x_486_);
v___x_488_ = l_Lean_Environment_header(v_env_487_);
v_isModule_489_ = lean_ctor_get_uint8(v___x_488_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_488_);
if (v_isModule_489_ == 0)
{
lean_object* v___x_490_; 
lean_dec_ref(v_env_487_);
lean_inc(v___y_484_);
lean_inc_ref(v___y_483_);
v___x_490_ = lean_apply_3(v_x_481_, v___y_483_, v___y_484_, lean_box(0));
return v___x_490_;
}
else
{
uint8_t v_isExporting_491_; 
v_isExporting_491_ = lean_ctor_get_uint8(v_env_487_, sizeof(void*)*13);
lean_dec_ref(v_env_487_);
if (v_isExporting_482_ == 0)
{
if (v_isExporting_491_ == 0)
{
lean_object* v___x_543_; 
lean_inc(v___y_484_);
lean_inc_ref(v___y_483_);
v___x_543_ = lean_apply_3(v_x_481_, v___y_483_, v___y_484_, lean_box(0));
return v___x_543_;
}
else
{
goto v___jp_492_;
}
}
else
{
if (v_isExporting_491_ == 0)
{
goto v___jp_492_;
}
else
{
lean_object* v___x_544_; 
lean_inc(v___y_484_);
lean_inc_ref(v___y_483_);
v___x_544_ = lean_apply_3(v_x_481_, v___y_483_, v___y_484_, lean_box(0));
return v___x_544_;
}
}
v___jp_492_:
{
lean_object* v___x_493_; lean_object* v_env_494_; lean_object* v_nextMacroScope_495_; lean_object* v_ngen_496_; lean_object* v_auxDeclNGen_497_; lean_object* v_traceState_498_; lean_object* v_recordedDeps_499_; lean_object* v_messages_500_; lean_object* v_infoState_501_; lean_object* v_snapshotTasks_502_; lean_object* v___x_504_; uint8_t v_isShared_505_; uint8_t v_isSharedCheck_541_; 
v___x_493_ = lean_st_ref_take(v___y_484_);
v_env_494_ = lean_ctor_get(v___x_493_, 0);
v_nextMacroScope_495_ = lean_ctor_get(v___x_493_, 1);
v_ngen_496_ = lean_ctor_get(v___x_493_, 2);
v_auxDeclNGen_497_ = lean_ctor_get(v___x_493_, 3);
v_traceState_498_ = lean_ctor_get(v___x_493_, 4);
v_recordedDeps_499_ = lean_ctor_get(v___x_493_, 6);
v_messages_500_ = lean_ctor_get(v___x_493_, 7);
v_infoState_501_ = lean_ctor_get(v___x_493_, 8);
v_snapshotTasks_502_ = lean_ctor_get(v___x_493_, 9);
v_isSharedCheck_541_ = !lean_is_exclusive(v___x_493_);
if (v_isSharedCheck_541_ == 0)
{
lean_object* v_unused_542_; 
v_unused_542_ = lean_ctor_get(v___x_493_, 5);
lean_dec(v_unused_542_);
v___x_504_ = v___x_493_;
v_isShared_505_ = v_isSharedCheck_541_;
goto v_resetjp_503_;
}
else
{
lean_inc(v_snapshotTasks_502_);
lean_inc(v_infoState_501_);
lean_inc(v_messages_500_);
lean_inc(v_recordedDeps_499_);
lean_inc(v_traceState_498_);
lean_inc(v_auxDeclNGen_497_);
lean_inc(v_ngen_496_);
lean_inc(v_nextMacroScope_495_);
lean_inc(v_env_494_);
lean_dec(v___x_493_);
v___x_504_ = lean_box(0);
v_isShared_505_ = v_isSharedCheck_541_;
goto v_resetjp_503_;
}
v_resetjp_503_:
{
lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_509_; 
v___x_506_ = l_Lean_Environment_setExporting(v_env_494_, v_isExporting_482_);
v___x_507_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1);
if (v_isShared_505_ == 0)
{
lean_ctor_set(v___x_504_, 5, v___x_507_);
lean_ctor_set(v___x_504_, 0, v___x_506_);
v___x_509_ = v___x_504_;
goto v_reusejp_508_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v___x_506_);
lean_ctor_set(v_reuseFailAlloc_540_, 1, v_nextMacroScope_495_);
lean_ctor_set(v_reuseFailAlloc_540_, 2, v_ngen_496_);
lean_ctor_set(v_reuseFailAlloc_540_, 3, v_auxDeclNGen_497_);
lean_ctor_set(v_reuseFailAlloc_540_, 4, v_traceState_498_);
lean_ctor_set(v_reuseFailAlloc_540_, 5, v___x_507_);
lean_ctor_set(v_reuseFailAlloc_540_, 6, v_recordedDeps_499_);
lean_ctor_set(v_reuseFailAlloc_540_, 7, v_messages_500_);
lean_ctor_set(v_reuseFailAlloc_540_, 8, v_infoState_501_);
lean_ctor_set(v_reuseFailAlloc_540_, 9, v_snapshotTasks_502_);
v___x_509_ = v_reuseFailAlloc_540_;
goto v_reusejp_508_;
}
v_reusejp_508_:
{
lean_object* v___x_510_; lean_object* v_r_511_; 
v___x_510_ = lean_st_ref_put(v___y_484_, v___x_509_);
lean_inc(v___y_484_);
lean_inc_ref(v___y_483_);
v_r_511_ = lean_apply_3(v_x_481_, v___y_483_, v___y_484_, lean_box(0));
if (lean_ptr_tag(v_r_511_) == 0)
{
lean_object* v_a_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_528_; 
v_a_512_ = lean_ctor_get(v_r_511_, 0);
v_isSharedCheck_528_ = !lean_is_exclusive(v_r_511_);
if (v_isSharedCheck_528_ == 0)
{
v___x_514_ = v_r_511_;
v_isShared_515_ = v_isSharedCheck_528_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_a_512_);
lean_dec(v_r_511_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_528_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v___x_517_; 
lean_inc(v_a_512_);
if (v_isShared_515_ == 0)
{
lean_ctor_set_tag(v___x_514_, 1);
v___x_517_ = v___x_514_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_a_512_);
v___x_517_ = v_reuseFailAlloc_527_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
lean_object* v___x_518_; lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_525_; 
v___x_518_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___lam__0(v___y_484_, v_isExporting_491_, v___x_507_, v___x_517_);
lean_dec_ref(v___x_517_);
v_isSharedCheck_525_ = !lean_is_exclusive(v___x_518_);
if (v_isSharedCheck_525_ == 0)
{
lean_object* v_unused_526_; 
v_unused_526_ = lean_ctor_get(v___x_518_, 0);
lean_dec(v_unused_526_);
v___x_520_ = v___x_518_;
v_isShared_521_ = v_isSharedCheck_525_;
goto v_resetjp_519_;
}
else
{
lean_dec(v___x_518_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_525_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
lean_object* v___x_523_; 
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 0, v_a_512_);
v___x_523_ = v___x_520_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v_a_512_);
v___x_523_ = v_reuseFailAlloc_524_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
return v___x_523_;
}
}
}
}
}
else
{
lean_object* v_a_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_538_; 
v_a_529_ = lean_ctor_get(v_r_511_, 0);
lean_inc(v_a_529_);
lean_dec_ref_known(v_r_511_, 1);
v___x_530_ = lean_box(0);
v___x_531_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___lam__0(v___y_484_, v_isExporting_491_, v___x_507_, v___x_530_);
v_isSharedCheck_538_ = !lean_is_exclusive(v___x_531_);
if (v_isSharedCheck_538_ == 0)
{
lean_object* v_unused_539_; 
v_unused_539_ = lean_ctor_get(v___x_531_, 0);
lean_dec(v_unused_539_);
v___x_533_ = v___x_531_;
v_isShared_534_ = v_isSharedCheck_538_;
goto v_resetjp_532_;
}
else
{
lean_dec(v___x_531_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_538_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
lean_object* v___x_536_; 
if (v_isShared_534_ == 0)
{
lean_ctor_set_tag(v___x_533_, 1);
lean_ctor_set(v___x_533_, 0, v_a_529_);
v___x_536_ = v___x_533_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_537_; 
v_reuseFailAlloc_537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_537_, 0, v_a_529_);
v___x_536_ = v_reuseFailAlloc_537_;
goto v_reusejp_535_;
}
v_reusejp_535_:
{
return v___x_536_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object* v_x_545_, lean_object* v_isExporting_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_){
_start:
{
uint8_t v_isExporting_boxed_550_; lean_object* v_res_551_; 
v_isExporting_boxed_550_ = lean_unbox(v_isExporting_546_);
v_res_551_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_545_, v_isExporting_boxed_550_, v___y_547_, v___y_548_);
lean_dec(v___y_548_);
lean_dec_ref(v___y_547_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0___redArg(lean_object* v_x_552_, uint8_t v_when_553_, lean_object* v___y_554_, lean_object* v___y_555_){
_start:
{
if (v_when_553_ == 0)
{
lean_object* v___x_557_; 
lean_inc(v___y_555_);
lean_inc_ref(v___y_554_);
v___x_557_ = lean_apply_3(v_x_552_, v___y_554_, v___y_555_, lean_box(0));
return v___x_557_;
}
else
{
uint8_t v___x_558_; lean_object* v___x_559_; 
v___x_558_ = 0;
v___x_559_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_552_, v___x_558_, v___y_554_, v___y_555_);
return v___x_559_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_x_560_, lean_object* v_when_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_){
_start:
{
uint8_t v_when_boxed_565_; lean_object* v_res_566_; 
v_when_boxed_565_ = lean_unbox(v_when_561_);
v_res_566_ = l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0___redArg(v_x_560_, v_when_boxed_565_, v___y_562_, v___y_563_);
lean_dec(v___y_563_);
lean_dec_ref(v___y_562_);
return v_res_566_;
}
}
static lean_object* _init_l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_568_ = ((lean_object*)(l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_));
v___x_569_ = l_Lean_stringToMessageData(v___x_568_);
return v___x_569_;
}
}
static lean_object* _init_l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_571_ = ((lean_object*)(l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_));
v___x_572_ = l_Lean_stringToMessageData(v___x_571_);
return v___x_572_;
}
}
static lean_object* _init_l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__5_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_574_ = ((lean_object*)(l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__4_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_));
v___x_575_ = l_Lean_stringToMessageData(v___x_574_);
return v___x_575_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(lean_object* v___f_576_, lean_object* v_declName_577_, lean_object* v_stx_578_, lean_object* v___y_579_, lean_object* v___y_580_){
_start:
{
uint8_t v___x_582_; lean_object* v___x_583_; 
v___x_582_ = 1;
v___x_583_ = l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0___redArg(v___f_576_, v___x_582_, v___y_579_, v___y_580_);
if (lean_ptr_tag(v___x_583_) == 0)
{
lean_object* v_a_584_; lean_object* v___y_586_; lean_object* v___y_587_; lean_object* v___x_606_; 
v_a_584_ = lean_ctor_get(v___x_583_, 0);
lean_inc_n(v_a_584_, 2);
lean_dec_ref_known(v___x_583_, 1);
v___x_606_ = l_Lean_Environment_asyncPrefix_x3f(v_a_584_);
if (lean_obj_tag(v___x_606_) == 1)
{
lean_object* v_val_607_; lean_object* v___x_608_; uint8_t v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v_a_615_; lean_object* v___x_617_; uint8_t v_isShared_618_; uint8_t v_isSharedCheck_622_; 
lean_dec(v_a_584_);
lean_dec(v_declName_577_);
v_val_607_ = lean_ctor_get(v___x_606_, 0);
lean_inc(v_val_607_);
lean_dec_ref_known(v___x_606_, 1);
v___x_608_ = lean_obj_once(&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__5_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_, &l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__5_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__5_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_);
v___x_609_ = 0;
v___x_610_ = l_Lean_MessageData_ofConstName(v_val_607_, v___x_609_);
v___x_611_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_611_, 0, v___x_608_);
lean_ctor_set(v___x_611_, 1, v___x_610_);
v___x_612_ = lean_obj_once(&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_, &l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_);
v___x_613_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_613_, 0, v___x_611_);
lean_ctor_set(v___x_613_, 1, v___x_612_);
v___x_614_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0___redArg(v___x_613_, v___y_579_, v___y_580_);
v_a_615_ = lean_ctor_get(v___x_614_, 0);
v_isSharedCheck_622_ = !lean_is_exclusive(v___x_614_);
if (v_isSharedCheck_622_ == 0)
{
v___x_617_ = v___x_614_;
v_isShared_618_ = v_isSharedCheck_622_;
goto v_resetjp_616_;
}
else
{
lean_inc(v_a_615_);
lean_dec(v___x_614_);
v___x_617_ = lean_box(0);
v_isShared_618_ = v_isSharedCheck_622_;
goto v_resetjp_616_;
}
v_resetjp_616_:
{
lean_object* v___x_620_; 
if (v_isShared_618_ == 0)
{
v___x_620_ = v___x_617_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v_a_615_);
v___x_620_ = v_reuseFailAlloc_621_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
return v___x_620_;
}
}
}
else
{
lean_dec(v___x_606_);
v___y_586_ = v___y_579_;
v___y_587_ = v___y_580_;
goto v___jp_585_;
}
v___jp_585_:
{
uint8_t v___x_588_; 
v___x_588_ = l_Lean_Environment_contains(v_a_584_, v_declName_577_, v___x_582_);
if (v___x_588_ == 0)
{
lean_object* v___x_589_; 
lean_dec(v_a_584_);
lean_dec(v_declName_577_);
v___x_589_ = l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData(v_stx_578_, v___y_586_, v___y_587_);
return v___x_589_;
}
else
{
uint8_t v___x_590_; 
lean_inc(v_declName_577_);
v___x_590_ = l___private_Lean_Compiler_ExternAttr_0__Lean_canApplyExternAfterDeclaration(v_a_584_, v_declName_577_);
lean_dec(v_a_584_);
if (v___x_590_ == 0)
{
lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v_a_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_604_; 
v___x_591_ = lean_obj_once(&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_, &l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_);
v___x_592_ = l_Lean_MessageData_ofConstName(v_declName_577_, v___x_590_);
v___x_593_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_593_, 0, v___x_591_);
lean_ctor_set(v___x_593_, 1, v___x_592_);
v___x_594_ = lean_obj_once(&l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_, &l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_);
v___x_595_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_595_, 0, v___x_593_);
lean_ctor_set(v___x_595_, 1, v___x_594_);
v___x_596_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__0_spec__0___redArg(v___x_595_, v___y_586_, v___y_587_);
v_a_597_ = lean_ctor_get(v___x_596_, 0);
v_isSharedCheck_604_ = !lean_is_exclusive(v___x_596_);
if (v_isSharedCheck_604_ == 0)
{
v___x_599_ = v___x_596_;
v_isShared_600_ = v_isSharedCheck_604_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_a_597_);
lean_dec(v___x_596_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_604_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
lean_object* v___x_602_; 
if (v_isShared_600_ == 0)
{
v___x_602_ = v___x_599_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v_a_597_);
v___x_602_ = v_reuseFailAlloc_603_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
return v___x_602_;
}
}
}
else
{
lean_object* v___x_605_; 
lean_dec(v_declName_577_);
v___x_605_ = l___private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData(v_stx_578_, v___y_586_, v___y_587_);
return v___x_605_;
}
}
}
}
else
{
lean_object* v_a_623_; lean_object* v___x_625_; uint8_t v_isShared_626_; uint8_t v_isSharedCheck_630_; 
lean_dec(v_declName_577_);
v_a_623_ = lean_ctor_get(v___x_583_, 0);
v_isSharedCheck_630_ = !lean_is_exclusive(v___x_583_);
if (v_isSharedCheck_630_ == 0)
{
v___x_625_ = v___x_583_;
v_isShared_626_ = v_isSharedCheck_630_;
goto v_resetjp_624_;
}
else
{
lean_inc(v_a_623_);
lean_dec(v___x_583_);
v___x_625_ = lean_box(0);
v_isShared_626_ = v_isSharedCheck_630_;
goto v_resetjp_624_;
}
v_resetjp_624_:
{
lean_object* v___x_628_; 
if (v_isShared_626_ == 0)
{
v___x_628_ = v___x_625_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v_a_623_);
v___x_628_ = v_reuseFailAlloc_629_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
return v___x_628_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed(lean_object* v___f_631_, lean_object* v_declName_632_, lean_object* v_stx_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(v___f_631_, v_declName_632_, v_stx_633_, v___y_634_, v___y_635_);
lean_dec(v___y_635_);
lean_dec_ref(v___y_634_);
lean_dec(v_stx_633_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_664_; lean_object* v___x_665_; 
v___x_664_ = ((lean_object*)(l___private_Lean_Compiler_ExternAttr_0__Lean_initFn___closed__11_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_));
v___x_665_ = l_Lean_registerParametricAttribute___redArg(v___x_664_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2____boxed(lean_object* v_a_666_){
_start:
{
lean_object* v_res_667_; 
v_res_667_ = l___private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_();
return v_res_667_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_00_u03b1_668_, lean_object* v_x_669_, uint8_t v_isExporting_670_, lean_object* v___y_671_, lean_object* v___y_672_){
_start:
{
lean_object* v___x_674_; 
v___x_674_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_669_, v_isExporting_670_, v___y_671_, v___y_672_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_00_u03b1_675_, lean_object* v_x_676_, lean_object* v_isExporting_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_){
_start:
{
uint8_t v_isExporting_boxed_681_; lean_object* v_res_682_; 
v_isExporting_boxed_681_ = lean_unbox(v_isExporting_677_);
v_res_682_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0_spec__0(v_00_u03b1_675_, v_x_676_, v_isExporting_boxed_681_, v___y_678_, v___y_679_);
lean_dec(v___y_679_);
lean_dec_ref(v___y_678_);
return v_res_682_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_683_, lean_object* v_x_684_, uint8_t v_when_685_, lean_object* v___y_686_, lean_object* v___y_687_){
_start:
{
lean_object* v___x_689_; 
v___x_689_ = l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0___redArg(v_x_684_, v_when_685_, v___y_686_, v___y_687_);
return v___x_689_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_690_, lean_object* v_x_691_, lean_object* v_when_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
uint8_t v_when_boxed_696_; lean_object* v_res_697_; 
v_when_boxed_696_ = lean_unbox(v_when_692_);
v_res_697_ = l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2__spec__0(v_00_u03b1_690_, v_x_691_, v_when_boxed_696_, v___y_693_, v___y_694_);
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
return v_res_697_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExternAttrData_x3f(lean_object* v_env_698_, lean_object* v_n_699_){
_start:
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_700_ = lean_box(0);
v___x_701_ = l_Lean_externAttr;
v___x_702_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_698_, v_n_699_);
v___x_703_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_700_, v___x_701_, v_env_698_, v_n_699_, v___x_702_);
lean_dec(v___x_702_);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExternAttrData_x3f___boxed(lean_object* v_env_704_, lean_object* v_n_705_){
_start:
{
lean_object* v_res_706_; 
v_res_706_ = l_Lean_getExternAttrData_x3f(v_env_704_, v_n_705_);
lean_dec_ref(v_env_704_);
return v_res_706_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_parseOptNum(lean_object* v_pattern_707_, lean_object* v_it_708_, lean_object* v_r_709_){
_start:
{
lean_object* v_str_710_; lean_object* v_startInclusive_711_; lean_object* v_endExclusive_712_; lean_object* v___x_713_; uint8_t v_decide_714_; 
v_str_710_ = lean_ctor_get(v_pattern_707_, 0);
v_startInclusive_711_ = lean_ctor_get(v_pattern_707_, 1);
v_endExclusive_712_ = lean_ctor_get(v_pattern_707_, 2);
v___x_713_ = lean_nat_sub(v_endExclusive_712_, v_startInclusive_711_);
v_decide_714_ = lean_nat_dec_eq(v_it_708_, v___x_713_);
lean_dec(v___x_713_);
if (v_decide_714_ == 0)
{
lean_object* v___x_715_; uint32_t v_c_716_; uint32_t v___x_717_; uint8_t v___x_718_; 
v___x_715_ = lean_nat_add(v_startInclusive_711_, v_it_708_);
v_c_716_ = lean_string_utf8_get_fast(v_str_710_, v___x_715_);
v___x_717_ = 48;
v___x_718_ = lean_uint32_dec_le(v___x_717_, v_c_716_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; 
lean_dec(v___x_715_);
v___x_719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_719_, 0, v_it_708_);
lean_ctor_set(v___x_719_, 1, v_r_709_);
return v___x_719_;
}
else
{
uint32_t v___x_720_; uint8_t v___x_721_; 
v___x_720_ = 57;
v___x_721_ = lean_uint32_dec_le(v_c_716_, v___x_720_);
if (v___x_721_ == 0)
{
lean_object* v___x_722_; 
lean_dec(v___x_715_);
v___x_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_722_, 0, v_it_708_);
lean_ctor_set(v___x_722_, 1, v_r_709_);
return v___x_722_;
}
else
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; 
lean_dec(v_it_708_);
v___x_723_ = lean_string_utf8_next_fast(v_str_710_, v___x_715_);
lean_dec(v___x_715_);
v___x_724_ = lean_nat_sub(v___x_723_, v_startInclusive_711_);
v___x_725_ = lean_unsigned_to_nat(10u);
v___x_726_ = lean_nat_mul(v_r_709_, v___x_725_);
lean_dec(v_r_709_);
v___x_727_ = lean_uint32_to_nat(v_c_716_);
v___x_728_ = lean_unsigned_to_nat(48u);
v___x_729_ = lean_nat_sub(v___x_727_, v___x_728_);
lean_dec(v___x_727_);
v___x_730_ = lean_nat_add(v___x_726_, v___x_729_);
lean_dec(v___x_729_);
lean_dec(v___x_726_);
v_it_708_ = v___x_724_;
v_r_709_ = v___x_730_;
goto _start;
}
}
}
else
{
lean_object* v___x_732_; 
v___x_732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_732_, 0, v_it_708_);
lean_ctor_set(v___x_732_, 1, v_r_709_);
return v___x_732_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExternAttr_0__Lean_parseOptNum___boxed(lean_object* v_pattern_733_, lean_object* v_it_734_, lean_object* v_r_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l___private_Lean_Compiler_ExternAttr_0__Lean_parseOptNum(v_pattern_733_, v_it_734_, v_r_735_);
lean_dec_ref(v_pattern_733_);
return v_res_736_;
}
}
LEAN_EXPORT lean_object* l_Lean_expandExternPatternAux(lean_object* v_args_738_, lean_object* v_pattern_739_, lean_object* v_it_740_, lean_object* v_r_741_){
_start:
{
lean_object* v___x_742_; uint8_t v_decide_743_; 
v___x_742_ = lean_string_utf8_byte_size(v_pattern_739_);
v_decide_743_ = lean_nat_dec_eq(v_it_740_, v___x_742_);
if (v_decide_743_ == 0)
{
uint32_t v_c_744_; uint32_t v___x_745_; uint8_t v___x_746_; 
v_c_744_ = lean_string_utf8_get_fast(v_pattern_739_, v_it_740_);
v___x_745_ = 35;
v___x_746_ = lean_uint32_dec_eq(v_c_744_, v___x_745_);
if (v___x_746_ == 0)
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = lean_string_utf8_next_fast(v_pattern_739_, v_it_740_);
lean_dec(v_it_740_);
v___x_748_ = lean_string_push(v_r_741_, v_c_744_);
v_it_740_ = v___x_747_;
v_r_741_ = v___x_748_;
goto _start;
}
else
{
lean_object* v_it_u2081_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v_fst_754_; lean_object* v_snd_755_; lean_object* v___x_756_; lean_object* v_j_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; 
v_it_u2081_750_ = lean_string_utf8_next_fast(v_pattern_739_, v_it_740_);
lean_dec(v_it_740_);
lean_inc_ref(v_pattern_739_);
v___x_751_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_751_, 0, v_pattern_739_);
lean_ctor_set(v___x_751_, 1, v_it_u2081_750_);
lean_ctor_set(v___x_751_, 2, v___x_742_);
v___x_752_ = lean_unsigned_to_nat(0u);
v___x_753_ = l___private_Lean_Compiler_ExternAttr_0__Lean_parseOptNum(v___x_751_, v___x_752_, v___x_752_);
lean_dec_ref_known(v___x_751_, 3);
v_fst_754_ = lean_ctor_get(v___x_753_, 0);
lean_inc(v_fst_754_);
v_snd_755_ = lean_ctor_get(v___x_753_, 1);
lean_inc(v_snd_755_);
lean_dec_ref(v___x_753_);
v___x_756_ = lean_unsigned_to_nat(1u);
v_j_757_ = lean_nat_sub(v_snd_755_, v___x_756_);
lean_dec(v_snd_755_);
v___x_758_ = lean_nat_add(v_it_u2081_750_, v_fst_754_);
lean_dec(v_fst_754_);
v___x_759_ = ((lean_object*)(l_Lean_expandExternPatternAux___closed__0));
v___x_760_ = l_List_getD___redArg(v_args_738_, v_j_757_, v___x_759_);
v___x_761_ = lean_string_append(v_r_741_, v___x_760_);
lean_dec(v___x_760_);
v_it_740_ = v___x_758_;
v_r_741_ = v___x_761_;
goto _start;
}
}
else
{
lean_dec(v_it_740_);
lean_dec_ref(v_pattern_739_);
return v_r_741_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_expandExternPatternAux___boxed(lean_object* v_args_763_, lean_object* v_pattern_764_, lean_object* v_it_765_, lean_object* v_r_766_){
_start:
{
lean_object* v_res_767_; 
v_res_767_ = l_Lean_expandExternPatternAux(v_args_763_, v_pattern_764_, v_it_765_, v_r_766_);
lean_dec(v_args_763_);
return v_res_767_;
}
}
LEAN_EXPORT lean_object* l_Lean_expandExternPattern(lean_object* v_pattern_768_, lean_object* v_args_769_){
_start:
{
lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_770_ = lean_unsigned_to_nat(0u);
v___x_771_ = ((lean_object*)(l_Lean_expandExternPatternAux___closed__0));
v___x_772_ = l_Lean_expandExternPatternAux(v_args_769_, v_pattern_768_, v___x_770_, v___x_771_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_expandExternPattern___boxed(lean_object* v_pattern_773_, lean_object* v_args_774_){
_start:
{
lean_object* v_res_775_; 
v_res_775_ = l_Lean_expandExternPattern(v_pattern_773_, v_args_774_);
lean_dec(v_args_774_);
return v_res_775_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkSimpleFnCall_spec__0(lean_object* v_x_776_, lean_object* v_x_777_){
_start:
{
if (!lean_is_scalar(v_x_777_))
{
lean_object* v_head_778_; lean_object* v_tail_779_; lean_object* v___x_780_; 
v_head_778_ = lean_ctor_get(v_x_777_, 0);
v_tail_779_ = lean_ctor_get(v_x_777_, 1);
v___x_780_ = lean_string_append(v_x_776_, v_head_778_);
v_x_776_ = v___x_780_;
v_x_777_ = v_tail_779_;
goto _start;
}
else
{
return v_x_776_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkSimpleFnCall_spec__0___boxed(lean_object* v_x_782_, lean_object* v_x_783_){
_start:
{
lean_object* v_res_784_; 
v_res_784_ = l_List_foldl___at___00Lean_mkSimpleFnCall_spec__0(v_x_782_, v_x_783_);
lean_dec(v_x_783_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSimpleFnCall(lean_object* v_fn_788_, lean_object* v_args_789_){
_start:
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; 
v___x_790_ = ((lean_object*)(l_Lean_mkSimpleFnCall___closed__0));
v___x_791_ = lean_string_append(v_fn_788_, v___x_790_);
v___x_792_ = ((lean_object*)(l_Lean_expandExternPatternAux___closed__0));
v___x_793_ = ((lean_object*)(l_Lean_mkSimpleFnCall___closed__1));
v___x_794_ = l_List_intersperseTR___redArg(v___x_793_, v_args_789_);
v___x_795_ = l_List_foldl___at___00Lean_mkSimpleFnCall_spec__0(v___x_792_, v___x_794_);
lean_dec(v___x_794_);
v___x_796_ = lean_string_append(v___x_791_, v___x_795_);
lean_dec_ref(v___x_795_);
v___x_797_ = ((lean_object*)(l_Lean_mkSimpleFnCall___closed__2));
v___x_798_ = lean_string_append(v___x_796_, v___x_797_);
return v___x_798_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_backend(lean_object* v_x_799_){
_start:
{
if (lean_obj_tag(v_x_799_) == 3)
{
lean_object* v___x_800_; 
v___x_800_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__3));
return v___x_800_;
}
else
{
lean_object* v_backend_801_; 
v_backend_801_ = lean_ctor_get(v_x_799_, 0);
lean_inc(v_backend_801_);
return v_backend_801_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ExternEntry_backend___boxed(lean_object* v_x_802_){
_start:
{
lean_object* v_res_803_; 
v_res_803_ = l_Lean_ExternEntry_backend(v_x_802_);
lean_dec(v_x_802_);
return v_res_803_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_getExternEntryForAux_spec__0(lean_object* v_backend_804_, lean_object* v_x_805_){
_start:
{
if (!lean_is_scalar(v_x_805_))
{
lean_object* v_head_807_; lean_object* v_tail_808_; lean_object* v___x_809_; lean_object* v___x_810_; uint8_t v___x_811_; 
v_head_807_ = lean_ctor_get(v_x_805_, 0);
v_tail_808_ = lean_ctor_get(v_x_805_, 1);
v___x_809_ = l_Lean_ExternEntry_backend(v_head_807_);
v___x_810_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__3));
v___x_811_ = lean_name_eq(v___x_809_, v___x_810_);
if (v___x_811_ == 0)
{
uint8_t v___x_812_; 
v___x_812_ = lean_name_eq(v___x_809_, v_backend_804_);
lean_dec(v___x_809_);
if (v___x_812_ == 0)
{
v_x_805_ = v_tail_808_;
goto _start;
}
else
{
lean_object* v___x_814_; 
lean_inc(v_head_807_);
v___x_814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_814_, 0, v_head_807_);
return v___x_814_;
}
}
else
{
lean_object* v___x_815_; 
lean_dec(v___x_809_);
lean_inc(v_head_807_);
v___x_815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_815_, 0, v_head_807_);
return v___x_815_;
}
}
else
{
lean_object* v___x_806_; 
v___x_806_ = lean_box(0);
return v___x_806_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_getExternEntryForAux_spec__0___boxed(lean_object* v_backend_816_, lean_object* v_x_817_){
_start:
{
lean_object* v_res_818_; 
v_res_818_ = l_List_find_x3f___at___00Lean_getExternEntryForAux_spec__0(v_backend_816_, v_x_817_);
lean_dec(v_x_817_);
lean_dec(v_backend_816_);
return v_res_818_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExternEntryForAux(lean_object* v_backend_819_, lean_object* v_entries_820_){
_start:
{
lean_object* v___x_821_; 
v___x_821_ = l_List_find_x3f___at___00Lean_getExternEntryForAux_spec__0(v_backend_819_, v_entries_820_);
return v___x_821_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExternEntryForAux___boxed(lean_object* v_backend_822_, lean_object* v_entries_823_){
_start:
{
lean_object* v_res_824_; 
v_res_824_ = l_Lean_getExternEntryForAux(v_backend_822_, v_entries_823_);
lean_dec(v_entries_823_);
lean_dec(v_backend_822_);
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExternEntryFor(lean_object* v_d_825_, lean_object* v_backend_826_){
_start:
{
lean_object* v___x_827_; 
v___x_827_ = l_List_find_x3f___at___00Lean_getExternEntryForAux_spec__0(v_backend_826_, v_d_825_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExternEntryFor___boxed(lean_object* v_d_828_, lean_object* v_backend_829_){
_start:
{
lean_object* v_res_830_; 
v_res_830_ = l_Lean_getExternEntryFor(v_d_828_, v_backend_829_);
lean_dec(v_backend_829_);
lean_dec(v_d_828_);
return v_res_830_;
}
}
LEAN_EXPORT uint8_t l_Lean_isExtern(lean_object* v_env_831_, lean_object* v_fn_832_){
_start:
{
lean_object* v___x_833_; 
v___x_833_ = l_Lean_getExternAttrData_x3f(v_env_831_, v_fn_832_);
if (!lean_is_scalar(v___x_833_))
{
uint8_t v___x_835_; 
lean_dec_ref_known(v___x_833_, 1);
v___x_835_ = 1;
return v___x_835_;
}
else
{
uint8_t v___x_834_; 
v___x_834_ = 0;
return v___x_834_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isExtern___boxed(lean_object* v_env_836_, lean_object* v_fn_837_){
_start:
{
uint8_t v_res_838_; lean_object* v_r_839_; 
v_res_838_ = l_Lean_isExtern(v_env_836_, v_fn_837_);
lean_dec_ref(v_env_836_);
v_r_839_ = lean_box(v_res_838_);
return v_r_839_;
}
}
LEAN_EXPORT uint8_t l_Lean_isExternC(lean_object* v_env_840_, lean_object* v_fn_841_){
_start:
{
lean_object* v___x_842_; 
v___x_842_ = l_Lean_getExternAttrData_x3f(v_env_840_, v_fn_841_);
if (lean_obj_tag(v___x_842_) == 1)
{
lean_object* v_val_843_; 
v_val_843_ = lean_ctor_get(v___x_842_, 0);
lean_inc(v_val_843_);
lean_dec_ref_known(v___x_842_, 1);
if (lean_obj_tag(v_val_843_) == 1)
{
lean_object* v_head_844_; 
v_head_844_ = lean_ctor_get(v_val_843_, 0);
if (lean_obj_tag(v_head_844_) == 2)
{
lean_object* v_backend_845_; 
v_backend_845_ = lean_ctor_get(v_head_844_, 0);
lean_inc(v_backend_845_);
if (lean_obj_tag(v_backend_845_) == 1)
{
lean_object* v_pre_846_; 
v_pre_846_ = lean_ctor_get(v_backend_845_, 0);
if (lean_obj_tag(v_pre_846_) == 0)
{
lean_object* v_tail_847_; lean_object* v_str_848_; lean_object* v___x_849_; uint8_t v___x_850_; 
v_tail_847_ = lean_ctor_get(v_val_843_, 1);
lean_inc(v_tail_847_);
lean_dec_ref_known(v_val_843_, 2);
v_str_848_ = lean_ctor_get(v_backend_845_, 1);
lean_inc_ref(v_str_848_);
lean_dec_ref_known(v_backend_845_, 2);
v___x_849_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_ExternAttr_0__Lean_syntaxToExternAttrData_spec__1___closed__2));
v___x_850_ = lean_string_dec_eq(v_str_848_, v___x_849_);
lean_dec_ref(v_str_848_);
if (v___x_850_ == 0)
{
lean_dec(v_tail_847_);
return v___x_850_;
}
else
{
if (lean_obj_tag(v_tail_847_) == 0)
{
return v___x_850_;
}
else
{
uint8_t v___x_851_; 
lean_dec(v_tail_847_);
v___x_851_ = 0;
return v___x_851_;
}
}
}
else
{
uint8_t v___x_852_; 
lean_dec_ref_known(v_backend_845_, 2);
lean_dec_ref_known(v_val_843_, 2);
v___x_852_ = 0;
return v___x_852_;
}
}
else
{
uint8_t v___x_853_; 
lean_dec(v_backend_845_);
lean_dec_ref_known(v_val_843_, 2);
v___x_853_ = 0;
return v___x_853_;
}
}
else
{
uint8_t v___x_854_; 
lean_dec_ref_known(v_val_843_, 2);
v___x_854_ = 0;
return v___x_854_;
}
}
else
{
uint8_t v___x_855_; 
lean_dec(v_val_843_);
v___x_855_ = 0;
return v___x_855_;
}
}
else
{
uint8_t v___x_856_; 
lean_dec(v___x_842_);
v___x_856_ = 0;
return v___x_856_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isExternC___boxed(lean_object* v_env_857_, lean_object* v_fn_858_){
_start:
{
uint8_t v_res_859_; lean_object* v_r_860_; 
v_res_859_ = l_Lean_isExternC(v_env_857_, v_fn_858_);
lean_dec_ref(v_env_857_);
v_r_860_ = lean_box(v_res_859_);
return v_r_860_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExternNameFor(lean_object* v_env_861_, lean_object* v_backend_862_, lean_object* v_fn_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l_Lean_getExternAttrData_x3f(v_env_861_, v_fn_863_);
if (!lean_is_scalar(v___x_864_))
{
lean_object* v_val_866_; lean_object* v___x_867_; 
v_val_866_ = lean_ctor_get(v___x_864_, 0);
lean_inc(v_val_866_);
lean_dec_ref_known(v___x_864_, 1);
v___x_867_ = l_List_find_x3f___at___00Lean_getExternEntryForAux_spec__0(v_backend_862_, v_val_866_);
lean_dec(v_val_866_);
if (!lean_is_scalar(v___x_867_))
{
lean_object* v_val_869_; lean_object* v___x_871_; uint8_t v_isShared_872_; uint8_t v_isSharedCheck_878_; 
v_val_869_ = lean_ctor_get(v___x_867_, 0);
v_isSharedCheck_878_ = !lean_is_exclusive(v___x_867_);
if (v_isSharedCheck_878_ == 0)
{
v___x_871_ = v___x_867_;
v_isShared_872_ = v_isSharedCheck_878_;
goto v_resetjp_870_;
}
else
{
lean_inc(v_val_869_);
lean_dec(v___x_867_);
v___x_871_ = lean_box(0);
v_isShared_872_ = v_isSharedCheck_878_;
goto v_resetjp_870_;
}
v_resetjp_870_:
{
if (lean_obj_tag(v_val_869_) == 2)
{
lean_object* v_fn_873_; lean_object* v___x_875_; 
v_fn_873_ = lean_ctor_get(v_val_869_, 1);
lean_inc_ref(v_fn_873_);
lean_dec_ref_known(v_val_869_, 2);
if (v_isShared_872_ == 0)
{
lean_ctor_set(v___x_871_, 0, v_fn_873_);
v___x_875_ = v___x_871_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v_fn_873_);
v___x_875_ = v_reuseFailAlloc_876_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
return v___x_875_;
}
}
else
{
lean_object* v___x_877_; 
lean_del_object(v___x_871_);
lean_dec(v_val_869_);
v___x_877_ = lean_box(0);
return v___x_877_;
}
}
}
else
{
lean_object* v___x_868_; 
v___x_868_ = lean_box(0);
return v___x_868_;
}
}
else
{
lean_object* v___x_865_; 
v___x_865_ = lean_box(0);
return v___x_865_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getExternNameFor___boxed(lean_object* v_env_879_, lean_object* v_backend_880_, lean_object* v_fn_881_){
_start:
{
lean_object* v_res_882_; 
v_res_882_ = l_Lean_getExternNameFor(v_env_879_, v_backend_880_, v_fn_881_);
lean_dec(v_backend_880_);
lean_dec_ref(v_env_879_);
return v_res_882_;
}
}
lean_object* runtime_initialize_Lean_ProjFns(uint8_t builtin);
lean_object* runtime_initialize_Lean_Attributes(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Order(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Order_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_ExternAttr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_ProjFns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Order_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instInhabitedExternAttrData_default = _init_l_Lean_instInhabitedExternAttrData_default();
lean_mark_persistent(l_Lean_instInhabitedExternAttrData_default);
l_Lean_instInhabitedExternAttrData = _init_l_Lean_instInhabitedExternAttrData();
lean_mark_persistent(l_Lean_instInhabitedExternAttrData);
res = l___private_Lean_Compiler_ExternAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExternAttr_374741994____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_externAttr = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_externAttr);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_ExternAttr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_ProjFns(uint8_t builtin);
lean_object* initialize_Lean_Attributes(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Order(uint8_t builtin);
lean_object* initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* initialize_Init_Data_Order_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_ExternAttr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_ProjFns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Order_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_ExternAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_ExternAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_ExternAttr(builtin);
}
#ifdef __cplusplus
}
#endif
