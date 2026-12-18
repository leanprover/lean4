// Lean compiler output
// Module: Lean.Expr
// Imports: public import Init.Data.Hashable public import Init.System.IO public import Lean.Data.LBool public import Lean.Level import Init.Omega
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
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint64_t l_Lean_Level_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint32_t lean_uint64_to_uint32(uint64_t);
uint8_t l_Lean_Level_hasMVar(lean_object*);
uint8_t l_Lean_Level_hasParam(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_land(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
uint8_t lean_uint64_to_uint8(uint64_t);
uint32_t lean_uint8_to_uint32(uint8_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_uint32_to_nat(uint32_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint32_t lean_uint32_mix_hash(uint32_t, uint32_t);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint64_t lean_string_hash(lean_object*);
uint64_t lean_byte_array_hash(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_KVMap_insert(lean_object*, lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_uint8_to_nat(uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
uint8_t lean_byte_array_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
lean_object* l_Lean_instReprLevel_repr(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
lean_object* l_String_quote(lean_object*);
lean_object* l_ByteArray_quote(lean_object*);
lean_object* l_Lean_instReprKVMap_repr___redArg(lean_object*);
lean_object* lean_io_getenv(lean_object*);
uint8_t lean_internal_is_stage0(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_KVMap_size(lean_object*);
uint8_t l_Lean_KVMap_getBool(lean_object*, lean_object*, uint8_t);
uint64_t lean_uint32_to_uint64(uint32_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFreshId___redArg(lean_object*, lean_object*);
lean_object* l_Lean_KVMap_find(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* l_Std_TreeSet_ofList___redArg(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint8_t lean_sarray_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_TreeSet_ofArray___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_KVMap_empty;
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_ptrEqList___redArg(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Lean_Name_reprPrec___boxed(lean_object*, lean_object*);
lean_object* l_UInt64_decEq___boxed(lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Expr_0__Lean_initFn_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Expr_0__Lean_initFn_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_initFn___closed__0_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "LEAN_BOOTSTRAP_UPPERCASE_RELATIONS"};
static const lean_object* l___private_Lean_Expr_0__Lean_initFn___closed__0_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Expr_0__Lean_initFn___closed__0_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_initFn___closed__1_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_Expr_0__Lean_initFn___closed__1_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Expr_0__Lean_initFn___closed__2_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "1"};
static const lean_object* l___private_Lean_Expr_0__Lean_initFn___closed__2_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Expr_0__Lean_initFn___closed__2_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_initFn___closed__3_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Expr_0__Lean_initFn___closed__2_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Expr_0__Lean_initFn___closed__3_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Expr_0__Lean_initFn___closed__3_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_initFn_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_initFn_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_bootstrapUppercaseRelations;
static const lean_string_object l_Lean_bootstrapRelationName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l_Lean_bootstrapRelationName___closed__0 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__0_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l_Lean_bootstrapRelationName___closed__1 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__1_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "GT"};
static const lean_object* l_Lean_bootstrapRelationName___closed__2 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__2_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "GE"};
static const lean_object* l_Lean_bootstrapRelationName___closed__3 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__3_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Dvd"};
static const lean_object* l_Lean_bootstrapRelationName___closed__4 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__4_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Membership"};
static const lean_object* l_Lean_bootstrapRelationName___closed__5 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__5_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l_Lean_bootstrapRelationName___closed__6 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__6_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "instGetElemNatBoolLt"};
static const lean_object* l_Lean_bootstrapRelationName___closed__7 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__7_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "instGetElemNatBoolLT"};
static const lean_object* l_Lean_bootstrapRelationName___closed__8 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__8_value;
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_bootstrapRelationName___closed__6_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_bootstrapRelationName___closed__9_value_aux_0),((lean_object*)&l_Lean_bootstrapRelationName___closed__8_value),LEAN_SCALAR_PTR_LITERAL(64, 98, 182, 147, 154, 215, 49, 73)}};
static const lean_object* l_Lean_bootstrapRelationName___closed__9 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__9_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mem"};
static const lean_object* l_Lean_bootstrapRelationName___closed__10 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__10_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Mem"};
static const lean_object* l_Lean_bootstrapRelationName___closed__11 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__11_value;
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_bootstrapRelationName___closed__5_value),LEAN_SCALAR_PTR_LITERAL(205, 217, 109, 94, 255, 55, 82, 109)}};
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_bootstrapRelationName___closed__12_value_aux_0),((lean_object*)&l_Lean_bootstrapRelationName___closed__11_value),LEAN_SCALAR_PTR_LITERAL(48, 85, 213, 46, 236, 217, 112, 49)}};
static const lean_object* l_Lean_bootstrapRelationName___closed__12 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__12_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "dvd"};
static const lean_object* l_Lean_bootstrapRelationName___closed__13 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__13_value;
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_bootstrapRelationName___closed__4_value),LEAN_SCALAR_PTR_LITERAL(255, 71, 229, 107, 63, 192, 93, 62)}};
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_bootstrapRelationName___closed__14_value_aux_0),((lean_object*)&l_Lean_bootstrapRelationName___closed__4_value),LEAN_SCALAR_PTR_LITERAL(19, 94, 224, 186, 223, 46, 39, 124)}};
static const lean_object* l_Lean_bootstrapRelationName___closed__14 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__14_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ge"};
static const lean_object* l_Lean_bootstrapRelationName___closed__15 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__15_value;
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_bootstrapRelationName___closed__3_value),LEAN_SCALAR_PTR_LITERAL(74, 169, 4, 72, 62, 21, 91, 24)}};
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_bootstrapRelationName___closed__16_value_aux_0),((lean_object*)&l_Lean_bootstrapRelationName___closed__3_value),LEAN_SCALAR_PTR_LITERAL(79, 93, 17, 133, 16, 225, 181, 92)}};
static const lean_object* l_Lean_bootstrapRelationName___closed__16 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__16_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "gt"};
static const lean_object* l_Lean_bootstrapRelationName___closed__17 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__17_value;
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_bootstrapRelationName___closed__2_value),LEAN_SCALAR_PTR_LITERAL(240, 16, 15, 58, 66, 186, 138, 31)}};
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_bootstrapRelationName___closed__18_value_aux_0),((lean_object*)&l_Lean_bootstrapRelationName___closed__2_value),LEAN_SCALAR_PTR_LITERAL(151, 173, 45, 24, 41, 37, 16, 211)}};
static const lean_object* l_Lean_bootstrapRelationName___closed__18 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__18_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l_Lean_bootstrapRelationName___closed__19 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__19_value;
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_bootstrapRelationName___closed__1_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_bootstrapRelationName___closed__20_value_aux_0),((lean_object*)&l_Lean_bootstrapRelationName___closed__1_value),LEAN_SCALAR_PTR_LITERAL(227, 193, 161, 244, 146, 108, 109, 87)}};
static const lean_object* l_Lean_bootstrapRelationName___closed__20 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__20_value;
static const lean_string_object l_Lean_bootstrapRelationName___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l_Lean_bootstrapRelationName___closed__21 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__21_value;
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_bootstrapRelationName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l_Lean_bootstrapRelationName___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_bootstrapRelationName___closed__22_value_aux_0),((lean_object*)&l_Lean_bootstrapRelationName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(183, 169, 243, 38, 173, 103, 220, 60)}};
static const lean_object* l_Lean_bootstrapRelationName___closed__22 = (const lean_object*)&l_Lean_bootstrapRelationName___closed__22_value;
LEAN_EXPORT lean_object* l_Lean_bootstrapRelationName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_bootstrapRelationName___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_natVal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_natVal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_strVal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_strVal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_byteArrayVal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_byteArrayVal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_instInhabitedLiteral_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_instInhabitedLiteral_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedLiteral_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedLiteral_default = (const lean_object*)&l_Lean_instInhabitedLiteral_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedLiteral = (const lean_object*)&l_Lean_instInhabitedLiteral_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_instBEqLiteral_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqLiteral_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqLiteral___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqLiteral_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqLiteral___closed__0 = (const lean_object*)&l_Lean_instBEqLiteral___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqLiteral = (const lean_object*)&l_Lean_instBEqLiteral___closed__0_value;
static const lean_string_object l_Lean_instReprLiteral_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Literal.natVal"};
static const lean_object* l_Lean_instReprLiteral_repr___closed__0 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__0_value;
static const lean_ctor_object l_Lean_instReprLiteral_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLiteral_repr___closed__0_value)}};
static const lean_object* l_Lean_instReprLiteral_repr___closed__1 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__1_value;
static const lean_ctor_object l_Lean_instReprLiteral_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLiteral_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLiteral_repr___closed__2 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__2_value;
static lean_once_cell_t l_Lean_instReprLiteral_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLiteral_repr___closed__3;
static lean_once_cell_t l_Lean_instReprLiteral_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLiteral_repr___closed__4;
static const lean_string_object l_Lean_instReprLiteral_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Literal.strVal"};
static const lean_object* l_Lean_instReprLiteral_repr___closed__5 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__5_value;
static const lean_ctor_object l_Lean_instReprLiteral_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLiteral_repr___closed__5_value)}};
static const lean_object* l_Lean_instReprLiteral_repr___closed__6 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__6_value;
static const lean_ctor_object l_Lean_instReprLiteral_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLiteral_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLiteral_repr___closed__7 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__7_value;
static const lean_string_object l_Lean_instReprLiteral_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Literal.byteArrayVal"};
static const lean_object* l_Lean_instReprLiteral_repr___closed__8 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__8_value;
static const lean_ctor_object l_Lean_instReprLiteral_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLiteral_repr___closed__8_value)}};
static const lean_object* l_Lean_instReprLiteral_repr___closed__9 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__9_value;
static const lean_ctor_object l_Lean_instReprLiteral_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLiteral_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLiteral_repr___closed__10 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_instReprLiteral_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprLiteral_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprLiteral___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprLiteral_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprLiteral___closed__0 = (const lean_object*)&l_Lean_instReprLiteral___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprLiteral = (const lean_object*)&l_Lean_instReprLiteral___closed__0_value;
uint64_t lean_nat_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_natHash___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lean_Literal_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableLiteral___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Literal_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableLiteral___closed__0 = (const lean_object*)&l_Lean_instHashableLiteral___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableLiteral = (const lean_object*)&l_Lean_instHashableLiteral___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Literal_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_lt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instLTLiteral;
LEAN_EXPORT uint8_t l_Lean_instDecidableLtLiteral(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instDecidableLtLiteral___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instInhabitedBinderInfo_default;
LEAN_EXPORT uint8_t l_Lean_instInhabitedBinderInfo;
LEAN_EXPORT uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_instBEqBinderInfo_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqBinderInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqBinderInfo_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqBinderInfo___closed__0 = (const lean_object*)&l_Lean_instBEqBinderInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqBinderInfo = (const lean_object*)&l_Lean_instBEqBinderInfo___closed__0_value;
static const lean_string_object l_Lean_instReprBinderInfo_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.BinderInfo.default"};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__0 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__0_value;
static const lean_ctor_object l_Lean_instReprBinderInfo_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprBinderInfo_repr___closed__0_value)}};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__1 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__1_value;
static const lean_string_object l_Lean_instReprBinderInfo_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.BinderInfo.implicit"};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__2 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__2_value;
static const lean_ctor_object l_Lean_instReprBinderInfo_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprBinderInfo_repr___closed__2_value)}};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__3 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__3_value;
static const lean_string_object l_Lean_instReprBinderInfo_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.BinderInfo.strictImplicit"};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__4 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__4_value;
static const lean_ctor_object l_Lean_instReprBinderInfo_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprBinderInfo_repr___closed__4_value)}};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__5 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__5_value;
static const lean_string_object l_Lean_instReprBinderInfo_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.BinderInfo.instImplicit"};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__6 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__6_value;
static const lean_ctor_object l_Lean_instReprBinderInfo_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprBinderInfo_repr___closed__6_value)}};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__7 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_instReprBinderInfo_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprBinderInfo_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprBinderInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprBinderInfo_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprBinderInfo___closed__0 = (const lean_object*)&l_Lean_instReprBinderInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprBinderInfo = (const lean_object*)&l_Lean_instReprBinderInfo___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_BinderInfo_hash(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_hash___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isExplicit(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isExplicit___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableBinderInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_BinderInfo_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableBinderInfo___closed__0 = (const lean_object*)&l_Lean_instHashableBinderInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableBinderInfo = (const lean_object*)&l_Lean_instHashableBinderInfo___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isInstImplicit(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isInstImplicit___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isImplicit(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isImplicit___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isStrictImplicit(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isStrictImplicit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MData_empty;
LEAN_EXPORT uint64_t l_Lean_instInhabitedData__1___aux__1;
LEAN_EXPORT uint64_t l_Lean_instInhabitedData__1;
LEAN_EXPORT uint32_t l_Lean_Expr_Data_hash(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instBEqData__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_UInt64_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqData__1___closed__0 = (const lean_object*)&l_Lean_instBEqData__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqData__1 = (const lean_object*)&l_Lean_instBEqData__1___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Expr_Data_approxDepth(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_approxDepth___boxed(lean_object*);
LEAN_EXPORT uint32_t l_Lean_Expr_Data_looseBVarRange(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_looseBVarRange___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasFVar(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasFVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasExprMVar(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasExprMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasLevelMVar(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasLevelMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasLevelParam(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasLevelParam___boxed(lean_object*);
uint64_t lean_uint8_to_uint64(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_toUInt64___boxed(lean_object*);
uint64_t lean_expr_mk_data(uint32_t, lean_object*, uint32_t, uint8_t, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_mkData___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_expr_mk_app_data(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppData___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Expr_mkDataForBinder(uint32_t, lean_object*, uint32_t, uint8_t, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_mkDataForBinder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Expr_mkDataForLet(uint32_t, lean_object*, uint32_t, uint8_t, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_mkDataForLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = " (hasLevelMVar := "};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__0 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__0_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__1 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__1_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__2 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__2_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = " (hasExprMVar := "};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__3 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__3_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = " (hasFVar := "};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__4 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__4_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = " (approxDepth := "};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__5 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__5_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Expr.mkData "};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__6 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__6_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = " (looseBVarRange := "};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__7 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_instReprData__1___lam__0(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprData__1___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprData__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprData__1___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprData__1___closed__0 = (const lean_object*)&l_Lean_instReprData__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprData__1 = (const lean_object*)&l_Lean_instReprData__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarId_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarId;
LEAN_EXPORT uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqFVarId_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqFVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqFVarId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqFVarId___closed__0 = (const lean_object*)&l_Lean_instBEqFVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqFVarId = (const lean_object*)&l_Lean_instBEqFVarId___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instHashableFVarId_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableFVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableFVarId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableFVarId___closed__0 = (const lean_object*)&l_Lean_instHashableFVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableFVarId = (const lean_object*)&l_Lean_instHashableFVarId___closed__0_value;
static const lean_closure_object l_Lean_instReprFVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_reprPrec___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprFVarId___closed__0 = (const lean_object*)&l_Lean_instReprFVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprFVarId = (const lean_object*)&l_Lean_instReprFVarId___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdSet;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdSet;
static const lean_closure_object l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0 = (const lean_object*)&l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instSingletonFVarIdFVarIdSet___aux__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instSingletonFVarIdFVarIdSet___lam__0(lean_object*);
static const lean_closure_object l_Lean_instSingletonFVarIdFVarIdSet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instSingletonFVarIdFVarIdSet___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instSingletonFVarIdFVarIdSet___closed__0 = (const lean_object*)&l_Lean_instSingletonFVarIdFVarIdSet___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instSingletonFVarIdFVarIdSet = (const lean_object*)&l_Lean_instSingletonFVarIdFVarIdSet___closed__0_value;
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_union(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofList(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofList___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofArray(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofArray___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0;
static lean_once_cell_t l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdHashSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdHashSet;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdHashSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdHashSet;
LEAN_EXPORT lean_object* l_Lean_FVarIdMap_insert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdMap_insert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarId_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarId;
LEAN_EXPORT uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqMVarId_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqMVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqMVarId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqMVarId___closed__0 = (const lean_object*)&l_Lean_instBEqMVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqMVarId = (const lean_object*)&l_Lean_instBEqMVarId___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instHashableMVarId_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableMVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableMVarId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableMVarId___closed__0 = (const lean_object*)&l_Lean_instHashableMVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableMVarId = (const lean_object*)&l_Lean_instHashableMVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprMVarId = (const lean_object*)&l_Lean_instReprFVarId___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdSet;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdSet;
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_insert(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofList(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofList___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofArray(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofArray___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdMap_insert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdMap_insert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bvar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bvar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_fvar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_fvar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mvar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mvar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_sort_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_sort_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_const_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_const_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lam_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lam_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallE_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallE_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letE_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letE_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lit_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lit_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mdata_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mdata_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_proj_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_proj_elim(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_expr_data(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_data___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_casesOn___override___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_casesOn___override(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bvar___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_fvar___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mvar___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_sort___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_lam___override___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_forallE___override___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_letE___override___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lit___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Expr_const___override_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Expr_const___override_spec__5___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Expr_const___override_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Expr_const___override_spec__6___boxed(lean_object*);
LEAN_EXPORT uint64_t l_List_foldl___at___00Lean_Expr_const___override_spec__4(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Expr_const___override_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__0 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__0_value)}};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__1 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__1_value;
static const lean_string_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__2 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__2_value;
static const lean_string_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__3 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__3_value;
static const lean_ctor_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__3_value)}};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__4 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__4_value;
static const lean_ctor_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__5 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__5_value;
static const lean_string_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__6 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__6_value;
static lean_once_cell_t l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7;
static lean_once_cell_t l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8;
static const lean_ctor_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__2_value)}};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__9 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__9_value;
static const lean_ctor_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__6_value)}};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__10 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__10_value;
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(lean_object*);
static const lean_string_object l_Lean_instReprExpr_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Expr.bvar"};
static const lean_object* l_Lean_instReprExpr_repr___closed__0 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__0_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__0_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__1 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__1_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__2 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__2_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Expr.fvar"};
static const lean_object* l_Lean_instReprExpr_repr___closed__3 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__3_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__3_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__4 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__4_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__5 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__5_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Expr.mvar"};
static const lean_object* l_Lean_instReprExpr_repr___closed__6 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__6_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__6_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__7 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__7_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__7_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__8 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__8_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Expr.sort"};
static const lean_object* l_Lean_instReprExpr_repr___closed__9 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__9_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__9_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__10 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__10_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__10_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__11 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__11_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lean.Expr.const"};
static const lean_object* l_Lean_instReprExpr_repr___closed__12 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__12_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__12_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__13 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__13_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__13_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__14 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__14_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.Expr.app"};
static const lean_object* l_Lean_instReprExpr_repr___closed__15 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__15_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__15_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__16 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__16_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__16_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__17 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__17_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.Expr.lam"};
static const lean_object* l_Lean_instReprExpr_repr___closed__18 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__18_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__18_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__19 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__19_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__19_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__20 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__20_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Expr.forallE"};
static const lean_object* l_Lean_instReprExpr_repr___closed__21 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__21_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__21_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__22 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__22_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__22_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__23 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__23_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Expr.letE"};
static const lean_object* l_Lean_instReprExpr_repr___closed__24 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__24_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__24_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__25 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__25_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__25_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__26 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__26_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.Expr.lit"};
static const lean_object* l_Lean_instReprExpr_repr___closed__27 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__27_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__27_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__28 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__28_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__28_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__29 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__29_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lean.Expr.mdata"};
static const lean_object* l_Lean_instReprExpr_repr___closed__30 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__30_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__30_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__31 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__31_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__31_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__32 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__32_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Expr.proj"};
static const lean_object* l_Lean_instReprExpr_repr___closed__33 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__33_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__33_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__34 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__34_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__34_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__35 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__35_value;
LEAN_EXPORT lean_object* l_Lean_instReprExpr_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprExpr_repr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprExpr_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprExpr___closed__0 = (const lean_object*)&l_Lean_instReprExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprExpr = (const lean_object*)&l_Lean_instReprExpr___closed__0_value;
static const lean_string_object l_Lean_instInhabitedExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_instInhabitedExpr___closed__0 = (const lean_object*)&l_Lean_instInhabitedExpr___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_instInhabitedExpr___closed__1 = (const lean_object*)&l_Lean_instInhabitedExpr___closed__1_value;
static lean_once_cell_t l_Lean_instInhabitedExpr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedExpr___closed__2;
LEAN_EXPORT lean_object* l_Lean_instInhabitedExpr;
static const lean_string_object l_Lean_Expr_ctorName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "bvar"};
static const lean_object* l_Lean_Expr_ctorName___closed__0 = (const lean_object*)&l_Lean_Expr_ctorName___closed__0_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "fvar"};
static const lean_object* l_Lean_Expr_ctorName___closed__1 = (const lean_object*)&l_Lean_Expr_ctorName___closed__1_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "mvar"};
static const lean_object* l_Lean_Expr_ctorName___closed__2 = (const lean_object*)&l_Lean_Expr_ctorName___closed__2_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "sort"};
static const lean_object* l_Lean_Expr_ctorName___closed__3 = (const lean_object*)&l_Lean_Expr_ctorName___closed__3_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "const"};
static const lean_object* l_Lean_Expr_ctorName___closed__4 = (const lean_object*)&l_Lean_Expr_ctorName___closed__4_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Lean_Expr_ctorName___closed__5 = (const lean_object*)&l_Lean_Expr_ctorName___closed__5_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lam"};
static const lean_object* l_Lean_Expr_ctorName___closed__6 = (const lean_object*)&l_Lean_Expr_ctorName___closed__6_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "forallE"};
static const lean_object* l_Lean_Expr_ctorName___closed__7 = (const lean_object*)&l_Lean_Expr_ctorName___closed__7_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "letE"};
static const lean_object* l_Lean_Expr_ctorName___closed__8 = (const lean_object*)&l_Lean_Expr_ctorName___closed__8_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lit"};
static const lean_object* l_Lean_Expr_ctorName___closed__9 = (const lean_object*)&l_Lean_Expr_ctorName___closed__9_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "mdata"};
static const lean_object* l_Lean_Expr_ctorName___closed__10 = (const lean_object*)&l_Lean_Expr_ctorName___closed__10_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "proj"};
static const lean_object* l_Lean_Expr_ctorName___closed__11 = (const lean_object*)&l_Lean_Expr_ctorName___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Expr_ctorName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ctorName___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lean_Expr_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Expr_instHashable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_instHashable___closed__0 = (const lean_object*)&l_Lean_Expr_instHashable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Expr_instHashable = (const lean_object*)&l_Lean_Expr_instHashable___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Expr_hasFVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasFVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasExprMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasLevelMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasLevelParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelParam___boxed(lean_object*);
LEAN_EXPORT uint32_t l_Lean_Expr_approxDepth(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_approxDepth___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRange(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRange___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_binderInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_binderInfo___boxed(lean_object*);
LEAN_EXPORT uint64_t lean_expr_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hashEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_expr_has_fvar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasFVarEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_expr_has_expr_mvar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasExprMVarEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_expr_has_level_mvar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelMVarEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_expr_has_level_param(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelParamEx___boxed(lean_object*);
LEAN_EXPORT uint32_t lean_expr_loose_bvar_range(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRangeEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_expr_binder_info(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_binderInfoEx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkConst(lean_object*, lean_object*);
static const lean_string_object l_Lean_Literal_type___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Literal_type___closed__0 = (const lean_object*)&l_Lean_Literal_type___closed__0_value;
static const lean_ctor_object l_Lean_Literal_type___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Literal_type___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Literal_type___closed__1 = (const lean_object*)&l_Lean_Literal_type___closed__1_value;
static lean_once_cell_t l_Lean_Literal_type___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Literal_type___closed__2;
static const lean_string_object l_Lean_Literal_type___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "String"};
static const lean_object* l_Lean_Literal_type___closed__3 = (const lean_object*)&l_Lean_Literal_type___closed__3_value;
static const lean_ctor_object l_Lean_Literal_type___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Literal_type___closed__3_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_object* l_Lean_Literal_type___closed__4 = (const lean_object*)&l_Lean_Literal_type___closed__4_value;
static lean_once_cell_t l_Lean_Literal_type___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Literal_type___closed__5;
static const lean_string_object l_Lean_Literal_type___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ByteArray"};
static const lean_object* l_Lean_Literal_type___closed__6 = (const lean_object*)&l_Lean_Literal_type___closed__6_value;
static const lean_ctor_object l_Lean_Literal_type___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Literal_type___closed__6_value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_object* l_Lean_Literal_type___closed__7 = (const lean_object*)&l_Lean_Literal_type___closed__7_value;
static lean_once_cell_t l_Lean_Literal_type___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Literal_type___closed__8;
LEAN_EXPORT lean_object* l_Lean_Literal_type(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_type___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_lit_type(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_typeEx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkBVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkSort(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMData(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLambda___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkSimpleThunkType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_mkSimpleThunkType___closed__0 = (const lean_object*)&l_Lean_mkSimpleThunkType___closed__0_value;
static const lean_ctor_object l_Lean_mkSimpleThunkType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkSimpleThunkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 60, 211, 188, 58, 220, 100, 184)}};
static const lean_object* l_Lean_mkSimpleThunkType___closed__1 = (const lean_object*)&l_Lean_mkSimpleThunkType___closed__1_value;
static const lean_string_object l_Lean_mkSimpleThunkType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Unit"};
static const lean_object* l_Lean_mkSimpleThunkType___closed__2 = (const lean_object*)&l_Lean_mkSimpleThunkType___closed__2_value;
static const lean_ctor_object l_Lean_mkSimpleThunkType___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkSimpleThunkType___closed__2_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_object* l_Lean_mkSimpleThunkType___closed__3 = (const lean_object*)&l_Lean_mkSimpleThunkType___closed__3_value;
static lean_once_cell_t l_Lean_mkSimpleThunkType___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkSimpleThunkType___closed__4;
LEAN_EXPORT lean_object* l_Lean_mkSimpleThunkType(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkSimpleThunk(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLet(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkHave(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkRawNatLit(lean_object*);
static const lean_string_object l_Lean_mkInstOfNatNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "instOfNatNat"};
static const lean_object* l_Lean_mkInstOfNatNat___closed__0 = (const lean_object*)&l_Lean_mkInstOfNatNat___closed__0_value;
static const lean_ctor_object l_Lean_mkInstOfNatNat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkInstOfNatNat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(217, 8, 172, 44, 179, 254, 147, 95)}};
static const lean_object* l_Lean_mkInstOfNatNat___closed__1 = (const lean_object*)&l_Lean_mkInstOfNatNat___closed__1_value;
static lean_once_cell_t l_Lean_mkInstOfNatNat___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkInstOfNatNat___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkInstOfNatNat(lean_object*);
static const lean_string_object l_Lean_mkNatLitCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l_Lean_mkNatLitCore___closed__0 = (const lean_object*)&l_Lean_mkNatLitCore___closed__0_value;
static const lean_string_object l_Lean_mkNatLitCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_mkNatLitCore___closed__1 = (const lean_object*)&l_Lean_mkNatLitCore___closed__1_value;
static const lean_ctor_object l_Lean_mkNatLitCore___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkNatLitCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l_Lean_mkNatLitCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkNatLitCore___closed__2_value_aux_0),((lean_object*)&l_Lean_mkNatLitCore___closed__1_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l_Lean_mkNatLitCore___closed__2 = (const lean_object*)&l_Lean_mkNatLitCore___closed__2_value;
static const lean_ctor_object l_Lean_mkNatLitCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_mkNatLitCore___closed__3 = (const lean_object*)&l_Lean_mkNatLitCore___closed__3_value;
static lean_once_cell_t l_Lean_mkNatLitCore___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkNatLitCore___closed__4;
LEAN_EXPORT lean_object* l_Lean_mkNatLitCore(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNatLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStrLit(lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_bvar(lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_fvar(lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_sort(lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_const(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_app(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_lambda(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkLambdaEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_forall(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkForallEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_let(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkLetEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_lit(lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_mdata(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_proj(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppN___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_mkAppRangeAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_mkAppRangeAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppRange(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppRev(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppRev___boxed(lean_object*, lean_object*);
lean_object* lean_expr_dbg_to_string(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_dbgToString___boxed(lean_object*);
uint8_t lean_expr_quick_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_quickLt___boxed(lean_object*, lean_object*);
uint8_t lean_expr_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_quickComp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_quickComp___boxed(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_eqv___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Expr_instBEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_eqv___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_instBEq___closed__0 = (const lean_object*)&l_Lean_Expr_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Expr_instBEq = (const lean_object*)&l_Lean_Expr_instBEq___closed__0_value;
uint8_t lean_expr_equal(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_equal___boxed(lean_object*, lean_object*);
uint8_t lean_expr_eqv_budgeted(lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Expr_eqvBudgeted___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_equal_budgeted(lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Expr_equalBudgeted___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isSort(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isSort___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isType(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isType___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isType0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isType0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isProp(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isProp___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isBVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isBVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isFVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isFVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isApp(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isApp___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isProj(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isProj___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isConst(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isConst___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isConstOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isFVarOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isFVarOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isForall(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isForall___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isLambda(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isLambda___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isBinding(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isBinding___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isLet(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isLet___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isHave(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isHave___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_expr_is_have(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isHaveEx___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isMData(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isMData___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isLit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_appFn_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_appFn_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Lean.Expr"};
static const lean_object* l_Lean_Expr_appFn_x21___closed__0 = (const lean_object*)&l_Lean_Expr_appFn_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_appFn_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.Expr.appFn!"};
static const lean_object* l_Lean_Expr_appFn_x21___closed__1 = (const lean_object*)&l_Lean_Expr_appFn_x21___closed__1_value;
static const lean_string_object l_Lean_Expr_appFn_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "application expected"};
static const lean_object* l_Lean_Expr_appFn_x21___closed__2 = (const lean_object*)&l_Lean_Expr_appFn_x21___closed__2_value;
static lean_once_cell_t l_Lean_Expr_appFn_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_appFn_x21___closed__3;
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_appArg_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Expr.appArg!"};
static const lean_object* l_Lean_Expr_appArg_x21___closed__0 = (const lean_object*)&l_Lean_Expr_appArg_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_appArg_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_appArg_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_appFn_x21_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Expr.appFn!'"};
static const lean_object* l_Lean_Expr_appFn_x21_x27___closed__0 = (const lean_object*)&l_Lean_Expr_appFn_x21_x27___closed__0_value;
static lean_once_cell_t l_Lean_Expr_appFn_x21_x27___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_appFn_x21_x27___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21_x27(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21_x27___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_appArg_x21_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Expr.appArg!'"};
static const lean_object* l_Lean_Expr_appArg_x21_x27___closed__0 = (const lean_object*)&l_Lean_Expr_appArg_x21_x27___closed__0_value;
static lean_once_cell_t l_Lean_Expr_appArg_x21_x27___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_appArg_x21_x27___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21_x27(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21_x27___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_sortLevel_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_sortLevel_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Expr.sortLevel!"};
static const lean_object* l_Lean_Expr_sortLevel_x21___closed__0 = (const lean_object*)&l_Lean_Expr_sortLevel_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_sortLevel_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "sort expected"};
static const lean_object* l_Lean_Expr_sortLevel_x21___closed__1 = (const lean_object*)&l_Lean_Expr_sortLevel_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_sortLevel_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_sortLevel_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_sortLevel_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_sortLevel_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_litValue_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_litValue_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Expr.litValue!"};
static const lean_object* l_Lean_Expr_litValue_x21___closed__0 = (const lean_object*)&l_Lean_Expr_litValue_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_litValue_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "literal expected"};
static const lean_object* l_Lean_Expr_litValue_x21___closed__1 = (const lean_object*)&l_Lean_Expr_litValue_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_litValue_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_litValue_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_litValue_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_litValue_x21___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isRawNatLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isRawNatLit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_rawNatLit_x3f(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isStringLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isStringLit___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isByteArrayLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isByteArrayLit___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_isCharLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Char"};
static const lean_object* l_Lean_Expr_isCharLit___closed__0 = (const lean_object*)&l_Lean_Expr_isCharLit___closed__0_value;
static const lean_ctor_object l_Lean_Expr_isCharLit___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isCharLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 67, 155, 167, 151, 71, 146, 196)}};
static const lean_ctor_object l_Lean_Expr_isCharLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_isCharLit___closed__1_value_aux_0),((lean_object*)&l_Lean_mkNatLitCore___closed__1_value),LEAN_SCALAR_PTR_LITERAL(27, 51, 10, 169, 25, 67, 44, 251)}};
static const lean_object* l_Lean_Expr_isCharLit___closed__1 = (const lean_object*)&l_Lean_Expr_isCharLit___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isCharLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isCharLit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_constName_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_constName_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Expr.constName!"};
static const lean_object* l_Lean_Expr_constName_x21___closed__0 = (const lean_object*)&l_Lean_Expr_constName_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_constName_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "constant expected"};
static const lean_object* l_Lean_Expr_constName_x21___closed__1 = (const lean_object*)&l_Lean_Expr_constName_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_constName_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_constName_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_constName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_constName___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_constLevels_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_constLevels_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Expr.constLevels!"};
static const lean_object* l_Lean_Expr_constLevels_x21___closed__0 = (const lean_object*)&l_Lean_Expr_constLevels_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_constLevels_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_constLevels_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_constLevels_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_bvarIdx_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Expr.bvarIdx!"};
static const lean_object* l_Lean_Expr_bvarIdx_x21___closed__0 = (const lean_object*)&l_Lean_Expr_bvarIdx_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_bvarIdx_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "bvar expected"};
static const lean_object* l_Lean_Expr_bvarIdx_x21___closed__1 = (const lean_object*)&l_Lean_Expr_bvarIdx_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_bvarIdx_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_bvarIdx_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_bvarIdx_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bvarIdx_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_fvarId_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_fvarId_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Expr.fvarId!"};
static const lean_object* l_Lean_Expr_fvarId_x21___closed__0 = (const lean_object*)&l_Lean_Expr_fvarId_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_fvarId_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fvar expected"};
static const lean_object* l_Lean_Expr_fvarId_x21___closed__1 = (const lean_object*)&l_Lean_Expr_fvarId_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_fvarId_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_fvarId_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_mvarId_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_mvarId_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Expr.mvarId!"};
static const lean_object* l_Lean_Expr_mvarId_x21___closed__0 = (const lean_object*)&l_Lean_Expr_mvarId_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_mvarId_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "mvar expected"};
static const lean_object* l_Lean_Expr_mvarId_x21___closed__1 = (const lean_object*)&l_Lean_Expr_mvarId_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_mvarId_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_mvarId_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mvarId_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_bindingName_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Expr.bindingName!"};
static const lean_object* l_Lean_Expr_bindingName_x21___closed__0 = (const lean_object*)&l_Lean_Expr_bindingName_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_bindingName_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "binding expected"};
static const lean_object* l_Lean_Expr_bindingName_x21___closed__1 = (const lean_object*)&l_Lean_Expr_bindingName_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_bindingName_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_bindingName_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_bindingName_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bindingName_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_bindingDomain_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Expr.bindingDomain!"};
static const lean_object* l_Lean_Expr_bindingDomain_x21___closed__0 = (const lean_object*)&l_Lean_Expr_bindingDomain_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_bindingDomain_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_bindingDomain_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bindingDomain_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_bindingBody_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Expr.bindingBody!"};
static const lean_object* l_Lean_Expr_bindingBody_x21___closed__0 = (const lean_object*)&l_Lean_Expr_bindingBody_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_bindingBody_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_bindingBody_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bindingBody_x21___boxed(lean_object*);
LEAN_EXPORT uint8_t l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_bindingInfo_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Expr.bindingInfo!"};
static const lean_object* l_Lean_Expr_bindingInfo_x21___closed__0 = (const lean_object*)&l_Lean_Expr_bindingInfo_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_bindingInfo_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_bindingInfo_x21___closed__1;
LEAN_EXPORT uint8_t l_Lean_Expr_bindingInfo_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bindingInfo_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_forallInfo___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallInfo___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_forallInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallInfo___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_letName_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Expr.letName!"};
static const lean_object* l_Lean_Expr_letName_x21___closed__0 = (const lean_object*)&l_Lean_Expr_letName_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_letName_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "let expression expected"};
static const lean_object* l_Lean_Expr_letName_x21___closed__1 = (const lean_object*)&l_Lean_Expr_letName_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_letName_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_letName_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_letName_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letName_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_letType_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Expr.letType!"};
static const lean_object* l_Lean_Expr_letType_x21___closed__0 = (const lean_object*)&l_Lean_Expr_letType_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_letType_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_letType_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_letType_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letType_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_letValue_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Expr.letValue!"};
static const lean_object* l_Lean_Expr_letValue_x21___closed__0 = (const lean_object*)&l_Lean_Expr_letValue_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_letValue_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_letValue_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_letValue_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letValue_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_letBody_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Expr.letBody!"};
static const lean_object* l_Lean_Expr_letBody_x21___closed__0 = (const lean_object*)&l_Lean_Expr_letBody_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_letBody_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_letBody_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_letBody_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letBody_x21___boxed(lean_object*);
LEAN_EXPORT uint8_t l_panic___at___00Lean_Expr_letNondep_x21_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_letNondep_x21_spec__0___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_letNondep_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Expr.letNondep!"};
static const lean_object* l_Lean_Expr_letNondep_x21___closed__0 = (const lean_object*)&l_Lean_Expr_letNondep_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_letNondep_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_letNondep_x21___closed__1;
LEAN_EXPORT uint8_t l_Lean_Expr_letNondep_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letNondep_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_consumeMData(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_consumeMData___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_mdataExpr_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Expr.mdataExpr!"};
static const lean_object* l_Lean_Expr_mdataExpr_x21___closed__0 = (const lean_object*)&l_Lean_Expr_mdataExpr_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_mdataExpr_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "mdata expression expected"};
static const lean_object* l_Lean_Expr_mdataExpr_x21___closed__1 = (const lean_object*)&l_Lean_Expr_mdataExpr_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_mdataExpr_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_mdataExpr_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_mdataExpr_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mdataExpr_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_projExpr_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Expr.projExpr!"};
static const lean_object* l_Lean_Expr_projExpr_x21___closed__0 = (const lean_object*)&l_Lean_Expr_projExpr_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_projExpr_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "proj expression expected"};
static const lean_object* l_Lean_Expr_projExpr_x21___closed__1 = (const lean_object*)&l_Lean_Expr_projExpr_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_projExpr_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_projExpr_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_projExpr_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_projExpr_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_projIdx_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Expr.projIdx!"};
static const lean_object* l_Lean_Expr_projIdx_x21___closed__0 = (const lean_object*)&l_Lean_Expr_projIdx_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_projIdx_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_projIdx_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_projIdx_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_projIdx_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBody(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBody___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBodyMaxDepth(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBodyMaxDepth___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBinderNames(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBinderNames___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadForalls(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadForalls___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn_x27(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn_x27___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOfArity___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOfArity_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOfArity_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Expr_getAppArgs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_getAppArgs___closed__0;
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgs(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getBoundedAppArgsAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppArgs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppRevArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withApp___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withApp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_getAppFnArgs_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFnArgs(lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "_private.Lean.Expr.0.Lean.Expr.getAppArgsN.loop"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "too few arguments at"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgsN(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Expr_traverseApp___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkAppN___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_traverseApp___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Expr_traverseApp___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppRev___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppRev(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArgD(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArgD___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_getRevArg_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Expr.getRevArg!"};
static const lean_object* l_Lean_Expr_getRevArg_x21___closed__0 = (const lean_object*)&l_Lean_Expr_getRevArg_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_getRevArg_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "invalid index"};
static const lean_object* l_Lean_Expr_getRevArg_x21___closed__1 = (const lean_object*)&l_Lean_Expr_getRevArg_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_getRevArg_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_getRevArg_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_getRevArg_x21_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.getRevArg!'"};
static const lean_object* l_Lean_Expr_getRevArg_x21_x27___closed__0 = (const lean_object*)&l_Lean_Expr_getRevArg_x21_x27___closed__0_value;
static lean_once_cell_t l_Lean_Expr_getRevArg_x21_x27___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_getRevArg_x21_x27___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21_x27___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getArgD(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getArgD___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVars___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isArrow(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isArrow___boxed(lean_object*);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasLooseBVarInExplicitDomain(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVarInExplicitDomain___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_lower_loose_bvars(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lowerLooseBVars___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_lift_loose_bvars(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_liftLooseBVars___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_inferImplicit(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_inferImplicit___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_explicitToImplicit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallBinderInfos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallBinderInfos___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateBinderNames(lean_object*, lean_object*);
lean_object* lean_expr_instantiate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiate___boxed(lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiate1___boxed(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRev___boxed(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_range(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev_range(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRevRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_abstract(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_abstract___boxed(lean_object*, lean_object*);
lean_object* lean_expr_abstract_range(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_abstractRange___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVar___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVarId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVarId___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVars(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVars___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Expr_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_dbgToString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_instToString___closed__0 = (const lean_object*)&l_Lean_Expr_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Expr_instToString = (const lean_object*)&l_Lean_Expr_instToString___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isAtomic(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isAtomic___boxed(lean_object*);
static const lean_string_object l_Lean_mkDecIsTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l_Lean_mkDecIsTrue___closed__0 = (const lean_object*)&l_Lean_mkDecIsTrue___closed__0_value;
static const lean_string_object l_Lean_mkDecIsTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "isTrue"};
static const lean_object* l_Lean_mkDecIsTrue___closed__1 = (const lean_object*)&l_Lean_mkDecIsTrue___closed__1_value;
static const lean_ctor_object l_Lean_mkDecIsTrue___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkDecIsTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_ctor_object l_Lean_mkDecIsTrue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkDecIsTrue___closed__2_value_aux_0),((lean_object*)&l_Lean_mkDecIsTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(9, 43, 53, 182, 5, 16, 39, 1)}};
static const lean_object* l_Lean_mkDecIsTrue___closed__2 = (const lean_object*)&l_Lean_mkDecIsTrue___closed__2_value;
static lean_once_cell_t l_Lean_mkDecIsTrue___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkDecIsTrue___closed__3;
LEAN_EXPORT lean_object* l_Lean_mkDecIsTrue(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkDecIsFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "isFalse"};
static const lean_object* l_Lean_mkDecIsFalse___closed__0 = (const lean_object*)&l_Lean_mkDecIsFalse___closed__0_value;
static const lean_ctor_object l_Lean_mkDecIsFalse___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkDecIsTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_ctor_object l_Lean_mkDecIsFalse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkDecIsFalse___closed__1_value_aux_0),((lean_object*)&l_Lean_mkDecIsFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(21, 55, 194, 143, 15, 194, 124, 204)}};
static const lean_object* l_Lean_mkDecIsFalse___closed__1 = (const lean_object*)&l_Lean_mkDecIsFalse___closed__1_value;
static lean_once_cell_t l_Lean_mkDecIsFalse___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkDecIsFalse___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkDecIsFalse(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedExprStructEq_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedExprStructEq;
LEAN_EXPORT lean_object* l_Lean_instCoeExprExprStructEq___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instCoeExprExprStructEq___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instCoeExprExprStructEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instCoeExprExprStructEq___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instCoeExprExprStructEq___closed__0 = (const lean_object*)&l_Lean_instCoeExprExprStructEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instCoeExprExprStructEq = (const lean_object*)&l_Lean_instCoeExprExprStructEq___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExprStructEq_beq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_ExprStructEq_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExprStructEq_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_ExprStructEq_instBEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ExprStructEq_instBEq___closed__0 = (const lean_object*)&l_Lean_ExprStructEq_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_ExprStructEq_instBEq = (const lean_object*)&l_Lean_ExprStructEq_instBEq___closed__0_value;
static const lean_closure_object l_Lean_ExprStructEq_instHashable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ExprStructEq_instHashable___closed__0 = (const lean_object*)&l_Lean_ExprStructEq_instHashable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_ExprStructEq_instHashable = (const lean_object*)&l_Lean_ExprStructEq_instHashable___closed__0_value;
static const lean_closure_object l_Lean_ExprStructEq_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_dbgToString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ExprStructEq_instToString___closed__0 = (const lean_object*)&l_Lean_ExprStructEq_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_ExprStructEq_instToString = (const lean_object*)&l_Lean_ExprStructEq_instToString___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppRevRange(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppRevRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_betaRev_go(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_betaRev_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_betaRev(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_betaRev___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadLambdas(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadLambdas___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getLambdaBody(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getLambdaBody___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isHeadBetaTargetFn(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isHeadBetaTargetFn___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_headBeta(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isHeadBetaTarget(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_isHeadBetaTarget___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_etaExpandedBody(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_etaExpanded_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_etaExpandedStrict_x3f(lean_object*);
static const lean_string_object l_Lean_Expr_getOptParamDefault_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "optParam"};
static const lean_object* l_Lean_Expr_getOptParamDefault_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_getOptParamDefault_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Expr_getOptParamDefault_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_getOptParamDefault_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 160, 223, 165, 16, 51, 54, 209)}};
static const lean_object* l_Lean_Expr_getOptParamDefault_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_getOptParamDefault_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_getOptParamDefault_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getOptParamDefault_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_getAutoParamTactic_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "autoParam"};
static const lean_object* l_Lean_Expr_getAutoParamTactic_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_getAutoParamTactic_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Expr_getAutoParamTactic_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_getAutoParamTactic_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 161, 241, 39, 119, 172, 48, 112)}};
static const lean_object* l_Lean_Expr_getAutoParamTactic_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_getAutoParamTactic_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_getAutoParamTactic_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAutoParamTactic_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_isOutParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "outParam"};
static const lean_object* l_Lean_Expr_isOutParam___closed__0 = (const lean_object*)&l_Lean_Expr_isOutParam___closed__0_value;
static const lean_ctor_object l_Lean_Expr_isOutParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isOutParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 153, 87, 30, 57, 250, 25, 29)}};
static const lean_object* l_Lean_Expr_isOutParam___closed__1 = (const lean_object*)&l_Lean_Expr_isOutParam___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isOutParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isOutParam___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_isSemiOutParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "semiOutParam"};
static const lean_object* l_Lean_Expr_isSemiOutParam___closed__0 = (const lean_object*)&l_Lean_Expr_isSemiOutParam___closed__0_value;
static const lean_ctor_object l_Lean_Expr_isSemiOutParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isSemiOutParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 187, 140, 108, 143, 232, 13, 120)}};
static const lean_object* l_Lean_Expr_isSemiOutParam___closed__1 = (const lean_object*)&l_Lean_Expr_isSemiOutParam___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isSemiOutParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isSemiOutParam___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isOptParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isOptParam___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isAutoParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isAutoParam___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isTypeAnnotation(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isTypeAnnotation___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_expr_consume_type_annotations(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_cleanupAnnotations___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_isFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l_Lean_Expr_isFalse___closed__0 = (const lean_object*)&l_Lean_Expr_isFalse___closed__0_value;
static const lean_ctor_object l_Lean_Expr_isFalse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l_Lean_Expr_isFalse___closed__1 = (const lean_object*)&l_Lean_Expr_isFalse___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isFalse(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isFalse___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_isTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_Expr_isTrue___closed__0 = (const lean_object*)&l_Lean_Expr_isTrue___closed__0_value;
static const lean_ctor_object l_Lean_Expr_isTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l_Lean_Expr_isTrue___closed__1 = (const lean_object*)&l_Lean_Expr_isTrue___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isTrue(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isTrue___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_isBoolFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Expr_isBoolFalse___closed__0 = (const lean_object*)&l_Lean_Expr_isBoolFalse___closed__0_value;
static const lean_string_object l_Lean_Expr_isBoolFalse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Expr_isBoolFalse___closed__1 = (const lean_object*)&l_Lean_Expr_isBoolFalse___closed__1_value;
static const lean_ctor_object l_Lean_Expr_isBoolFalse___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isBoolFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Expr_isBoolFalse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_isBoolFalse___closed__2_value_aux_0),((lean_object*)&l_Lean_Expr_isBoolFalse___closed__1_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_Expr_isBoolFalse___closed__2 = (const lean_object*)&l_Lean_Expr_isBoolFalse___closed__2_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isBoolFalse(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isBoolFalse___boxed(lean_object*);
static const lean_ctor_object l_Lean_Expr_isBoolTrue___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isBoolFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Expr_isBoolTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_isBoolTrue___closed__0_value_aux_0),((lean_object*)&l_Lean_instReprData__1___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Expr_isBoolTrue___closed__0 = (const lean_object*)&l_Lean_Expr_isBoolTrue___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isBoolTrue(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isBoolTrue___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallArity(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_nat_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_nat_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_int_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l_Lean_Expr_int_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_int_x3f___closed__0_value;
static const lean_string_object l_Lean_Expr_int_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l_Lean_Expr_int_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_int_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Expr_int_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_int_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l_Lean_Expr_int_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_int_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Expr_int_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l_Lean_Expr_int_x3f___closed__2 = (const lean_object*)&l_Lean_Expr_int_x3f___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Expr_int_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_int_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyFVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyFVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_containsFVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_containsFVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyMVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyMVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_containsMVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_containsMVar___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateApp!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__0_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateFVar_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.updateFVar!"};
static const lean_object* l_Lean_Expr_updateFVar_x21___closed__0 = (const lean_object*)&l_Lean_Expr_updateFVar_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_updateFVar_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateFVar_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_updateFVar_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateFVar_x21___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateConst!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__0_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateSort!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "level expected"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__1_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateMData!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "mdata expected"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__1_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateProj!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "proj expected"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__1_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateForall!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "forall expected"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateForallE_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Expr.updateForallE!"};
static const lean_object* l_Lean_Expr_updateForallE_x21___closed__0 = (const lean_object*)&l_Lean_Expr_updateForallE_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_updateForallE_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateForallE_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallE_x21(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateLambda!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "lambda expected"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateLambdaE_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Expr.updateLambdaE!"};
static const lean_object* l_Lean_Expr_updateLambdaE_x21___closed__0 = (const lean_object*)&l_Lean_Expr_updateLambdaE_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_updateLambdaE_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateLambdaE_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_updateLambdaE_x21(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateLet!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__0_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateLetE_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.updateLetE!"};
static const lean_object* l_Lean_Expr_updateLetE_x21___closed__0 = (const lean_object*)&l_Lean_Expr_updateLetE_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_updateLetE_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateLetE_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_updateLetE_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateFn___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateAppN_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppN(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppN___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_eta(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_setOption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_setPPExplicit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "pp"};
static const lean_object* l_Lean_Expr_setPPExplicit___closed__0 = (const lean_object*)&l_Lean_Expr_setPPExplicit___closed__0_value;
static const lean_string_object l_Lean_Expr_setPPExplicit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "explicit"};
static const lean_object* l_Lean_Expr_setPPExplicit___closed__1 = (const lean_object*)&l_Lean_Expr_setPPExplicit___closed__1_value;
static const lean_ctor_object l_Lean_Expr_setPPExplicit___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_setPPExplicit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 51, 192, 169, 230, 180, 160, 93)}};
static const lean_ctor_object l_Lean_Expr_setPPExplicit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_setPPExplicit___closed__2_value_aux_0),((lean_object*)&l_Lean_Expr_setPPExplicit___closed__1_value),LEAN_SCALAR_PTR_LITERAL(135, 109, 223, 122, 147, 21, 229, 249)}};
static const lean_object* l_Lean_Expr_setPPExplicit___closed__2 = (const lean_object*)&l_Lean_Expr_setPPExplicit___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Expr_setPPExplicit(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_setPPExplicit___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_setPPUniverses___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "universes"};
static const lean_object* l_Lean_Expr_setPPUniverses___closed__0 = (const lean_object*)&l_Lean_Expr_setPPUniverses___closed__0_value;
static const lean_ctor_object l_Lean_Expr_setPPUniverses___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_setPPExplicit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 51, 192, 169, 230, 180, 160, 93)}};
static const lean_ctor_object l_Lean_Expr_setPPUniverses___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_setPPUniverses___closed__1_value_aux_0),((lean_object*)&l_Lean_Expr_setPPUniverses___closed__0_value),LEAN_SCALAR_PTR_LITERAL(79, 49, 200, 238, 5, 247, 132, 121)}};
static const lean_object* l_Lean_Expr_setPPUniverses___closed__1 = (const lean_object*)&l_Lean_Expr_setPPUniverses___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_setPPUniverses(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_setPPUniverses___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_setPPPiBinderTypes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "piBinderTypes"};
static const lean_object* l_Lean_Expr_setPPPiBinderTypes___closed__0 = (const lean_object*)&l_Lean_Expr_setPPPiBinderTypes___closed__0_value;
static const lean_ctor_object l_Lean_Expr_setPPPiBinderTypes___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_setPPExplicit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 51, 192, 169, 230, 180, 160, 93)}};
static const lean_ctor_object l_Lean_Expr_setPPPiBinderTypes___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_setPPPiBinderTypes___closed__1_value_aux_0),((lean_object*)&l_Lean_Expr_setPPPiBinderTypes___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 153, 18, 16, 117, 190, 60, 138)}};
static const lean_object* l_Lean_Expr_setPPPiBinderTypes___closed__1 = (const lean_object*)&l_Lean_Expr_setPPPiBinderTypes___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_setPPPiBinderTypes(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_setPPPiBinderTypes___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_setPPFunBinderTypes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "funBinderTypes"};
static const lean_object* l_Lean_Expr_setPPFunBinderTypes___closed__0 = (const lean_object*)&l_Lean_Expr_setPPFunBinderTypes___closed__0_value;
static const lean_ctor_object l_Lean_Expr_setPPFunBinderTypes___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_setPPExplicit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 51, 192, 169, 230, 180, 160, 93)}};
static const lean_ctor_object l_Lean_Expr_setPPFunBinderTypes___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_setPPFunBinderTypes___closed__1_value_aux_0),((lean_object*)&l_Lean_Expr_setPPFunBinderTypes___closed__0_value),LEAN_SCALAR_PTR_LITERAL(11, 61, 49, 152, 149, 112, 61, 41)}};
static const lean_object* l_Lean_Expr_setPPFunBinderTypes___closed__1 = (const lean_object*)&l_Lean_Expr_setPPFunBinderTypes___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_setPPFunBinderTypes(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_setPPFunBinderTypes___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_setPPNumericTypes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "numericTypes"};
static const lean_object* l_Lean_Expr_setPPNumericTypes___closed__0 = (const lean_object*)&l_Lean_Expr_setPPNumericTypes___closed__0_value;
static const lean_ctor_object l_Lean_Expr_setPPNumericTypes___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_setPPExplicit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 51, 192, 169, 230, 180, 160, 93)}};
static const lean_ctor_object l_Lean_Expr_setPPNumericTypes___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_setPPNumericTypes___closed__1_value_aux_0),((lean_object*)&l_Lean_Expr_setPPNumericTypes___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 29, 124, 132, 27, 235, 94, 122)}};
static const lean_object* l_Lean_Expr_setPPNumericTypes___closed__1 = (const lean_object*)&l_Lean_Expr_setPPNumericTypes___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_setPPNumericTypes(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_setPPNumericTypes___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicit(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicitForExposingMVars(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Expr_foldlM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_foldlM___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_foldlM___redArg___closed__0 = (const lean_object*)&l_Lean_Expr_foldlM___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_sizeWithoutSharing(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_sizeWithoutSharing___boxed(lean_object*);
static const lean_ctor_object l_Lean_mkAnnotation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 1}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_mkAnnotation___closed__0 = (const lean_object*)&l_Lean_mkAnnotation___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_mkAnnotation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_annotation_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_annotation_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkInaccessible___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "_inaccessible"};
static const lean_object* l_Lean_mkInaccessible___closed__0 = (const lean_object*)&l_Lean_mkInaccessible___closed__0_value;
static const lean_ctor_object l_Lean_mkInaccessible___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkInaccessible___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 29, 104, 7, 111, 207, 123, 40)}};
static const lean_object* l_Lean_mkInaccessible___closed__1 = (const lean_object*)&l_Lean_mkInaccessible___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkInaccessible(lean_object*);
LEAN_EXPORT lean_object* l_Lean_inaccessible_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_inaccessible_x3f___boxed(lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_patWithRef"};
static const lean_object* l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__0_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 181, 220, 147, 186, 176, 190, 234)}};
static const lean_object* l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__1_value;
LEAN_EXPORT const lean_object* l___private_Lean_Expr_0__Lean_patternRefAnnotationKey = (const lean_object*)&l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_patternWithRef_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_patternWithRef_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_isPatternWithRef(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isPatternWithRef___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPatternWithRef(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_patternAnnotation_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_patternAnnotation_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_mkLHSGoalRaw___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_lhsGoal"};
static const lean_object* l_Lean_mkLHSGoalRaw___closed__0 = (const lean_object*)&l_Lean_mkLHSGoalRaw___closed__0_value;
static const lean_ctor_object l_Lean_mkLHSGoalRaw___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkLHSGoalRaw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(163, 54, 195, 36, 174, 14, 147, 139)}};
static const lean_object* l_Lean_mkLHSGoalRaw___closed__1 = (const lean_object*)&l_Lean_mkLHSGoalRaw___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkLHSGoalRaw(lean_object*);
static const lean_string_object l_Lean_isLHSGoal_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_isLHSGoal_x3f___closed__0 = (const lean_object*)&l_Lean_isLHSGoal_x3f___closed__0_value;
static const lean_ctor_object l_Lean_isLHSGoal_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_isLHSGoal_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_isLHSGoal_x3f___closed__1 = (const lean_object*)&l_Lean_isLHSGoal_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_isLHSGoal_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLHSGoal_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshMVarId___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshMVarId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshLMVarId___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshLMVarId(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkNot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l_Lean_mkNot___closed__0 = (const lean_object*)&l_Lean_mkNot___closed__0_value;
static const lean_ctor_object l_Lean_mkNot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkNot___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l_Lean_mkNot___closed__1 = (const lean_object*)&l_Lean_mkNot___closed__1_value;
static lean_once_cell_t l_Lean_mkNot___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkNot___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkNot(lean_object*);
static const lean_string_object l_Lean_mkOr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Or"};
static const lean_object* l_Lean_mkOr___closed__0 = (const lean_object*)&l_Lean_mkOr___closed__0_value;
static const lean_ctor_object l_Lean_mkOr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkOr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 237, 162, 225, 217, 98, 205, 196)}};
static const lean_object* l_Lean_mkOr___closed__1 = (const lean_object*)&l_Lean_mkOr___closed__1_value;
static lean_once_cell_t l_Lean_mkOr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkOr___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkOr(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkAnd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_mkAnd___closed__0 = (const lean_object*)&l_Lean_mkAnd___closed__0_value;
static const lean_ctor_object l_Lean_mkAnd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkAnd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_mkAnd___closed__1 = (const lean_object*)&l_Lean_mkAnd___closed__1_value;
static lean_once_cell_t l_Lean_mkAnd___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkAnd___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkAnd(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkAndN___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkAndN___closed__0;
LEAN_EXPORT lean_object* l_Lean_mkAndN(lean_object*);
static const lean_string_object l_Lean_mkEM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Classical"};
static const lean_object* l_Lean_mkEM___closed__0 = (const lean_object*)&l_Lean_mkEM___closed__0_value;
static const lean_string_object l_Lean_mkEM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "em"};
static const lean_object* l_Lean_mkEM___closed__1 = (const lean_object*)&l_Lean_mkEM___closed__1_value;
static const lean_ctor_object l_Lean_mkEM___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(40, 236, 220, 79, 38, 141, 161, 150)}};
static const lean_ctor_object l_Lean_mkEM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkEM___closed__2_value_aux_0),((lean_object*)&l_Lean_mkEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(138, 250, 26, 166, 192, 110, 127, 170)}};
static const lean_object* l_Lean_mkEM___closed__2 = (const lean_object*)&l_Lean_mkEM___closed__2_value;
static lean_once_cell_t l_Lean_mkEM___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkEM___closed__3;
LEAN_EXPORT lean_object* l_Lean_mkEM(lean_object*);
static const lean_string_object l_Lean_mkIff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Iff"};
static const lean_object* l_Lean_mkIff___closed__0 = (const lean_object*)&l_Lean_mkIff___closed__0_value;
static const lean_ctor_object l_Lean_mkIff___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkIff___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 54, 203, 28, 77, 25, 163, 137)}};
static const lean_object* l_Lean_mkIff___closed__1 = (const lean_object*)&l_Lean_mkIff___closed__1_value;
static lean_once_cell_t l_Lean_mkIff___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkIff___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkIff(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Nat_mkType;
static const lean_string_object l_Lean_Nat_mkInstAdd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instAddNat"};
static const lean_object* l_Lean_Nat_mkInstAdd___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstAdd___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstAdd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstAdd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(228, 164, 175, 25, 228, 165, 175, 183)}};
static const lean_object* l_Lean_Nat_mkInstAdd___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstAdd___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstAdd___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstAdd___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstAdd;
static const lean_string_object l_Lean_Nat_mkInstHAdd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHAdd"};
static const lean_object* l_Lean_Nat_mkInstHAdd___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstHAdd___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstHAdd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstHAdd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(229, 81, 239, 34, 203, 244, 36, 133)}};
static const lean_object* l_Lean_Nat_mkInstHAdd___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstHAdd___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstHAdd___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHAdd___closed__2;
static lean_once_cell_t l_Lean_Nat_mkInstHAdd___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHAdd___closed__3;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstHAdd;
static const lean_string_object l_Lean_Nat_mkInstSub___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instSubNat"};
static const lean_object* l_Lean_Nat_mkInstSub___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstSub___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstSub___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstSub___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 126, 242, 252, 139, 96, 73, 92)}};
static const lean_object* l_Lean_Nat_mkInstSub___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstSub___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstSub___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstSub___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstSub;
static const lean_string_object l_Lean_Nat_mkInstHSub___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHSub"};
static const lean_object* l_Lean_Nat_mkInstHSub___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstHSub___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstHSub___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstHSub___closed__0_value),LEAN_SCALAR_PTR_LITERAL(32, 225, 92, 14, 170, 61, 170, 140)}};
static const lean_object* l_Lean_Nat_mkInstHSub___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstHSub___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstHSub___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHSub___closed__2;
static lean_once_cell_t l_Lean_Nat_mkInstHSub___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHSub___closed__3;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstHSub;
static const lean_string_object l_Lean_Nat_mkInstMul___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instMulNat"};
static const lean_object* l_Lean_Nat_mkInstMul___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstMul___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstMul___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstMul___closed__0_value),LEAN_SCALAR_PTR_LITERAL(251, 250, 177, 143, 4, 122, 150, 94)}};
static const lean_object* l_Lean_Nat_mkInstMul___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstMul___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstMul___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstMul___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstMul;
static const lean_string_object l_Lean_Nat_mkInstHMul___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHMul"};
static const lean_object* l_Lean_Nat_mkInstHMul___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstHMul___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstHMul___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstHMul___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 107, 107, 59, 202, 230, 169, 251)}};
static const lean_object* l_Lean_Nat_mkInstHMul___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstHMul___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstHMul___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHMul___closed__2;
static lean_once_cell_t l_Lean_Nat_mkInstHMul___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHMul___closed__3;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstHMul;
static const lean_string_object l_Lean_Nat_mkInstDiv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instDiv"};
static const lean_object* l_Lean_Nat_mkInstDiv___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstDiv___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstDiv___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Literal_type___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Nat_mkInstDiv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Nat_mkInstDiv___closed__1_value_aux_0),((lean_object*)&l_Lean_Nat_mkInstDiv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 220, 27, 244, 214, 254, 46, 170)}};
static const lean_object* l_Lean_Nat_mkInstDiv___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstDiv___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstDiv___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstDiv___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstDiv;
static const lean_string_object l_Lean_Nat_mkInstHDiv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHDiv"};
static const lean_object* l_Lean_Nat_mkInstHDiv___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstHDiv___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstHDiv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstHDiv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 70, 113, 198, 157, 211, 131, 18)}};
static const lean_object* l_Lean_Nat_mkInstHDiv___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstHDiv___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstHDiv___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHDiv___closed__2;
static lean_once_cell_t l_Lean_Nat_mkInstHDiv___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHDiv___closed__3;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstHDiv;
static const lean_string_object l_Lean_Nat_mkInstMod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instMod"};
static const lean_object* l_Lean_Nat_mkInstMod___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstMod___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstMod___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Literal_type___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Nat_mkInstMod___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Nat_mkInstMod___closed__1_value_aux_0),((lean_object*)&l_Lean_Nat_mkInstMod___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 28, 178, 185, 13, 18, 77, 86)}};
static const lean_object* l_Lean_Nat_mkInstMod___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstMod___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstMod___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstMod___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstMod;
static const lean_string_object l_Lean_Nat_mkInstHMod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHMod"};
static const lean_object* l_Lean_Nat_mkInstHMod___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstHMod___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstHMod___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstHMod___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 7, 29, 140, 31, 32, 204, 87)}};
static const lean_object* l_Lean_Nat_mkInstHMod___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstHMod___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstHMod___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHMod___closed__2;
static lean_once_cell_t l_Lean_Nat_mkInstHMod___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHMod___closed__3;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstHMod;
static const lean_string_object l_Lean_Nat_mkInstNatPow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "instNatPowNat"};
static const lean_object* l_Lean_Nat_mkInstNatPow___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstNatPow___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstNatPow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstNatPow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(151, 252, 138, 245, 102, 141, 87, 126)}};
static const lean_object* l_Lean_Nat_mkInstNatPow___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstNatPow___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstNatPow___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstNatPow___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstNatPow;
static const lean_string_object l_Lean_Nat_mkInstPow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instPowNat"};
static const lean_object* l_Lean_Nat_mkInstPow___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstPow___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstPow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstPow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(173, 228, 103, 52, 5, 80, 7, 4)}};
static const lean_object* l_Lean_Nat_mkInstPow___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstPow___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstPow___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstPow___closed__2;
static lean_once_cell_t l_Lean_Nat_mkInstPow___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstPow___closed__3;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstPow;
static const lean_string_object l_Lean_Nat_mkInstHPow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHPow"};
static const lean_object* l_Lean_Nat_mkInstHPow___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstHPow___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstHPow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstHPow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(213, 197, 76, 235, 199, 0, 254, 199)}};
static const lean_object* l_Lean_Nat_mkInstHPow___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstHPow___closed__1_value;
static const lean_ctor_object l_Lean_Nat_mkInstHPow___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkNatLitCore___closed__3_value)}};
static const lean_object* l_Lean_Nat_mkInstHPow___closed__2 = (const lean_object*)&l_Lean_Nat_mkInstHPow___closed__2_value;
static lean_once_cell_t l_Lean_Nat_mkInstHPow___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHPow___closed__3;
static lean_once_cell_t l_Lean_Nat_mkInstHPow___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHPow___closed__4;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstHPow;
static const lean_string_object l_Lean_Nat_mkInstLT___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLTNat"};
static const lean_object* l_Lean_Nat_mkInstLT___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstLT___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstLT___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstLT___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 27, 201, 217, 48, 203, 85, 203)}};
static const lean_object* l_Lean_Nat_mkInstLT___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstLT___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstLT___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstLT___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstLT;
static const lean_string_object l_Lean_Nat_mkInstLE___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLENat"};
static const lean_object* l_Lean_Nat_mkInstLE___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstLE___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstLE___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstLE___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 47, 64, 46, 87, 101, 57, 105)}};
static const lean_object* l_Lean_Nat_mkInstLE___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstLE___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstLE___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstLE___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstLE;
static const lean_string_object l___private_Lean_Expr_0__Lean_natAddFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natAddFn___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_natAddFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natAddFn___closed__1_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natAddFn___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_natAddFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natAddFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Expr_0__Lean_natAddFn___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Expr_0__Lean_natAddFn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__2 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natAddFn___closed__2_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__3;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__4;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natAddFn___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__5;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__6;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natAddFn___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__7;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natAddFn___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__8;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_natAddFn;
static const lean_string_object l___private_Lean_Expr_0__Lean_natSubFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l___private_Lean_Expr_0__Lean_natSubFn___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natSubFn___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_natSubFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l___private_Lean_Expr_0__Lean_natSubFn___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natSubFn___closed__1_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natSubFn___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_natSubFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natSubFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Expr_0__Lean_natSubFn___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Expr_0__Lean_natSubFn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l___private_Lean_Expr_0__Lean_natSubFn___closed__2 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natSubFn___closed__2_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natSubFn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natSubFn___closed__3;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natSubFn___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natSubFn___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_natSubFn;
static const lean_string_object l___private_Lean_Expr_0__Lean_natMulFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Expr_0__Lean_natMulFn___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natMulFn___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_natMulFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l___private_Lean_Expr_0__Lean_natMulFn___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natMulFn___closed__1_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natMulFn___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_natMulFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natMulFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Expr_0__Lean_natMulFn___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Expr_0__Lean_natMulFn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l___private_Lean_Expr_0__Lean_natMulFn___closed__2 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natMulFn___closed__2_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natMulFn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natMulFn___closed__3;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natMulFn___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natMulFn___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_natMulFn;
static const lean_string_object l___private_Lean_Expr_0__Lean_natPowFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l___private_Lean_Expr_0__Lean_natPowFn___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natPowFn___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_natPowFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l___private_Lean_Expr_0__Lean_natPowFn___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natPowFn___closed__1_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natPowFn___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_natPowFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natPowFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Expr_0__Lean_natPowFn___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Expr_0__Lean_natPowFn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 208, 57, 56, 184, 164, 144)}};
static const lean_object* l___private_Lean_Expr_0__Lean_natPowFn___closed__2 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natPowFn___closed__2_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natPowFn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natPowFn___closed__3;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natPowFn___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natPowFn___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_natPowFn;
static const lean_string_object l_Lean_mkNatSucc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "succ"};
static const lean_object* l_Lean_mkNatSucc___closed__0 = (const lean_object*)&l_Lean_mkNatSucc___closed__0_value;
static const lean_ctor_object l_Lean_mkNatSucc___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Literal_type___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_mkNatSucc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkNatSucc___closed__1_value_aux_0),((lean_object*)&l_Lean_mkNatSucc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 165, 73, 246, 125, 40, 156, 223)}};
static const lean_object* l_Lean_mkNatSucc___closed__1 = (const lean_object*)&l_Lean_mkNatSucc___closed__1_value;
static lean_once_cell_t l_Lean_mkNatSucc___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkNatSucc___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkNatSucc(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNatAdd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNatSub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNatMul(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkNatDiv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l_Lean_mkNatDiv___closed__0 = (const lean_object*)&l_Lean_mkNatDiv___closed__0_value;
static const lean_string_object l_Lean_mkNatDiv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l_Lean_mkNatDiv___closed__1 = (const lean_object*)&l_Lean_mkNatDiv___closed__1_value;
static const lean_ctor_object l_Lean_mkNatDiv___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkNatDiv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l_Lean_mkNatDiv___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkNatDiv___closed__2_value_aux_0),((lean_object*)&l_Lean_mkNatDiv___closed__1_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l_Lean_mkNatDiv___closed__2 = (const lean_object*)&l_Lean_mkNatDiv___closed__2_value;
static lean_once_cell_t l_Lean_mkNatDiv___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkNatDiv___closed__3;
LEAN_EXPORT lean_object* l_Lean_mkNatDiv(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkNatMod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMod"};
static const lean_object* l_Lean_mkNatMod___closed__0 = (const lean_object*)&l_Lean_mkNatMod___closed__0_value;
static const lean_string_object l_Lean_mkNatMod___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMod"};
static const lean_object* l_Lean_mkNatMod___closed__1 = (const lean_object*)&l_Lean_mkNatMod___closed__1_value;
static const lean_ctor_object l_Lean_mkNatMod___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkNatMod___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 4, 3, 35, 188, 254, 191, 190)}};
static const lean_ctor_object l_Lean_mkNatMod___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkNatMod___closed__2_value_aux_0),((lean_object*)&l_Lean_mkNatMod___closed__1_value),LEAN_SCALAR_PTR_LITERAL(120, 199, 142, 238, 9, 44, 94, 134)}};
static const lean_object* l_Lean_mkNatMod___closed__2 = (const lean_object*)&l_Lean_mkNatMod___closed__2_value;
static lean_once_cell_t l_Lean_mkNatMod___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkNatMod___closed__3;
LEAN_EXPORT lean_object* l_Lean_mkNatMod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNatPow(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_bootstrapRelationExpr___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_bootstrapRelationName___closed__5_value),LEAN_SCALAR_PTR_LITERAL(205, 217, 109, 94, 255, 55, 82, 109)}};
static const lean_ctor_object l_Lean_bootstrapRelationExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_bootstrapRelationExpr___closed__0_value_aux_0),((lean_object*)&l_Lean_bootstrapRelationName___closed__10_value),LEAN_SCALAR_PTR_LITERAL(224, 90, 126, 237, 128, 148, 153, 69)}};
static const lean_object* l_Lean_bootstrapRelationExpr___closed__0 = (const lean_object*)&l_Lean_bootstrapRelationExpr___closed__0_value;
static const lean_ctor_object l_Lean_bootstrapRelationExpr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_bootstrapRelationName___closed__4_value),LEAN_SCALAR_PTR_LITERAL(255, 71, 229, 107, 63, 192, 93, 62)}};
static const lean_ctor_object l_Lean_bootstrapRelationExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_bootstrapRelationExpr___closed__1_value_aux_0),((lean_object*)&l_Lean_bootstrapRelationName___closed__13_value),LEAN_SCALAR_PTR_LITERAL(233, 16, 181, 127, 123, 63, 3, 18)}};
static const lean_object* l_Lean_bootstrapRelationExpr___closed__1 = (const lean_object*)&l_Lean_bootstrapRelationExpr___closed__1_value;
static const lean_ctor_object l_Lean_bootstrapRelationExpr___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_bootstrapRelationName___closed__3_value),LEAN_SCALAR_PTR_LITERAL(74, 169, 4, 72, 62, 21, 91, 24)}};
static const lean_ctor_object l_Lean_bootstrapRelationExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_bootstrapRelationExpr___closed__2_value_aux_0),((lean_object*)&l_Lean_bootstrapRelationName___closed__15_value),LEAN_SCALAR_PTR_LITERAL(71, 88, 92, 156, 129, 215, 23, 77)}};
static const lean_object* l_Lean_bootstrapRelationExpr___closed__2 = (const lean_object*)&l_Lean_bootstrapRelationExpr___closed__2_value;
static const lean_ctor_object l_Lean_bootstrapRelationExpr___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_bootstrapRelationName___closed__2_value),LEAN_SCALAR_PTR_LITERAL(240, 16, 15, 58, 66, 186, 138, 31)}};
static const lean_ctor_object l_Lean_bootstrapRelationExpr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_bootstrapRelationExpr___closed__3_value_aux_0),((lean_object*)&l_Lean_bootstrapRelationName___closed__17_value),LEAN_SCALAR_PTR_LITERAL(239, 75, 137, 103, 59, 22, 209, 130)}};
static const lean_object* l_Lean_bootstrapRelationExpr___closed__3 = (const lean_object*)&l_Lean_bootstrapRelationExpr___closed__3_value;
static const lean_ctor_object l_Lean_bootstrapRelationExpr___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_bootstrapRelationName___closed__1_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l_Lean_bootstrapRelationExpr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_bootstrapRelationExpr___closed__4_value_aux_0),((lean_object*)&l_Lean_bootstrapRelationName___closed__19_value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l_Lean_bootstrapRelationExpr___closed__4 = (const lean_object*)&l_Lean_bootstrapRelationExpr___closed__4_value;
static const lean_ctor_object l_Lean_bootstrapRelationExpr___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_bootstrapRelationName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l_Lean_bootstrapRelationExpr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_bootstrapRelationExpr___closed__5_value_aux_0),((lean_object*)&l_Lean_bootstrapRelationName___closed__21_value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l_Lean_bootstrapRelationExpr___closed__5 = (const lean_object*)&l_Lean_bootstrapRelationExpr___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_bootstrapRelationExpr(lean_object*);
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natLEPred___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natLEPred___closed__0;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natLEPred___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natLEPred___closed__1;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natLEPred___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natLEPred___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_natLEPred;
LEAN_EXPORT lean_object* l_Lean_mkNatLE(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natEqPred___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natEqPred___closed__0;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natEqPred___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natEqPred___closed__1;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natEqPred___closed__2;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natEqPred___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natEqPred___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_natEqPred;
LEAN_EXPORT lean_object* l_Lean_mkNatEq(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Expr_0__Lean_propEq___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_propEq___closed__0;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_propEq___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_propEq___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_propEq;
LEAN_EXPORT lean_object* l_Lean_mkPropEq(lean_object*, lean_object*);
static const lean_string_object l_Lean_Int_mkType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Int_mkType___closed__0 = (const lean_object*)&l_Lean_Int_mkType___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l_Lean_Int_mkType___closed__1 = (const lean_object*)&l_Lean_Int_mkType___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkType___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkType;
static const lean_string_object l_Lean_Int_mkInstNeg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNegInt"};
static const lean_object* l_Lean_Int_mkInstNeg___closed__0 = (const lean_object*)&l_Lean_Int_mkInstNeg___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstNeg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstNeg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstNeg___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstNeg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 233, 1, 211, 122, 77, 88)}};
static const lean_object* l_Lean_Int_mkInstNeg___closed__1 = (const lean_object*)&l_Lean_Int_mkInstNeg___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstNeg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstNeg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstNeg;
static const lean_string_object l_Lean_Int_mkInstAdd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instAdd"};
static const lean_object* l_Lean_Int_mkInstAdd___closed__0 = (const lean_object*)&l_Lean_Int_mkInstAdd___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstAdd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstAdd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstAdd___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstAdd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 99, 69, 75, 84, 154, 200, 179)}};
static const lean_object* l_Lean_Int_mkInstAdd___closed__1 = (const lean_object*)&l_Lean_Int_mkInstAdd___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstAdd___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstAdd___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstAdd;
static lean_once_cell_t l_Lean_Int_mkInstHAdd___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstHAdd___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstHAdd;
static const lean_string_object l_Lean_Int_mkInstSub___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instSub"};
static const lean_object* l_Lean_Int_mkInstSub___closed__0 = (const lean_object*)&l_Lean_Int_mkInstSub___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstSub___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstSub___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstSub___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstSub___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 85, 79, 77, 38, 86, 116, 189)}};
static const lean_object* l_Lean_Int_mkInstSub___closed__1 = (const lean_object*)&l_Lean_Int_mkInstSub___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstSub___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstSub___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstSub;
static lean_once_cell_t l_Lean_Int_mkInstHSub___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstHSub___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstHSub;
static const lean_string_object l_Lean_Int_mkInstMul___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instMul"};
static const lean_object* l_Lean_Int_mkInstMul___closed__0 = (const lean_object*)&l_Lean_Int_mkInstMul___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstMul___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstMul___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstMul___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstMul___closed__0_value),LEAN_SCALAR_PTR_LITERAL(101, 121, 189, 72, 180, 169, 35, 121)}};
static const lean_object* l_Lean_Int_mkInstMul___closed__1 = (const lean_object*)&l_Lean_Int_mkInstMul___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstMul___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstMul___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstMul;
static lean_once_cell_t l_Lean_Int_mkInstHMul___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstHMul___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstHMul;
static const lean_ctor_object l_Lean_Int_mkInstDiv___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstDiv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstDiv___closed__0_value_aux_0),((lean_object*)&l_Lean_Nat_mkInstDiv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(154, 154, 103, 19, 118, 118, 20, 12)}};
static const lean_object* l_Lean_Int_mkInstDiv___closed__0 = (const lean_object*)&l_Lean_Int_mkInstDiv___closed__0_value;
static lean_once_cell_t l_Lean_Int_mkInstDiv___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstDiv___closed__1;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstDiv;
static lean_once_cell_t l_Lean_Int_mkInstHDiv___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstHDiv___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstHDiv;
static const lean_ctor_object l_Lean_Int_mkInstMod___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstMod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstMod___closed__0_value_aux_0),((lean_object*)&l_Lean_Nat_mkInstMod___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 18, 147, 153, 76, 63, 153, 183)}};
static const lean_object* l_Lean_Int_mkInstMod___closed__0 = (const lean_object*)&l_Lean_Int_mkInstMod___closed__0_value;
static lean_once_cell_t l_Lean_Int_mkInstMod___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstMod___closed__1;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstMod;
static lean_once_cell_t l_Lean_Int_mkInstHMod___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstHMod___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstHMod;
static const lean_string_object l_Lean_Int_mkInstPow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNatPow"};
static const lean_object* l_Lean_Int_mkInstPow___closed__0 = (const lean_object*)&l_Lean_Int_mkInstPow___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstPow___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstPow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstPow___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstPow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 111, 246, 9, 99, 98, 200, 100)}};
static const lean_object* l_Lean_Int_mkInstPow___closed__1 = (const lean_object*)&l_Lean_Int_mkInstPow___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstPow___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstPow___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstPow;
static lean_once_cell_t l_Lean_Int_mkInstPowNat___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstPowNat___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstPowNat;
static lean_once_cell_t l_Lean_Int_mkInstHPow___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstHPow___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstHPow;
static const lean_string_object l_Lean_Int_mkInstLT___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLTInt"};
static const lean_object* l_Lean_Int_mkInstLT___closed__0 = (const lean_object*)&l_Lean_Int_mkInstLT___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstLT___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstLT___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstLT___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstLT___closed__0_value),LEAN_SCALAR_PTR_LITERAL(174, 212, 102, 196, 69, 170, 149, 126)}};
static const lean_object* l_Lean_Int_mkInstLT___closed__1 = (const lean_object*)&l_Lean_Int_mkInstLT___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstLT___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstLT___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstLT;
static const lean_string_object l_Lean_Int_mkInstLE___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLEInt"};
static const lean_object* l_Lean_Int_mkInstLE___closed__0 = (const lean_object*)&l_Lean_Int_mkInstLE___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstLE___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstLE___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstLE___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstLE___closed__0_value),LEAN_SCALAR_PTR_LITERAL(190, 143, 147, 243, 104, 145, 221, 241)}};
static const lean_object* l_Lean_Int_mkInstLE___closed__1 = (const lean_object*)&l_Lean_Int_mkInstLE___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstLE___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstLE___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstLE;
static const lean_string_object l_Lean_Int_mkInstNatCast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "instNatCastInt"};
static const lean_object* l_Lean_Int_mkInstNatCast___closed__0 = (const lean_object*)&l_Lean_Int_mkInstNatCast___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstNatCast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkInstNatCast___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 224, 75, 57, 255, 108, 159, 197)}};
static const lean_object* l_Lean_Int_mkInstNatCast___closed__1 = (const lean_object*)&l_Lean_Int_mkInstNatCast___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstNatCast___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstNatCast___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstNatCast;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intNegFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intNegFn___closed__0;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intNegFn___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intNegFn___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intNegFn;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intAddFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intAddFn___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intAddFn;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intSubFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intSubFn___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intSubFn;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intMulFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intMulFn___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intMulFn;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intDivFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intDivFn___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intDivFn;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intModFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intModFn___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intModFn;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intPowNatFn;
static const lean_string_object l___private_Lean_Expr_0__Lean_intNatCastFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "NatCast"};
static const lean_object* l___private_Lean_Expr_0__Lean_intNatCastFn___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_intNatCastFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "natCast"};
static const lean_object* l___private_Lean_Expr_0__Lean_intNatCastFn___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__1_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 128, 63, 191, 243, 154, 52, 80)}};
static const lean_ctor_object l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 224, 192, 179, 253, 143, 7, 98)}};
static const lean_object* l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2 = (const lean_object*)&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intNatCastFn;
LEAN_EXPORT lean_object* l_Lean_mkIntNeg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntAdd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntSub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntMul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntDiv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntMod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntNatCast(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntPowNat(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intLEPred___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intLEPred___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intLEPred;
LEAN_EXPORT lean_object* l_Lean_mkIntLE(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intLTPred___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intLTPred___closed__0;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intLTPred___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intLTPred___closed__1;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intLTPred___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intLTPred___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intLTPred;
LEAN_EXPORT lean_object* l_Lean_mkIntLT(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intEqPred___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intEqPred___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intEqPred;
LEAN_EXPORT lean_object* l_Lean_mkIntEq(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkIntDvd___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkIntDvd___closed__0;
static lean_once_cell_t l_Lean_mkIntDvd___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkIntDvd___closed__1;
static const lean_string_object l_Lean_mkIntDvd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instDvd"};
static const lean_object* l_Lean_mkIntDvd___closed__2 = (const lean_object*)&l_Lean_mkIntDvd___closed__2_value;
static const lean_ctor_object l_Lean_mkIntDvd___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_mkIntDvd___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkIntDvd___closed__3_value_aux_0),((lean_object*)&l_Lean_mkIntDvd___closed__2_value),LEAN_SCALAR_PTR_LITERAL(164, 20, 243, 72, 185, 226, 91, 120)}};
static const lean_object* l_Lean_mkIntDvd___closed__3 = (const lean_object*)&l_Lean_mkIntDvd___closed__3_value;
static lean_once_cell_t l_Lean_mkIntDvd___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkIntDvd___closed__4;
LEAN_EXPORT lean_object* l_Lean_mkIntDvd(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkIntLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instOfNat"};
static const lean_object* l_Lean_mkIntLit___closed__0 = (const lean_object*)&l_Lean_mkIntLit___closed__0_value;
static const lean_ctor_object l_Lean_mkIntLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkIntLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 68, 253, 199, 38, 151, 242, 146)}};
static const lean_object* l_Lean_mkIntLit___closed__1 = (const lean_object*)&l_Lean_mkIntLit___closed__1_value;
static lean_once_cell_t l_Lean_mkIntLit___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkIntLit___closed__2;
static lean_once_cell_t l_Lean_mkIntLit___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkIntLit___closed__3;
LEAN_EXPORT lean_object* l_Lean_mkIntLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntLit___boxed(lean_object*);
static const lean_string_object l_Lean_reflBoolTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l_Lean_reflBoolTrue___closed__0 = (const lean_object*)&l_Lean_reflBoolTrue___closed__0_value;
static const lean_ctor_object l_Lean_reflBoolTrue___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_isLHSGoal_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_reflBoolTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_reflBoolTrue___closed__1_value_aux_0),((lean_object*)&l_Lean_reflBoolTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l_Lean_reflBoolTrue___closed__1 = (const lean_object*)&l_Lean_reflBoolTrue___closed__1_value;
static lean_once_cell_t l_Lean_reflBoolTrue___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolTrue___closed__2;
static lean_once_cell_t l_Lean_reflBoolTrue___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolTrue___closed__3;
static lean_once_cell_t l_Lean_reflBoolTrue___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolTrue___closed__4;
static const lean_ctor_object l_Lean_reflBoolTrue___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isBoolFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l_Lean_reflBoolTrue___closed__5 = (const lean_object*)&l_Lean_reflBoolTrue___closed__5_value;
static lean_once_cell_t l_Lean_reflBoolTrue___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolTrue___closed__6;
static lean_once_cell_t l_Lean_reflBoolTrue___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolTrue___closed__7;
static lean_once_cell_t l_Lean_reflBoolTrue___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolTrue___closed__8;
LEAN_EXPORT lean_object* l_Lean_reflBoolTrue;
static lean_once_cell_t l_Lean_reflBoolFalse___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolFalse___closed__0;
static lean_once_cell_t l_Lean_reflBoolFalse___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolFalse___closed__1;
LEAN_EXPORT lean_object* l_Lean_reflBoolFalse;
static const lean_string_object l_Lean_eagerReflBoolTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "eagerReduce"};
static const lean_object* l_Lean_eagerReflBoolTrue___closed__0 = (const lean_object*)&l_Lean_eagerReflBoolTrue___closed__0_value;
static const lean_ctor_object l_Lean_eagerReflBoolTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_eagerReflBoolTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(238, 243, 67, 12, 220, 84, 120, 222)}};
static const lean_object* l_Lean_eagerReflBoolTrue___closed__1 = (const lean_object*)&l_Lean_eagerReflBoolTrue___closed__1_value;
static lean_once_cell_t l_Lean_eagerReflBoolTrue___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_eagerReflBoolTrue___closed__2;
static lean_once_cell_t l_Lean_eagerReflBoolTrue___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_eagerReflBoolTrue___closed__3;
static lean_once_cell_t l_Lean_eagerReflBoolTrue___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_eagerReflBoolTrue___closed__4;
LEAN_EXPORT lean_object* l_Lean_eagerReflBoolTrue;
static lean_once_cell_t l_Lean_eagerReflBoolFalse___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_eagerReflBoolFalse___closed__0;
static lean_once_cell_t l_Lean_eagerReflBoolFalse___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_eagerReflBoolFalse___closed__1;
LEAN_EXPORT lean_object* l_Lean_eagerReflBoolFalse;
static const lean_string_object l_Lean_Expr_replaceFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Expr.replaceFn"};
static const lean_object* l_Lean_Expr_replaceFn___closed__0 = (const lean_object*)&l_Lean_Expr_replaceFn___closed__0_value;
static const lean_string_object l_Lean_Expr_replaceFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "function application or constant expected"};
static const lean_object* l_Lean_Expr_replaceFn___closed__1 = (const lean_object*)&l_Lean_Expr_replaceFn___closed__1_value;
static lean_once_cell_t l_Lean_Expr_replaceFn___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_replaceFn___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFn(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Expr_0__Lean_initFn_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__spec__0(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (lean_obj_tag(v_x_1_) == 0)
{
if (lean_obj_tag(v_x_2_) == 0)
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
else
{
uint8_t v___x_4_; 
v___x_4_ = 0;
return v___x_4_;
}
}
else
{
if (lean_obj_tag(v_x_2_) == 0)
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
else
{
lean_object* v_val_6_; lean_object* v_val_7_; uint8_t v___x_8_; 
v_val_6_ = lean_ctor_get(v_x_1_, 0);
v_val_7_ = lean_ctor_get(v_x_2_, 0);
v___x_8_ = lean_string_dec_eq(v_val_6_, v_val_7_);
return v___x_8_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Expr_0__Lean_initFn_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__spec__0___boxed(lean_object* v_x_9_, lean_object* v_x_10_){
_start:
{
uint8_t v_res_11_; lean_object* v_r_12_; 
v_res_11_ = l_instBEqOption_beq___at___00__private_Lean_Expr_0__Lean_initFn_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__spec__0(v_x_9_, v_x_10_);
lean_dec(v_x_10_);
lean_dec(v_x_9_);
v_r_12_ = lean_box(v_res_11_);
return v_r_12_;
}
}
static uint8_t _init_l___private_Lean_Expr_0__Lean_initFn___closed__1_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_14_; uint8_t v___x_15_; 
v___x_14_ = lean_box(0);
v___x_15_ = lean_internal_is_stage0(v___x_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_initFn_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_20_; lean_object* v___x_21_; uint8_t v___x_22_; 
v___x_20_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_initFn___closed__0_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2_));
v___x_21_ = lean_io_getenv(v___x_20_);
v___x_22_ = lean_uint8_once(&l___private_Lean_Expr_0__Lean_initFn___closed__1_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2_, &l___private_Lean_Expr_0__Lean_initFn___closed__1_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__once, _init_l___private_Lean_Expr_0__Lean_initFn___closed__1_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2_);
if (v___x_22_ == 0)
{
lean_object* v___x_23_; lean_object* v___x_24_; 
lean_dec(v___x_21_);
v___x_23_ = lean_box(v___x_22_);
v___x_24_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_24_, 0, v___x_23_);
return v___x_24_;
}
else
{
lean_object* v___x_25_; uint8_t v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_25_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_initFn___closed__3_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2_));
v___x_26_ = l_instBEqOption_beq___at___00__private_Lean_Expr_0__Lean_initFn_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2__spec__0(v___x_21_, v___x_25_);
lean_dec(v___x_21_);
v___x_27_ = lean_box(v___x_26_);
v___x_28_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_28_, 0, v___x_27_);
return v___x_28_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_initFn_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2____boxed(lean_object* v_a_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l___private_Lean_Expr_0__Lean_initFn_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2_();
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_bootstrapRelationName(lean_object* v_n_63_){
_start:
{
uint8_t v___x_64_; 
v___x_64_ = l_Lean_bootstrapUppercaseRelations;
if (v___x_64_ == 0)
{
lean_inc(v_n_63_);
return v_n_63_;
}
else
{
if (lean_obj_tag(v_n_63_) == 1)
{
lean_object* v_pre_65_; 
v_pre_65_ = lean_ctor_get(v_n_63_, 0);
if (lean_obj_tag(v_pre_65_) == 1)
{
lean_object* v_pre_66_; 
v_pre_66_ = lean_ctor_get(v_pre_65_, 0);
if (lean_obj_tag(v_pre_66_) == 0)
{
lean_object* v_str_67_; lean_object* v_str_68_; lean_object* v___x_69_; uint8_t v___x_70_; 
v_str_67_ = lean_ctor_get(v_n_63_, 1);
v_str_68_ = lean_ctor_get(v_pre_65_, 1);
v___x_69_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__0));
v___x_70_ = lean_string_dec_eq(v_str_68_, v___x_69_);
if (v___x_70_ == 0)
{
lean_object* v___x_71_; uint8_t v___x_72_; 
v___x_71_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__1));
v___x_72_ = lean_string_dec_eq(v_str_68_, v___x_71_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; uint8_t v___x_74_; 
v___x_73_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__2));
v___x_74_ = lean_string_dec_eq(v_str_68_, v___x_73_);
if (v___x_74_ == 0)
{
lean_object* v___x_75_; uint8_t v___x_76_; 
v___x_75_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__3));
v___x_76_ = lean_string_dec_eq(v_str_68_, v___x_75_);
if (v___x_76_ == 0)
{
lean_object* v___x_77_; uint8_t v___x_78_; 
v___x_77_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__4));
v___x_78_ = lean_string_dec_eq(v_str_68_, v___x_77_);
if (v___x_78_ == 0)
{
lean_object* v___x_79_; uint8_t v___x_80_; 
v___x_79_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__5));
v___x_80_ = lean_string_dec_eq(v_str_68_, v___x_79_);
if (v___x_80_ == 0)
{
lean_object* v___x_81_; uint8_t v___x_82_; 
v___x_81_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__6));
v___x_82_ = lean_string_dec_eq(v_str_68_, v___x_81_);
if (v___x_82_ == 0)
{
lean_inc_ref(v_n_63_);
return v_n_63_;
}
else
{
lean_object* v___x_83_; uint8_t v___x_84_; 
v___x_83_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__7));
v___x_84_ = lean_string_dec_eq(v_str_67_, v___x_83_);
if (v___x_84_ == 0)
{
lean_inc_ref(v_n_63_);
return v_n_63_;
}
else
{
lean_object* v___x_85_; 
v___x_85_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__9));
return v___x_85_;
}
}
}
else
{
lean_object* v___x_86_; uint8_t v___x_87_; 
v___x_86_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__10));
v___x_87_ = lean_string_dec_eq(v_str_67_, v___x_86_);
if (v___x_87_ == 0)
{
lean_inc_ref(v_n_63_);
return v_n_63_;
}
else
{
lean_object* v___x_88_; 
v___x_88_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__12));
return v___x_88_;
}
}
}
else
{
lean_object* v___x_89_; uint8_t v___x_90_; 
v___x_89_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__13));
v___x_90_ = lean_string_dec_eq(v_str_67_, v___x_89_);
if (v___x_90_ == 0)
{
lean_inc_ref(v_n_63_);
return v_n_63_;
}
else
{
lean_object* v___x_91_; 
v___x_91_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__14));
return v___x_91_;
}
}
}
else
{
lean_object* v___x_92_; uint8_t v___x_93_; 
v___x_92_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__15));
v___x_93_ = lean_string_dec_eq(v_str_67_, v___x_92_);
if (v___x_93_ == 0)
{
lean_inc_ref(v_n_63_);
return v_n_63_;
}
else
{
lean_object* v___x_94_; 
v___x_94_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__16));
return v___x_94_;
}
}
}
else
{
lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_95_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__17));
v___x_96_ = lean_string_dec_eq(v_str_67_, v___x_95_);
if (v___x_96_ == 0)
{
lean_inc_ref(v_n_63_);
return v_n_63_;
}
else
{
lean_object* v___x_97_; 
v___x_97_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__18));
return v___x_97_;
}
}
}
else
{
lean_object* v___x_98_; uint8_t v___x_99_; 
v___x_98_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__19));
v___x_99_ = lean_string_dec_eq(v_str_67_, v___x_98_);
if (v___x_99_ == 0)
{
lean_inc_ref(v_n_63_);
return v_n_63_;
}
else
{
lean_object* v___x_100_; 
v___x_100_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__20));
return v___x_100_;
}
}
}
else
{
lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_101_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__21));
v___x_102_ = lean_string_dec_eq(v_str_67_, v___x_101_);
if (v___x_102_ == 0)
{
lean_inc_ref(v_n_63_);
return v_n_63_;
}
else
{
lean_object* v___x_103_; 
v___x_103_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__22));
return v___x_103_;
}
}
}
else
{
lean_inc_ref(v_n_63_);
return v_n_63_;
}
}
else
{
lean_inc_ref(v_n_63_);
return v_n_63_;
}
}
else
{
lean_inc(v_n_63_);
return v_n_63_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_bootstrapRelationName___boxed(lean_object* v_n_104_){
_start:
{
lean_object* v_res_105_; 
v_res_105_ = l_Lean_bootstrapRelationName(v_n_104_);
lean_dec(v_n_104_);
return v_res_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_ctorIdx___impl(lean_object* v_x_106_){
_start:
{
lean_object* v___x_107_; 
v___x_107_ = lean_obj_tag_nat(v_x_106_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_ctorIdx___impl___boxed(lean_object* v_x_108_){
_start:
{
lean_object* v_res_109_; 
v_res_109_ = l_Lean_Literal_ctorIdx___impl(v_x_108_);
lean_dec_ref(v_x_108_);
return v_res_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_ctorElim___redArg(lean_object* v_t_110_, lean_object* v_k_111_){
_start:
{
if (lean_obj_tag(v_t_110_) == 0)
{
lean_object* v_val_112_; lean_object* v___x_113_; 
v_val_112_ = lean_ctor_get(v_t_110_, 0);
lean_inc(v_val_112_);
lean_dec_ref_known(v_t_110_, 1);
v___x_113_ = lean_apply_1(v_k_111_, v_val_112_);
return v___x_113_;
}
else
{
lean_object* v_val_114_; lean_object* v___x_115_; 
v_val_114_ = lean_ctor_get(v_t_110_, 0);
lean_inc_ref(v_val_114_);
lean_dec_ref(v_t_110_);
v___x_115_ = lean_apply_1(v_k_111_, v_val_114_);
return v___x_115_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_ctorElim(lean_object* v_motive_116_, lean_object* v_ctorIdx_117_, lean_object* v_t_118_, lean_object* v_h_119_, lean_object* v_k_120_){
_start:
{
lean_object* v___x_121_; 
v___x_121_ = l_Lean_Literal_ctorElim___redArg(v_t_118_, v_k_120_);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_ctorElim___boxed(lean_object* v_motive_122_, lean_object* v_ctorIdx_123_, lean_object* v_t_124_, lean_object* v_h_125_, lean_object* v_k_126_){
_start:
{
lean_object* v_res_127_; 
v_res_127_ = l_Lean_Literal_ctorElim(v_motive_122_, v_ctorIdx_123_, v_t_124_, v_h_125_, v_k_126_);
lean_dec(v_ctorIdx_123_);
return v_res_127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_natVal_elim___redArg(lean_object* v_t_128_, lean_object* v_natVal_129_){
_start:
{
lean_object* v___x_130_; 
v___x_130_ = l_Lean_Literal_ctorElim___redArg(v_t_128_, v_natVal_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_natVal_elim(lean_object* v_motive_131_, lean_object* v_t_132_, lean_object* v_h_133_, lean_object* v_natVal_134_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = l_Lean_Literal_ctorElim___redArg(v_t_132_, v_natVal_134_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_strVal_elim___redArg(lean_object* v_t_136_, lean_object* v_strVal_137_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = l_Lean_Literal_ctorElim___redArg(v_t_136_, v_strVal_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_strVal_elim(lean_object* v_motive_139_, lean_object* v_t_140_, lean_object* v_h_141_, lean_object* v_strVal_142_){
_start:
{
lean_object* v___x_143_; 
v___x_143_ = l_Lean_Literal_ctorElim___redArg(v_t_140_, v_strVal_142_);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_byteArrayVal_elim___redArg(lean_object* v_t_144_, lean_object* v_byteArrayVal_145_){
_start:
{
lean_object* v___x_146_; 
v___x_146_ = l_Lean_Literal_ctorElim___redArg(v_t_144_, v_byteArrayVal_145_);
return v___x_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_byteArrayVal_elim(lean_object* v_motive_147_, lean_object* v_t_148_, lean_object* v_h_149_, lean_object* v_byteArrayVal_150_){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = l_Lean_Literal_ctorElim___redArg(v_t_148_, v_byteArrayVal_150_);
return v___x_151_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqLiteral_beq(lean_object* v_x_156_, lean_object* v_x_157_){
_start:
{
switch(lean_obj_tag(v_x_156_))
{
case 0:
{
if (lean_obj_tag(v_x_157_) == 0)
{
lean_object* v_val_158_; lean_object* v_val_159_; uint8_t v___x_160_; 
v_val_158_ = lean_ctor_get(v_x_156_, 0);
v_val_159_ = lean_ctor_get(v_x_157_, 0);
v___x_160_ = lean_nat_dec_eq(v_val_158_, v_val_159_);
return v___x_160_;
}
else
{
uint8_t v___x_161_; 
v___x_161_ = 0;
return v___x_161_;
}
}
case 1:
{
if (lean_obj_tag(v_x_157_) == 1)
{
lean_object* v_val_162_; lean_object* v_val_163_; uint8_t v___x_164_; 
v_val_162_ = lean_ctor_get(v_x_156_, 0);
v_val_163_ = lean_ctor_get(v_x_157_, 0);
v___x_164_ = lean_string_dec_eq(v_val_162_, v_val_163_);
return v___x_164_;
}
else
{
uint8_t v___x_165_; 
v___x_165_ = 0;
return v___x_165_;
}
}
default: 
{
if (lean_obj_tag(v_x_157_) == 2)
{
lean_object* v_val_166_; lean_object* v_val_167_; uint8_t v___x_168_; 
v_val_166_ = lean_ctor_get(v_x_156_, 0);
v_val_167_ = lean_ctor_get(v_x_157_, 0);
v___x_168_ = lean_sarray_dec_eq(v_val_166_, v_val_167_);
return v___x_168_;
}
else
{
uint8_t v___x_169_; 
v___x_169_ = 0;
return v___x_169_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqLiteral_beq___boxed(lean_object* v_x_170_, lean_object* v_x_171_){
_start:
{
uint8_t v_res_172_; lean_object* v_r_173_; 
v_res_172_ = l_Lean_instBEqLiteral_beq(v_x_170_, v_x_171_);
lean_dec_ref(v_x_171_);
lean_dec_ref(v_x_170_);
v_r_173_ = lean_box(v_res_172_);
return v_r_173_;
}
}
static lean_object* _init_l_Lean_instReprLiteral_repr___closed__3(void){
_start:
{
lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_182_ = lean_unsigned_to_nat(2u);
v___x_183_ = lean_nat_to_int(v___x_182_);
return v___x_183_;
}
}
static lean_object* _init_l_Lean_instReprLiteral_repr___closed__4(void){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_184_ = lean_unsigned_to_nat(1u);
v___x_185_ = lean_nat_to_int(v___x_184_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLiteral_repr(lean_object* v_x_198_, lean_object* v_prec_199_){
_start:
{
switch(lean_obj_tag(v_x_198_))
{
case 0:
{
lean_object* v_val_200_; lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_220_; 
v_val_200_ = lean_ctor_get(v_x_198_, 0);
v_isSharedCheck_220_ = !lean_is_exclusive(v_x_198_);
if (v_isSharedCheck_220_ == 0)
{
v___x_202_ = v_x_198_;
v_isShared_203_ = v_isSharedCheck_220_;
goto v_resetjp_201_;
}
else
{
lean_inc(v_val_200_);
lean_dec(v_x_198_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_220_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
lean_object* v___y_205_; lean_object* v___x_216_; uint8_t v___x_217_; 
v___x_216_ = lean_unsigned_to_nat(1024u);
v___x_217_ = lean_nat_dec_le(v___x_216_, v_prec_199_);
if (v___x_217_ == 0)
{
lean_object* v___x_218_; 
v___x_218_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_205_ = v___x_218_;
goto v___jp_204_;
}
else
{
lean_object* v___x_219_; 
v___x_219_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_205_ = v___x_219_;
goto v___jp_204_;
}
v___jp_204_:
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_209_; 
v___x_206_ = ((lean_object*)(l_Lean_instReprLiteral_repr___closed__2));
v___x_207_ = l_Nat_reprFast(v_val_200_);
lean_dec(v_val_200_);
if (v_isShared_203_ == 0)
{
lean_ctor_set_tag(v___x_202_, 3);
lean_ctor_set(v___x_202_, 0, v___x_207_);
v___x_209_ = v___x_202_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v___x_207_);
v___x_209_ = v_reuseFailAlloc_215_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
lean_object* v___x_210_; lean_object* v___x_211_; uint8_t v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_210_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_210_, 0, v___x_206_);
lean_ctor_set(v___x_210_, 1, v___x_209_);
lean_inc(v___y_205_);
v___x_211_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_211_, 0, v___y_205_);
lean_ctor_set(v___x_211_, 1, v___x_210_);
v___x_212_ = 0;
v___x_213_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_213_, 0, v___x_211_);
lean_ctor_set_uint8(v___x_213_, sizeof(void*)*1, v___x_212_);
v___x_214_ = l_Repr_addAppParen(v___x_213_, v_prec_199_);
return v___x_214_;
}
}
}
}
case 1:
{
lean_object* v_val_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_241_; 
v_val_221_ = lean_ctor_get(v_x_198_, 0);
v_isSharedCheck_241_ = !lean_is_exclusive(v_x_198_);
if (v_isSharedCheck_241_ == 0)
{
v___x_223_ = v_x_198_;
v_isShared_224_ = v_isSharedCheck_241_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_val_221_);
lean_dec(v_x_198_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_241_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v___y_226_; lean_object* v___x_237_; uint8_t v___x_238_; 
v___x_237_ = lean_unsigned_to_nat(1024u);
v___x_238_ = lean_nat_dec_le(v___x_237_, v_prec_199_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; 
v___x_239_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_226_ = v___x_239_;
goto v___jp_225_;
}
else
{
lean_object* v___x_240_; 
v___x_240_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_226_ = v___x_240_;
goto v___jp_225_;
}
v___jp_225_:
{
lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_230_; 
v___x_227_ = ((lean_object*)(l_Lean_instReprLiteral_repr___closed__7));
v___x_228_ = l_String_quote(v_val_221_);
if (v_isShared_224_ == 0)
{
lean_ctor_set_tag(v___x_223_, 3);
lean_ctor_set(v___x_223_, 0, v___x_228_);
v___x_230_ = v___x_223_;
goto v_reusejp_229_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v___x_228_);
v___x_230_ = v_reuseFailAlloc_236_;
goto v_reusejp_229_;
}
v_reusejp_229_:
{
lean_object* v___x_231_; lean_object* v___x_232_; uint8_t v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_231_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_231_, 0, v___x_227_);
lean_ctor_set(v___x_231_, 1, v___x_230_);
lean_inc(v___y_226_);
v___x_232_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_232_, 0, v___y_226_);
lean_ctor_set(v___x_232_, 1, v___x_231_);
v___x_233_ = 0;
v___x_234_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_234_, 0, v___x_232_);
lean_ctor_set_uint8(v___x_234_, sizeof(void*)*1, v___x_233_);
v___x_235_ = l_Repr_addAppParen(v___x_234_, v_prec_199_);
return v___x_235_;
}
}
}
}
default: 
{
lean_object* v_val_242_; lean_object* v___x_244_; uint8_t v_isShared_245_; uint8_t v_isSharedCheck_262_; 
v_val_242_ = lean_ctor_get(v_x_198_, 0);
v_isSharedCheck_262_ = !lean_is_exclusive(v_x_198_);
if (v_isSharedCheck_262_ == 0)
{
v___x_244_ = v_x_198_;
v_isShared_245_ = v_isSharedCheck_262_;
goto v_resetjp_243_;
}
else
{
lean_inc(v_val_242_);
lean_dec(v_x_198_);
v___x_244_ = lean_box(0);
v_isShared_245_ = v_isSharedCheck_262_;
goto v_resetjp_243_;
}
v_resetjp_243_:
{
lean_object* v___y_247_; lean_object* v___x_258_; uint8_t v___x_259_; 
v___x_258_ = lean_unsigned_to_nat(1024u);
v___x_259_ = lean_nat_dec_le(v___x_258_, v_prec_199_);
if (v___x_259_ == 0)
{
lean_object* v___x_260_; 
v___x_260_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_247_ = v___x_260_;
goto v___jp_246_;
}
else
{
lean_object* v___x_261_; 
v___x_261_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_247_ = v___x_261_;
goto v___jp_246_;
}
v___jp_246_:
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_251_; 
v___x_248_ = ((lean_object*)(l_Lean_instReprLiteral_repr___closed__10));
v___x_249_ = l_ByteArray_quote(v_val_242_);
lean_dec_ref(v_val_242_);
if (v_isShared_245_ == 0)
{
lean_ctor_set_tag(v___x_244_, 3);
lean_ctor_set(v___x_244_, 0, v___x_249_);
v___x_251_ = v___x_244_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v___x_249_);
v___x_251_ = v_reuseFailAlloc_257_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_252_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_248_);
lean_ctor_set(v___x_252_, 1, v___x_251_);
lean_inc(v___y_247_);
v___x_253_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_253_, 0, v___y_247_);
lean_ctor_set(v___x_253_, 1, v___x_252_);
v___x_254_ = 0;
v___x_255_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_255_, 0, v___x_253_);
lean_ctor_set_uint8(v___x_255_, sizeof(void*)*1, v___x_254_);
v___x_256_ = l_Repr_addAppParen(v___x_255_, v_prec_199_);
return v___x_256_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLiteral_repr___boxed(lean_object* v_x_263_, lean_object* v_prec_264_){
_start:
{
lean_object* v_res_265_; 
v_res_265_ = l_Lean_instReprLiteral_repr(v_x_263_, v_prec_264_);
lean_dec(v_prec_264_);
return v_res_265_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_natHash___boxed(lean_object* v_n_269_){
_start:
{
uint64_t v_res_270_; lean_object* v_r_271_; 
v_res_270_ = lean_nat_hash(v_n_269_);
lean_dec(v_n_269_);
v_r_271_ = lean_box_uint64(v_res_270_);
return v_r_271_;
}
}
LEAN_EXPORT uint64_t l_Lean_Literal_hash(lean_object* v_x_272_){
_start:
{
switch(lean_obj_tag(v_x_272_))
{
case 0:
{
lean_object* v_val_273_; uint64_t v___x_274_; 
v_val_273_ = lean_ctor_get(v_x_272_, 0);
v___x_274_ = lean_nat_hash(v_val_273_);
return v___x_274_;
}
case 1:
{
lean_object* v_val_275_; uint64_t v___x_276_; 
v_val_275_ = lean_ctor_get(v_x_272_, 0);
v___x_276_ = lean_string_hash(v_val_275_);
return v___x_276_;
}
default: 
{
lean_object* v_val_277_; uint64_t v___x_278_; 
v_val_277_ = lean_ctor_get(v_x_272_, 0);
v___x_278_ = lean_byte_array_hash(v_val_277_);
return v___x_278_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_hash___boxed(lean_object* v_x_279_){
_start:
{
uint64_t v_res_280_; lean_object* v_r_281_; 
v_res_280_ = l_Lean_Literal_hash(v_x_279_);
lean_dec_ref(v_x_279_);
v_r_281_ = lean_box_uint64(v_res_280_);
return v_r_281_;
}
}
LEAN_EXPORT uint8_t l_Lean_Literal_lt(lean_object* v_x_284_, lean_object* v_x_285_){
_start:
{
switch(lean_obj_tag(v_x_284_))
{
case 0:
{
if (lean_obj_tag(v_x_285_) == 0)
{
lean_object* v_val_286_; lean_object* v_val_287_; uint8_t v___x_288_; 
v_val_286_ = lean_ctor_get(v_x_284_, 0);
v_val_287_ = lean_ctor_get(v_x_285_, 0);
v___x_288_ = lean_nat_dec_lt(v_val_286_, v_val_287_);
return v___x_288_;
}
else
{
uint8_t v___x_289_; 
v___x_289_ = 1;
return v___x_289_;
}
}
case 1:
{
switch(lean_obj_tag(v_x_285_))
{
case 2:
{
uint8_t v___x_290_; 
v___x_290_ = 1;
return v___x_290_;
}
case 1:
{
lean_object* v_val_291_; lean_object* v_val_292_; uint8_t v___x_293_; 
v_val_291_ = lean_ctor_get(v_x_284_, 0);
v_val_292_ = lean_ctor_get(v_x_285_, 0);
v___x_293_ = lean_string_dec_lt(v_val_291_, v_val_292_);
return v___x_293_;
}
default: 
{
uint8_t v___x_294_; 
v___x_294_ = 0;
return v___x_294_;
}
}
}
default: 
{
if (lean_obj_tag(v_x_285_) == 2)
{
lean_object* v_val_295_; lean_object* v_val_296_; uint8_t v___x_297_; 
v_val_295_ = lean_ctor_get(v_x_284_, 0);
v_val_296_ = lean_ctor_get(v_x_285_, 0);
v___x_297_ = lean_byte_array_dec_lt(v_val_295_, v_val_296_);
return v___x_297_;
}
else
{
uint8_t v___x_298_; 
v___x_298_ = 0;
return v___x_298_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_lt___boxed(lean_object* v_x_299_, lean_object* v_x_300_){
_start:
{
uint8_t v_res_301_; lean_object* v_r_302_; 
v_res_301_ = l_Lean_Literal_lt(v_x_299_, v_x_300_);
lean_dec_ref(v_x_300_);
lean_dec_ref(v_x_299_);
v_r_302_ = lean_box(v_res_301_);
return v_r_302_;
}
}
static lean_object* _init_l_Lean_instLTLiteral(void){
_start:
{
lean_object* v___x_303_; 
v___x_303_ = lean_box(0);
return v___x_303_;
}
}
LEAN_EXPORT uint8_t l_Lean_instDecidableLtLiteral(lean_object* v_a_304_, lean_object* v_b_305_){
_start:
{
uint8_t v___x_306_; 
v___x_306_ = l_Lean_Literal_lt(v_a_304_, v_b_305_);
return v___x_306_;
}
}
LEAN_EXPORT lean_object* l_Lean_instDecidableLtLiteral___boxed(lean_object* v_a_307_, lean_object* v_b_308_){
_start:
{
uint8_t v_res_309_; lean_object* v_r_310_; 
v_res_309_ = l_Lean_instDecidableLtLiteral(v_a_307_, v_b_308_);
lean_dec_ref(v_b_308_);
lean_dec_ref(v_a_307_);
v_r_310_ = lean_box(v_res_309_);
return v_r_310_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorIdx___impl(uint8_t v_x_311_){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_312_ = lean_box(v_x_311_);
v___x_313_ = lean_obj_tag_nat(v___x_312_);
lean_dec(v___x_312_);
return v___x_313_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorIdx___impl___boxed(lean_object* v_x_314_){
_start:
{
uint8_t v_x_4__boxed_315_; lean_object* v_res_316_; 
v_x_4__boxed_315_ = lean_unbox(v_x_314_);
v_res_316_ = l_Lean_BinderInfo_ctorIdx___impl(v_x_4__boxed_315_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim___redArg(lean_object* v_k_317_){
_start:
{
lean_inc(v_k_317_);
return v_k_317_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim___redArg___boxed(lean_object* v_k_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l_Lean_BinderInfo_ctorElim___redArg(v_k_318_);
lean_dec(v_k_318_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim(lean_object* v_motive_320_, lean_object* v_ctorIdx_321_, uint8_t v_t_322_, lean_object* v_h_323_, lean_object* v_k_324_){
_start:
{
lean_inc(v_k_324_);
return v_k_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim___boxed(lean_object* v_motive_325_, lean_object* v_ctorIdx_326_, lean_object* v_t_327_, lean_object* v_h_328_, lean_object* v_k_329_){
_start:
{
uint8_t v_t_boxed_330_; lean_object* v_res_331_; 
v_t_boxed_330_ = lean_unbox(v_t_327_);
v_res_331_ = l_Lean_BinderInfo_ctorElim(v_motive_325_, v_ctorIdx_326_, v_t_boxed_330_, v_h_328_, v_k_329_);
lean_dec(v_k_329_);
lean_dec(v_ctorIdx_326_);
return v_res_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim___redArg(lean_object* v_default_332_){
_start:
{
lean_inc(v_default_332_);
return v_default_332_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim___redArg___boxed(lean_object* v_default_333_){
_start:
{
lean_object* v_res_334_; 
v_res_334_ = l_Lean_BinderInfo_default_elim___redArg(v_default_333_);
lean_dec(v_default_333_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim(lean_object* v_motive_335_, uint8_t v_t_336_, lean_object* v_h_337_, lean_object* v_default_338_){
_start:
{
lean_inc(v_default_338_);
return v_default_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim___boxed(lean_object* v_motive_339_, lean_object* v_t_340_, lean_object* v_h_341_, lean_object* v_default_342_){
_start:
{
uint8_t v_t_boxed_343_; lean_object* v_res_344_; 
v_t_boxed_343_ = lean_unbox(v_t_340_);
v_res_344_ = l_Lean_BinderInfo_default_elim(v_motive_339_, v_t_boxed_343_, v_h_341_, v_default_342_);
lean_dec(v_default_342_);
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim___redArg(lean_object* v_implicit_345_){
_start:
{
lean_inc(v_implicit_345_);
return v_implicit_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim___redArg___boxed(lean_object* v_implicit_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Lean_BinderInfo_implicit_elim___redArg(v_implicit_346_);
lean_dec(v_implicit_346_);
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim(lean_object* v_motive_348_, uint8_t v_t_349_, lean_object* v_h_350_, lean_object* v_implicit_351_){
_start:
{
lean_inc(v_implicit_351_);
return v_implicit_351_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim___boxed(lean_object* v_motive_352_, lean_object* v_t_353_, lean_object* v_h_354_, lean_object* v_implicit_355_){
_start:
{
uint8_t v_t_boxed_356_; lean_object* v_res_357_; 
v_t_boxed_356_ = lean_unbox(v_t_353_);
v_res_357_ = l_Lean_BinderInfo_implicit_elim(v_motive_352_, v_t_boxed_356_, v_h_354_, v_implicit_355_);
lean_dec(v_implicit_355_);
return v_res_357_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim___redArg(lean_object* v_strictImplicit_358_){
_start:
{
lean_inc(v_strictImplicit_358_);
return v_strictImplicit_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim___redArg___boxed(lean_object* v_strictImplicit_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l_Lean_BinderInfo_strictImplicit_elim___redArg(v_strictImplicit_359_);
lean_dec(v_strictImplicit_359_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim(lean_object* v_motive_361_, uint8_t v_t_362_, lean_object* v_h_363_, lean_object* v_strictImplicit_364_){
_start:
{
lean_inc(v_strictImplicit_364_);
return v_strictImplicit_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim___boxed(lean_object* v_motive_365_, lean_object* v_t_366_, lean_object* v_h_367_, lean_object* v_strictImplicit_368_){
_start:
{
uint8_t v_t_boxed_369_; lean_object* v_res_370_; 
v_t_boxed_369_ = lean_unbox(v_t_366_);
v_res_370_ = l_Lean_BinderInfo_strictImplicit_elim(v_motive_365_, v_t_boxed_369_, v_h_367_, v_strictImplicit_368_);
lean_dec(v_strictImplicit_368_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim___redArg(lean_object* v_instImplicit_371_){
_start:
{
lean_inc(v_instImplicit_371_);
return v_instImplicit_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim___redArg___boxed(lean_object* v_instImplicit_372_){
_start:
{
lean_object* v_res_373_; 
v_res_373_ = l_Lean_BinderInfo_instImplicit_elim___redArg(v_instImplicit_372_);
lean_dec(v_instImplicit_372_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim(lean_object* v_motive_374_, uint8_t v_t_375_, lean_object* v_h_376_, lean_object* v_instImplicit_377_){
_start:
{
lean_inc(v_instImplicit_377_);
return v_instImplicit_377_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim___boxed(lean_object* v_motive_378_, lean_object* v_t_379_, lean_object* v_h_380_, lean_object* v_instImplicit_381_){
_start:
{
uint8_t v_t_boxed_382_; lean_object* v_res_383_; 
v_t_boxed_382_ = lean_unbox(v_t_379_);
v_res_383_ = l_Lean_BinderInfo_instImplicit_elim(v_motive_378_, v_t_boxed_382_, v_h_380_, v_instImplicit_381_);
lean_dec(v_instImplicit_381_);
return v_res_383_;
}
}
static uint8_t _init_l_Lean_instInhabitedBinderInfo_default(void){
_start:
{
uint8_t v___x_384_; 
v___x_384_ = 0;
return v___x_384_;
}
}
static uint8_t _init_l_Lean_instInhabitedBinderInfo(void){
_start:
{
uint8_t v___x_385_; 
v___x_385_ = 0;
return v___x_385_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t v_x_386_, uint8_t v_y_387_){
_start:
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; uint8_t v___x_392_; 
v___x_388_ = lean_box(v_x_386_);
v___x_389_ = lean_obj_tag_nat(v___x_388_);
lean_dec(v___x_388_);
v___x_390_ = lean_box(v_y_387_);
v___x_391_ = lean_obj_tag_nat(v___x_390_);
lean_dec(v___x_390_);
v___x_392_ = lean_nat_dec_eq(v___x_389_, v___x_391_);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqBinderInfo_beq___boxed(lean_object* v_x_393_, lean_object* v_y_394_){
_start:
{
uint8_t v_x_24__boxed_395_; uint8_t v_y_25__boxed_396_; uint8_t v_res_397_; lean_object* v_r_398_; 
v_x_24__boxed_395_ = lean_unbox(v_x_393_);
v_y_25__boxed_396_ = lean_unbox(v_y_394_);
v_res_397_ = l_Lean_instBEqBinderInfo_beq(v_x_24__boxed_395_, v_y_25__boxed_396_);
v_r_398_ = lean_box(v_res_397_);
return v_r_398_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprBinderInfo_repr(uint8_t v_x_413_, lean_object* v_prec_414_){
_start:
{
lean_object* v___y_416_; lean_object* v___y_423_; lean_object* v___y_430_; lean_object* v___y_437_; 
switch(v_x_413_)
{
case 0:
{
lean_object* v___x_443_; uint8_t v___x_444_; 
v___x_443_ = lean_unsigned_to_nat(1024u);
v___x_444_ = lean_nat_dec_le(v___x_443_, v_prec_414_);
if (v___x_444_ == 0)
{
lean_object* v___x_445_; 
v___x_445_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_416_ = v___x_445_;
goto v___jp_415_;
}
else
{
lean_object* v___x_446_; 
v___x_446_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_416_ = v___x_446_;
goto v___jp_415_;
}
}
case 1:
{
lean_object* v___x_447_; uint8_t v___x_448_; 
v___x_447_ = lean_unsigned_to_nat(1024u);
v___x_448_ = lean_nat_dec_le(v___x_447_, v_prec_414_);
if (v___x_448_ == 0)
{
lean_object* v___x_449_; 
v___x_449_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_423_ = v___x_449_;
goto v___jp_422_;
}
else
{
lean_object* v___x_450_; 
v___x_450_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_423_ = v___x_450_;
goto v___jp_422_;
}
}
case 2:
{
lean_object* v___x_451_; uint8_t v___x_452_; 
v___x_451_ = lean_unsigned_to_nat(1024u);
v___x_452_ = lean_nat_dec_le(v___x_451_, v_prec_414_);
if (v___x_452_ == 0)
{
lean_object* v___x_453_; 
v___x_453_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_430_ = v___x_453_;
goto v___jp_429_;
}
else
{
lean_object* v___x_454_; 
v___x_454_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_430_ = v___x_454_;
goto v___jp_429_;
}
}
default: 
{
lean_object* v___x_455_; uint8_t v___x_456_; 
v___x_455_ = lean_unsigned_to_nat(1024u);
v___x_456_ = lean_nat_dec_le(v___x_455_, v_prec_414_);
if (v___x_456_ == 0)
{
lean_object* v___x_457_; 
v___x_457_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_437_ = v___x_457_;
goto v___jp_436_;
}
else
{
lean_object* v___x_458_; 
v___x_458_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_437_ = v___x_458_;
goto v___jp_436_;
}
}
}
v___jp_415_:
{
lean_object* v___x_417_; lean_object* v___x_418_; uint8_t v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_417_ = ((lean_object*)(l_Lean_instReprBinderInfo_repr___closed__1));
lean_inc(v___y_416_);
v___x_418_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_418_, 0, v___y_416_);
lean_ctor_set(v___x_418_, 1, v___x_417_);
v___x_419_ = 0;
v___x_420_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_420_, 0, v___x_418_);
lean_ctor_set_uint8(v___x_420_, sizeof(void*)*1, v___x_419_);
v___x_421_ = l_Repr_addAppParen(v___x_420_, v_prec_414_);
return v___x_421_;
}
v___jp_422_:
{
lean_object* v___x_424_; lean_object* v___x_425_; uint8_t v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_424_ = ((lean_object*)(l_Lean_instReprBinderInfo_repr___closed__3));
lean_inc(v___y_423_);
v___x_425_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_425_, 0, v___y_423_);
lean_ctor_set(v___x_425_, 1, v___x_424_);
v___x_426_ = 0;
v___x_427_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_427_, 0, v___x_425_);
lean_ctor_set_uint8(v___x_427_, sizeof(void*)*1, v___x_426_);
v___x_428_ = l_Repr_addAppParen(v___x_427_, v_prec_414_);
return v___x_428_;
}
v___jp_429_:
{
lean_object* v___x_431_; lean_object* v___x_432_; uint8_t v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_431_ = ((lean_object*)(l_Lean_instReprBinderInfo_repr___closed__5));
lean_inc(v___y_430_);
v___x_432_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_432_, 0, v___y_430_);
lean_ctor_set(v___x_432_, 1, v___x_431_);
v___x_433_ = 0;
v___x_434_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_434_, 0, v___x_432_);
lean_ctor_set_uint8(v___x_434_, sizeof(void*)*1, v___x_433_);
v___x_435_ = l_Repr_addAppParen(v___x_434_, v_prec_414_);
return v___x_435_;
}
v___jp_436_:
{
lean_object* v___x_438_; lean_object* v___x_439_; uint8_t v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; 
v___x_438_ = ((lean_object*)(l_Lean_instReprBinderInfo_repr___closed__7));
lean_inc(v___y_437_);
v___x_439_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_439_, 0, v___y_437_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
v___x_440_ = 0;
v___x_441_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_441_, 0, v___x_439_);
lean_ctor_set_uint8(v___x_441_, sizeof(void*)*1, v___x_440_);
v___x_442_ = l_Repr_addAppParen(v___x_441_, v_prec_414_);
return v___x_442_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprBinderInfo_repr___boxed(lean_object* v_x_459_, lean_object* v_prec_460_){
_start:
{
uint8_t v_x_221__boxed_461_; lean_object* v_res_462_; 
v_x_221__boxed_461_ = lean_unbox(v_x_459_);
v_res_462_ = l_Lean_instReprBinderInfo_repr(v_x_221__boxed_461_, v_prec_460_);
lean_dec(v_prec_460_);
return v_res_462_;
}
}
LEAN_EXPORT uint64_t l_Lean_BinderInfo_hash(uint8_t v_x_465_){
_start:
{
switch(v_x_465_)
{
case 0:
{
uint64_t v___x_466_; 
v___x_466_ = 947ULL;
return v___x_466_;
}
case 1:
{
uint64_t v___x_467_; 
v___x_467_ = 1019ULL;
return v___x_467_;
}
case 2:
{
uint64_t v___x_468_; 
v___x_468_ = 1087ULL;
return v___x_468_;
}
default: 
{
uint64_t v___x_469_; 
v___x_469_ = 1153ULL;
return v___x_469_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_hash___boxed(lean_object* v_x_470_){
_start:
{
uint8_t v_x_52__boxed_471_; uint64_t v_res_472_; lean_object* v_r_473_; 
v_x_52__boxed_471_ = lean_unbox(v_x_470_);
v_res_472_ = l_Lean_BinderInfo_hash(v_x_52__boxed_471_);
v_r_473_ = lean_box_uint64(v_res_472_);
return v_r_473_;
}
}
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isExplicit(uint8_t v_x_474_){
_start:
{
switch(v_x_474_)
{
case 1:
{
uint8_t v___x_475_; 
v___x_475_ = 0;
return v___x_475_;
}
case 2:
{
uint8_t v___x_476_; 
v___x_476_ = 0;
return v___x_476_;
}
case 3:
{
uint8_t v___x_477_; 
v___x_477_ = 0;
return v___x_477_;
}
default: 
{
uint8_t v___x_478_; 
v___x_478_ = 1;
return v___x_478_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isExplicit___boxed(lean_object* v_x_479_){
_start:
{
uint8_t v_x_27__boxed_480_; uint8_t v_res_481_; lean_object* v_r_482_; 
v_x_27__boxed_480_ = lean_unbox(v_x_479_);
v_res_481_ = l_Lean_BinderInfo_isExplicit(v_x_27__boxed_480_);
v_r_482_ = lean_box(v_res_481_);
return v_r_482_;
}
}
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isInstImplicit(uint8_t v_x_485_){
_start:
{
if (v_x_485_ == 3)
{
uint8_t v___x_486_; 
v___x_486_ = 1;
return v___x_486_;
}
else
{
uint8_t v___x_487_; 
v___x_487_ = 0;
return v___x_487_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isInstImplicit___boxed(lean_object* v_x_488_){
_start:
{
uint8_t v_x_17__boxed_489_; uint8_t v_res_490_; lean_object* v_r_491_; 
v_x_17__boxed_489_ = lean_unbox(v_x_488_);
v_res_490_ = l_Lean_BinderInfo_isInstImplicit(v_x_17__boxed_489_);
v_r_491_ = lean_box(v_res_490_);
return v_r_491_;
}
}
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isImplicit(uint8_t v_x_492_){
_start:
{
if (v_x_492_ == 1)
{
uint8_t v___x_493_; 
v___x_493_ = 1;
return v___x_493_;
}
else
{
uint8_t v___x_494_; 
v___x_494_ = 0;
return v___x_494_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isImplicit___boxed(lean_object* v_x_495_){
_start:
{
uint8_t v_x_17__boxed_496_; uint8_t v_res_497_; lean_object* v_r_498_; 
v_x_17__boxed_496_ = lean_unbox(v_x_495_);
v_res_497_ = l_Lean_BinderInfo_isImplicit(v_x_17__boxed_496_);
v_r_498_ = lean_box(v_res_497_);
return v_r_498_;
}
}
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isStrictImplicit(uint8_t v_x_499_){
_start:
{
if (v_x_499_ == 2)
{
uint8_t v___x_500_; 
v___x_500_ = 1;
return v___x_500_;
}
else
{
uint8_t v___x_501_; 
v___x_501_ = 0;
return v___x_501_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isStrictImplicit___boxed(lean_object* v_x_502_){
_start:
{
uint8_t v_x_17__boxed_503_; uint8_t v_res_504_; lean_object* v_r_505_; 
v_x_17__boxed_503_ = lean_unbox(v_x_502_);
v_res_504_ = l_Lean_BinderInfo_isStrictImplicit(v_x_17__boxed_503_);
v_r_505_ = lean_box(v_res_504_);
return v_r_505_;
}
}
static lean_object* _init_l_Lean_MData_empty(void){
_start:
{
lean_object* v___x_506_; 
v___x_506_ = lean_box(0);
return v___x_506_;
}
}
static uint64_t _init_l_Lean_instInhabitedData__1___aux__1(void){
_start:
{
uint64_t v___x_507_; 
v___x_507_ = 0ULL;
return v___x_507_;
}
}
static uint64_t _init_l_Lean_instInhabitedData__1(void){
_start:
{
uint64_t v___x_508_; 
v___x_508_ = 0ULL;
return v___x_508_;
}
}
LEAN_EXPORT uint32_t l_Lean_Expr_Data_hash(uint64_t v_c_509_){
_start:
{
uint32_t v___x_510_; 
v___x_510_ = lean_uint64_to_uint32(v_c_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hash___boxed(lean_object* v_c_511_){
_start:
{
uint64_t v_c_boxed_512_; uint32_t v_res_513_; lean_object* v_r_514_; 
v_c_boxed_512_ = lean_unbox_uint64(v_c_511_);
lean_dec_ref(v_c_511_);
v_res_513_ = l_Lean_Expr_Data_hash(v_c_boxed_512_);
v_r_514_ = lean_box_uint32(v_res_513_);
return v_r_514_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_approxDepth(uint64_t v_c_517_){
_start:
{
uint64_t v___x_518_; uint64_t v___x_519_; uint64_t v___x_520_; uint64_t v___x_521_; uint8_t v___x_522_; 
v___x_518_ = 32ULL;
v___x_519_ = lean_uint64_shift_right(v_c_517_, v___x_518_);
v___x_520_ = 255ULL;
v___x_521_ = lean_uint64_land(v___x_519_, v___x_520_);
v___x_522_ = lean_uint64_to_uint8(v___x_521_);
return v___x_522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_approxDepth___boxed(lean_object* v_c_523_){
_start:
{
uint64_t v_c_boxed_524_; uint8_t v_res_525_; lean_object* v_r_526_; 
v_c_boxed_524_ = lean_unbox_uint64(v_c_523_);
lean_dec_ref(v_c_523_);
v_res_525_ = l_Lean_Expr_Data_approxDepth(v_c_boxed_524_);
v_r_526_ = lean_box(v_res_525_);
return v_r_526_;
}
}
LEAN_EXPORT uint32_t l_Lean_Expr_Data_looseBVarRange(uint64_t v_c_527_){
_start:
{
uint64_t v___x_528_; uint64_t v___x_529_; uint32_t v___x_530_; 
v___x_528_ = 44ULL;
v___x_529_ = lean_uint64_shift_right(v_c_527_, v___x_528_);
v___x_530_ = lean_uint64_to_uint32(v___x_529_);
return v___x_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_looseBVarRange___boxed(lean_object* v_c_531_){
_start:
{
uint64_t v_c_boxed_532_; uint32_t v_res_533_; lean_object* v_r_534_; 
v_c_boxed_532_ = lean_unbox_uint64(v_c_531_);
lean_dec_ref(v_c_531_);
v_res_533_ = l_Lean_Expr_Data_looseBVarRange(v_c_boxed_532_);
v_r_534_ = lean_box_uint32(v_res_533_);
return v_r_534_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasFVar(uint64_t v_c_535_){
_start:
{
uint64_t v___x_536_; uint64_t v___x_537_; uint64_t v___x_538_; uint64_t v___x_539_; uint8_t v___x_540_; 
v___x_536_ = 40ULL;
v___x_537_ = lean_uint64_shift_right(v_c_535_, v___x_536_);
v___x_538_ = 1ULL;
v___x_539_ = lean_uint64_land(v___x_537_, v___x_538_);
v___x_540_ = lean_uint64_dec_eq(v___x_539_, v___x_538_);
return v___x_540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasFVar___boxed(lean_object* v_c_541_){
_start:
{
uint64_t v_c_boxed_542_; uint8_t v_res_543_; lean_object* v_r_544_; 
v_c_boxed_542_ = lean_unbox_uint64(v_c_541_);
lean_dec_ref(v_c_541_);
v_res_543_ = l_Lean_Expr_Data_hasFVar(v_c_boxed_542_);
v_r_544_ = lean_box(v_res_543_);
return v_r_544_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasExprMVar(uint64_t v_c_545_){
_start:
{
uint64_t v___x_546_; uint64_t v___x_547_; uint64_t v___x_548_; uint64_t v___x_549_; uint8_t v___x_550_; 
v___x_546_ = 41ULL;
v___x_547_ = lean_uint64_shift_right(v_c_545_, v___x_546_);
v___x_548_ = 1ULL;
v___x_549_ = lean_uint64_land(v___x_547_, v___x_548_);
v___x_550_ = lean_uint64_dec_eq(v___x_549_, v___x_548_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasExprMVar___boxed(lean_object* v_c_551_){
_start:
{
uint64_t v_c_boxed_552_; uint8_t v_res_553_; lean_object* v_r_554_; 
v_c_boxed_552_ = lean_unbox_uint64(v_c_551_);
lean_dec_ref(v_c_551_);
v_res_553_ = l_Lean_Expr_Data_hasExprMVar(v_c_boxed_552_);
v_r_554_ = lean_box(v_res_553_);
return v_r_554_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasLevelMVar(uint64_t v_c_555_){
_start:
{
uint64_t v___x_556_; uint64_t v___x_557_; uint64_t v___x_558_; uint64_t v___x_559_; uint8_t v___x_560_; 
v___x_556_ = 42ULL;
v___x_557_ = lean_uint64_shift_right(v_c_555_, v___x_556_);
v___x_558_ = 1ULL;
v___x_559_ = lean_uint64_land(v___x_557_, v___x_558_);
v___x_560_ = lean_uint64_dec_eq(v___x_559_, v___x_558_);
return v___x_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasLevelMVar___boxed(lean_object* v_c_561_){
_start:
{
uint64_t v_c_boxed_562_; uint8_t v_res_563_; lean_object* v_r_564_; 
v_c_boxed_562_ = lean_unbox_uint64(v_c_561_);
lean_dec_ref(v_c_561_);
v_res_563_ = l_Lean_Expr_Data_hasLevelMVar(v_c_boxed_562_);
v_r_564_ = lean_box(v_res_563_);
return v_r_564_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasLevelParam(uint64_t v_c_565_){
_start:
{
uint64_t v___x_566_; uint64_t v___x_567_; uint64_t v___x_568_; uint64_t v___x_569_; uint8_t v___x_570_; 
v___x_566_ = 43ULL;
v___x_567_ = lean_uint64_shift_right(v_c_565_, v___x_566_);
v___x_568_ = 1ULL;
v___x_569_ = lean_uint64_land(v___x_567_, v___x_568_);
v___x_570_ = lean_uint64_dec_eq(v___x_569_, v___x_568_);
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasLevelParam___boxed(lean_object* v_c_571_){
_start:
{
uint64_t v_c_boxed_572_; uint8_t v_res_573_; lean_object* v_r_574_; 
v_c_boxed_572_ = lean_unbox_uint64(v_c_571_);
lean_dec_ref(v_c_571_);
v_res_573_ = l_Lean_Expr_Data_hasLevelParam(v_c_boxed_572_);
v_r_574_ = lean_box(v_res_573_);
return v_r_574_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_toUInt64___boxed(lean_object* v_a_00___x40___internal___hyg_576_){
_start:
{
uint8_t v_a_00___x40___internal___hyg_1__boxed_577_; uint64_t v_res_578_; lean_object* v_r_579_; 
v_a_00___x40___internal___hyg_1__boxed_577_ = lean_unbox(v_a_00___x40___internal___hyg_576_);
v_res_578_ = lean_uint8_to_uint64(v_a_00___x40___internal___hyg_1__boxed_577_);
v_r_579_ = lean_box_uint64(v_res_578_);
return v_r_579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkData___boxed(lean_object* v_h_587_, lean_object* v_looseBVarRange_588_, lean_object* v_approxDepth_589_, lean_object* v_hasFVar_590_, lean_object* v_hasExprMVar_591_, lean_object* v_hasLevelMVar_592_, lean_object* v_hasLevelParam_593_){
_start:
{
uint32_t v_h_boxed_594_; uint32_t v_approxDepth_boxed_595_; uint8_t v_hasFVar_boxed_596_; uint8_t v_hasExprMVar_boxed_597_; uint8_t v_hasLevelMVar_boxed_598_; uint8_t v_hasLevelParam_boxed_599_; uint64_t v_res_600_; lean_object* v_r_601_; 
v_h_boxed_594_ = lean_unbox_uint32(v_h_587_);
lean_dec(v_h_587_);
v_approxDepth_boxed_595_ = lean_unbox_uint32(v_approxDepth_589_);
lean_dec(v_approxDepth_589_);
v_hasFVar_boxed_596_ = lean_unbox(v_hasFVar_590_);
v_hasExprMVar_boxed_597_ = lean_unbox(v_hasExprMVar_591_);
v_hasLevelMVar_boxed_598_ = lean_unbox(v_hasLevelMVar_592_);
v_hasLevelParam_boxed_599_ = lean_unbox(v_hasLevelParam_593_);
v_res_600_ = lean_expr_mk_data(v_h_boxed_594_, v_looseBVarRange_588_, v_approxDepth_boxed_595_, v_hasFVar_boxed_596_, v_hasExprMVar_boxed_597_, v_hasLevelMVar_boxed_598_, v_hasLevelParam_boxed_599_);
v_r_601_ = lean_box_uint64(v_res_600_);
return v_r_601_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppData___boxed(lean_object* v_fData_604_, lean_object* v_aData_605_){
_start:
{
uint64_t v_fData_boxed_606_; uint64_t v_aData_boxed_607_; uint64_t v_res_608_; lean_object* v_r_609_; 
v_fData_boxed_606_ = lean_unbox_uint64(v_fData_604_);
lean_dec_ref(v_fData_604_);
v_aData_boxed_607_ = lean_unbox_uint64(v_aData_605_);
lean_dec_ref(v_aData_605_);
v_res_608_ = lean_expr_mk_app_data(v_fData_boxed_606_, v_aData_boxed_607_);
v_r_609_ = lean_box_uint64(v_res_608_);
return v_r_609_;
}
}
LEAN_EXPORT uint64_t l_Lean_Expr_mkDataForBinder(uint32_t v_h_610_, lean_object* v_looseBVarRange_611_, uint32_t v_approxDepth_612_, uint8_t v_hasFVar_613_, uint8_t v_hasExprMVar_614_, uint8_t v_hasLevelMVar_615_, uint8_t v_hasLevelParam_616_){
_start:
{
uint64_t v___x_617_; 
v___x_617_ = lean_expr_mk_data(v_h_610_, v_looseBVarRange_611_, v_approxDepth_612_, v_hasFVar_613_, v_hasExprMVar_614_, v_hasLevelMVar_615_, v_hasLevelParam_616_);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkDataForBinder___boxed(lean_object* v_h_618_, lean_object* v_looseBVarRange_619_, lean_object* v_approxDepth_620_, lean_object* v_hasFVar_621_, lean_object* v_hasExprMVar_622_, lean_object* v_hasLevelMVar_623_, lean_object* v_hasLevelParam_624_){
_start:
{
uint32_t v_h_boxed_625_; uint32_t v_approxDepth_boxed_626_; uint8_t v_hasFVar_boxed_627_; uint8_t v_hasExprMVar_boxed_628_; uint8_t v_hasLevelMVar_boxed_629_; uint8_t v_hasLevelParam_boxed_630_; uint64_t v_res_631_; lean_object* v_r_632_; 
v_h_boxed_625_ = lean_unbox_uint32(v_h_618_);
lean_dec(v_h_618_);
v_approxDepth_boxed_626_ = lean_unbox_uint32(v_approxDepth_620_);
lean_dec(v_approxDepth_620_);
v_hasFVar_boxed_627_ = lean_unbox(v_hasFVar_621_);
v_hasExprMVar_boxed_628_ = lean_unbox(v_hasExprMVar_622_);
v_hasLevelMVar_boxed_629_ = lean_unbox(v_hasLevelMVar_623_);
v_hasLevelParam_boxed_630_ = lean_unbox(v_hasLevelParam_624_);
v_res_631_ = l_Lean_Expr_mkDataForBinder(v_h_boxed_625_, v_looseBVarRange_619_, v_approxDepth_boxed_626_, v_hasFVar_boxed_627_, v_hasExprMVar_boxed_628_, v_hasLevelMVar_boxed_629_, v_hasLevelParam_boxed_630_);
v_r_632_ = lean_box_uint64(v_res_631_);
return v_r_632_;
}
}
LEAN_EXPORT uint64_t l_Lean_Expr_mkDataForLet(uint32_t v_h_633_, lean_object* v_looseBVarRange_634_, uint32_t v_approxDepth_635_, uint8_t v_hasFVar_636_, uint8_t v_hasExprMVar_637_, uint8_t v_hasLevelMVar_638_, uint8_t v_hasLevelParam_639_){
_start:
{
uint64_t v___x_640_; 
v___x_640_ = lean_expr_mk_data(v_h_633_, v_looseBVarRange_634_, v_approxDepth_635_, v_hasFVar_636_, v_hasExprMVar_637_, v_hasLevelMVar_638_, v_hasLevelParam_639_);
return v___x_640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkDataForLet___boxed(lean_object* v_h_641_, lean_object* v_looseBVarRange_642_, lean_object* v_approxDepth_643_, lean_object* v_hasFVar_644_, lean_object* v_hasExprMVar_645_, lean_object* v_hasLevelMVar_646_, lean_object* v_hasLevelParam_647_){
_start:
{
uint32_t v_h_boxed_648_; uint32_t v_approxDepth_boxed_649_; uint8_t v_hasFVar_boxed_650_; uint8_t v_hasExprMVar_boxed_651_; uint8_t v_hasLevelMVar_boxed_652_; uint8_t v_hasLevelParam_boxed_653_; uint64_t v_res_654_; lean_object* v_r_655_; 
v_h_boxed_648_ = lean_unbox_uint32(v_h_641_);
lean_dec(v_h_641_);
v_approxDepth_boxed_649_ = lean_unbox_uint32(v_approxDepth_643_);
lean_dec(v_approxDepth_643_);
v_hasFVar_boxed_650_ = lean_unbox(v_hasFVar_644_);
v_hasExprMVar_boxed_651_ = lean_unbox(v_hasExprMVar_645_);
v_hasLevelMVar_boxed_652_ = lean_unbox(v_hasLevelMVar_646_);
v_hasLevelParam_boxed_653_ = lean_unbox(v_hasLevelParam_647_);
v_res_654_ = l_Lean_Expr_mkDataForLet(v_h_boxed_648_, v_looseBVarRange_642_, v_approxDepth_boxed_649_, v_hasFVar_boxed_650_, v_hasExprMVar_boxed_651_, v_hasLevelMVar_boxed_652_, v_hasLevelParam_boxed_653_);
v_r_655_ = lean_box_uint64(v_res_654_);
return v_r_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprData__1___lam__0(uint64_t v_v_664_, lean_object* v_prec_665_){
_start:
{
lean_object* v_r_667_; lean_object* v_r_671_; lean_object* v_r_680_; lean_object* v_r_689_; lean_object* v_r_698_; lean_object* v___x_709_; uint32_t v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v_r_713_; uint32_t v___x_714_; uint32_t v___x_715_; uint8_t v___x_716_; 
v___x_709_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__6));
v___x_710_ = lean_uint64_to_uint32(v_v_664_);
v___x_711_ = lean_uint32_to_nat(v___x_710_);
v___x_712_ = l_Nat_reprFast(v___x_711_);
lean_dec(v___x_711_);
v_r_713_ = lean_string_append(v___x_709_, v___x_712_);
lean_dec_ref(v___x_712_);
v___x_714_ = l_Lean_Expr_Data_looseBVarRange(v_v_664_);
v___x_715_ = 0;
v___x_716_ = lean_uint32_dec_eq(v___x_714_, v___x_715_);
if (v___x_716_ == 0)
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v_r_723_; 
v___x_717_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__7));
v___x_718_ = lean_string_append(v_r_713_, v___x_717_);
v___x_719_ = lean_uint32_to_nat(v___x_714_);
v___x_720_ = l_Nat_reprFast(v___x_719_);
lean_dec(v___x_719_);
v___x_721_ = lean_string_append(v___x_718_, v___x_720_);
lean_dec_ref(v___x_720_);
v___x_722_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_723_ = lean_string_append(v___x_721_, v___x_722_);
v_r_698_ = v_r_723_;
goto v___jp_697_;
}
else
{
v_r_698_ = v_r_713_;
goto v___jp_697_;
}
v___jp_666_:
{
lean_object* v___x_668_; lean_object* v___x_669_; 
v___x_668_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_668_, 0, v_r_667_);
v___x_669_ = l_Repr_addAppParen(v___x_668_, v_prec_665_);
return v___x_669_;
}
v___jp_670_:
{
uint8_t v___x_672_; 
v___x_672_ = l_Lean_Expr_Data_hasLevelMVar(v_v_664_);
if (v___x_672_ == 0)
{
v_r_667_ = v_r_671_;
goto v___jp_666_;
}
else
{
lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v_r_678_; 
v___x_673_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__0));
v___x_674_ = lean_string_append(v_r_671_, v___x_673_);
v___x_675_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__1));
v___x_676_ = lean_string_append(v___x_674_, v___x_675_);
v___x_677_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_678_ = lean_string_append(v___x_676_, v___x_677_);
v_r_667_ = v_r_678_;
goto v___jp_666_;
}
}
v___jp_679_:
{
uint8_t v___x_681_; 
v___x_681_ = l_Lean_Expr_Data_hasExprMVar(v_v_664_);
if (v___x_681_ == 0)
{
v_r_671_ = v_r_680_;
goto v___jp_670_;
}
else
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v_r_687_; 
v___x_682_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__3));
v___x_683_ = lean_string_append(v_r_680_, v___x_682_);
v___x_684_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__1));
v___x_685_ = lean_string_append(v___x_683_, v___x_684_);
v___x_686_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_687_ = lean_string_append(v___x_685_, v___x_686_);
v_r_671_ = v_r_687_;
goto v___jp_670_;
}
}
v___jp_688_:
{
uint8_t v___x_690_; 
v___x_690_ = l_Lean_Expr_Data_hasFVar(v_v_664_);
if (v___x_690_ == 0)
{
v_r_680_ = v_r_689_;
goto v___jp_679_;
}
else
{
lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v_r_696_; 
v___x_691_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__4));
v___x_692_ = lean_string_append(v_r_689_, v___x_691_);
v___x_693_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__1));
v___x_694_ = lean_string_append(v___x_692_, v___x_693_);
v___x_695_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_696_ = lean_string_append(v___x_694_, v___x_695_);
v_r_680_ = v_r_696_;
goto v___jp_679_;
}
}
v___jp_697_:
{
uint8_t v___x_699_; uint8_t v___x_700_; uint8_t v___x_701_; 
v___x_699_ = l_Lean_Expr_Data_approxDepth(v_v_664_);
v___x_700_ = 0;
v___x_701_ = lean_uint8_dec_eq(v___x_699_, v___x_700_);
if (v___x_701_ == 0)
{
lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v_r_708_; 
v___x_702_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__5));
v___x_703_ = lean_string_append(v_r_698_, v___x_702_);
v___x_704_ = lean_uint8_to_nat(v___x_699_);
v___x_705_ = l_Nat_reprFast(v___x_704_);
v___x_706_ = lean_string_append(v___x_703_, v___x_705_);
lean_dec_ref(v___x_705_);
v___x_707_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_708_ = lean_string_append(v___x_706_, v___x_707_);
v_r_689_ = v_r_708_;
goto v___jp_688_;
}
else
{
v_r_689_ = v_r_698_;
goto v___jp_688_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprData__1___lam__0___boxed(lean_object* v_v_724_, lean_object* v_prec_725_){
_start:
{
uint64_t v_v_boxed_726_; lean_object* v_res_727_; 
v_v_boxed_726_ = lean_unbox_uint64(v_v_724_);
lean_dec_ref(v_v_724_);
v_res_727_ = l_Lean_instReprData__1___lam__0(v_v_boxed_726_, v_prec_725_);
lean_dec(v_prec_725_);
return v_res_727_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarId_default(void){
_start:
{
lean_object* v___x_730_; 
v___x_730_ = lean_box(0);
return v___x_730_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarId(void){
_start:
{
lean_object* v___x_731_; 
v___x_731_ = lean_box(0);
return v___x_731_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqFVarId_beq(lean_object* v_x_732_, lean_object* v_x_733_){
_start:
{
uint8_t v___x_734_; 
v___x_734_ = lean_name_eq(v_x_732_, v_x_733_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqFVarId_beq___boxed(lean_object* v_x_735_, lean_object* v_x_736_){
_start:
{
uint8_t v_res_737_; lean_object* v_r_738_; 
v_res_737_ = l_Lean_instBEqFVarId_beq(v_x_735_, v_x_736_);
lean_dec(v_x_736_);
lean_dec(v_x_735_);
v_r_738_ = lean_box(v_res_737_);
return v_r_738_;
}
}
LEAN_EXPORT uint64_t l_Lean_instHashableFVarId_hash(lean_object* v_t_741_){
_start:
{
if (lean_obj_tag(v_t_741_) == 0)
{
uint64_t v___x_742_; 
v___x_742_ = 1723ULL;
return v___x_742_;
}
else
{
uint64_t v_hash_743_; 
v_hash_743_ = lean_ctor_get_uint64(v_t_741_, sizeof(void*)*2);
return v_hash_743_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableFVarId_hash___boxed(lean_object* v_t_744_){
_start:
{
uint64_t v_res_745_; lean_object* v_r_746_; 
v_res_745_ = l_Lean_instHashableFVarId_hash(v_t_744_);
lean_dec(v_t_744_);
v_r_746_ = lean_box_uint64(v_res_745_);
return v_r_746_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_751_; 
v___x_751_ = lean_box(1);
return v___x_751_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdSet(void){
_start:
{
lean_object* v___x_752_; 
v___x_752_ = lean_box(1);
return v___x_752_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_753_; 
v___x_753_ = lean_box(1);
return v___x_753_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdSet(void){
_start:
{
lean_object* v___x_754_; 
v___x_754_ = lean_box(1);
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l_Lean_instSingletonFVarIdFVarIdSet___aux__1(lean_object* v_e_756_){
_start:
{
lean_object* v___f_757_; lean_object* v___x_758_; uint8_t v___x_759_; 
v___f_757_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_758_ = lean_box(1);
lean_inc(v_e_756_);
v___x_759_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v___f_757_, v_e_756_, v___x_758_);
if (v___x_759_ == 0)
{
lean_object* v___x_760_; lean_object* v___x_761_; 
v___x_760_ = lean_box(0);
v___x_761_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_757_, v_e_756_, v___x_760_, v___x_758_);
return v___x_761_;
}
else
{
lean_dec(v_e_756_);
return v___x_758_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object* v_k_762_, lean_object* v_v_763_, lean_object* v_t_764_){
_start:
{
if (lean_obj_tag(v_t_764_) == 0)
{
lean_object* v_size_765_; lean_object* v_k_766_; lean_object* v_v_767_; lean_object* v_l_768_; lean_object* v_r_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_1049_; 
v_size_765_ = lean_ctor_get(v_t_764_, 0);
v_k_766_ = lean_ctor_get(v_t_764_, 1);
v_v_767_ = lean_ctor_get(v_t_764_, 2);
v_l_768_ = lean_ctor_get(v_t_764_, 3);
v_r_769_ = lean_ctor_get(v_t_764_, 4);
v_isSharedCheck_1049_ = !lean_is_exclusive(v_t_764_);
if (v_isSharedCheck_1049_ == 0)
{
v___x_771_ = v_t_764_;
v_isShared_772_ = v_isSharedCheck_1049_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_r_769_);
lean_inc(v_l_768_);
lean_inc(v_v_767_);
lean_inc(v_k_766_);
lean_inc(v_size_765_);
lean_dec(v_t_764_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_1049_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
uint8_t v___x_773_; 
v___x_773_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_762_, v_k_766_);
switch(v___x_773_)
{
case 0:
{
lean_object* v_impl_774_; lean_object* v___x_775_; 
lean_dec(v_size_765_);
v_impl_774_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_k_762_, v_v_763_, v_l_768_);
v___x_775_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_769_) == 0)
{
lean_object* v_size_776_; lean_object* v_size_777_; lean_object* v_k_778_; lean_object* v_v_779_; lean_object* v_l_780_; lean_object* v_r_781_; lean_object* v___x_782_; lean_object* v___x_783_; uint8_t v___x_784_; 
v_size_776_ = lean_ctor_get(v_r_769_, 0);
v_size_777_ = lean_ctor_get(v_impl_774_, 0);
v_k_778_ = lean_ctor_get(v_impl_774_, 1);
v_v_779_ = lean_ctor_get(v_impl_774_, 2);
v_l_780_ = lean_ctor_get(v_impl_774_, 3);
v_r_781_ = lean_ctor_get(v_impl_774_, 4);
lean_inc(v_r_781_);
v___x_782_ = lean_unsigned_to_nat(3u);
v___x_783_ = lean_nat_mul(v___x_782_, v_size_776_);
v___x_784_ = lean_nat_dec_lt(v___x_783_, v_size_777_);
lean_dec(v___x_783_);
if (v___x_784_ == 0)
{
lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_788_; 
lean_dec(v_r_781_);
v___x_785_ = lean_nat_add(v___x_775_, v_size_777_);
v___x_786_ = lean_nat_add(v___x_785_, v_size_776_);
lean_dec(v___x_785_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 3, v_impl_774_);
lean_ctor_set(v___x_771_, 0, v___x_786_);
v___x_788_ = v___x_771_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v___x_786_);
lean_ctor_set(v_reuseFailAlloc_789_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_789_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_789_, 3, v_impl_774_);
lean_ctor_set(v_reuseFailAlloc_789_, 4, v_r_769_);
v___x_788_ = v_reuseFailAlloc_789_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
return v___x_788_;
}
}
else
{
lean_object* v___x_791_; uint8_t v_isShared_792_; uint8_t v_isSharedCheck_855_; 
lean_inc(v_l_780_);
lean_inc(v_v_779_);
lean_inc(v_k_778_);
lean_inc(v_size_777_);
v_isSharedCheck_855_ = !lean_is_exclusive(v_impl_774_);
if (v_isSharedCheck_855_ == 0)
{
lean_object* v_unused_856_; lean_object* v_unused_857_; lean_object* v_unused_858_; lean_object* v_unused_859_; lean_object* v_unused_860_; 
v_unused_856_ = lean_ctor_get(v_impl_774_, 4);
lean_dec(v_unused_856_);
v_unused_857_ = lean_ctor_get(v_impl_774_, 3);
lean_dec(v_unused_857_);
v_unused_858_ = lean_ctor_get(v_impl_774_, 2);
lean_dec(v_unused_858_);
v_unused_859_ = lean_ctor_get(v_impl_774_, 1);
lean_dec(v_unused_859_);
v_unused_860_ = lean_ctor_get(v_impl_774_, 0);
lean_dec(v_unused_860_);
v___x_791_ = v_impl_774_;
v_isShared_792_ = v_isSharedCheck_855_;
goto v_resetjp_790_;
}
else
{
lean_dec(v_impl_774_);
v___x_791_ = lean_box(0);
v_isShared_792_ = v_isSharedCheck_855_;
goto v_resetjp_790_;
}
v_resetjp_790_:
{
lean_object* v_size_793_; lean_object* v_size_794_; lean_object* v_k_795_; lean_object* v_v_796_; lean_object* v_l_797_; lean_object* v_r_798_; lean_object* v___x_799_; lean_object* v___x_800_; uint8_t v___x_801_; 
v_size_793_ = lean_ctor_get(v_l_780_, 0);
v_size_794_ = lean_ctor_get(v_r_781_, 0);
v_k_795_ = lean_ctor_get(v_r_781_, 1);
v_v_796_ = lean_ctor_get(v_r_781_, 2);
v_l_797_ = lean_ctor_get(v_r_781_, 3);
v_r_798_ = lean_ctor_get(v_r_781_, 4);
v___x_799_ = lean_unsigned_to_nat(2u);
v___x_800_ = lean_nat_mul(v___x_799_, v_size_793_);
v___x_801_ = lean_nat_dec_lt(v_size_794_, v___x_800_);
lean_dec(v___x_800_);
if (v___x_801_ == 0)
{
lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_830_; 
lean_inc(v_r_798_);
lean_inc(v_l_797_);
lean_inc(v_v_796_);
lean_inc(v_k_795_);
v_isSharedCheck_830_ = !lean_is_exclusive(v_r_781_);
if (v_isSharedCheck_830_ == 0)
{
lean_object* v_unused_831_; lean_object* v_unused_832_; lean_object* v_unused_833_; lean_object* v_unused_834_; lean_object* v_unused_835_; 
v_unused_831_ = lean_ctor_get(v_r_781_, 4);
lean_dec(v_unused_831_);
v_unused_832_ = lean_ctor_get(v_r_781_, 3);
lean_dec(v_unused_832_);
v_unused_833_ = lean_ctor_get(v_r_781_, 2);
lean_dec(v_unused_833_);
v_unused_834_ = lean_ctor_get(v_r_781_, 1);
lean_dec(v_unused_834_);
v_unused_835_ = lean_ctor_get(v_r_781_, 0);
lean_dec(v_unused_835_);
v___x_803_ = v_r_781_;
v_isShared_804_ = v_isSharedCheck_830_;
goto v_resetjp_802_;
}
else
{
lean_dec(v_r_781_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_830_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___y_808_; lean_object* v___y_809_; lean_object* v___y_810_; lean_object* v___x_818_; lean_object* v___y_820_; 
v___x_805_ = lean_nat_add(v___x_775_, v_size_777_);
lean_dec(v_size_777_);
v___x_806_ = lean_nat_add(v___x_805_, v_size_776_);
lean_dec(v___x_805_);
v___x_818_ = lean_nat_add(v___x_775_, v_size_793_);
if (lean_obj_tag(v_l_797_) == 0)
{
lean_object* v_size_828_; 
v_size_828_ = lean_ctor_get(v_l_797_, 0);
lean_inc(v_size_828_);
v___y_820_ = v_size_828_;
goto v___jp_819_;
}
else
{
lean_object* v___x_829_; 
v___x_829_ = lean_unsigned_to_nat(0u);
v___y_820_ = v___x_829_;
goto v___jp_819_;
}
v___jp_807_:
{
lean_object* v___x_811_; lean_object* v___x_813_; 
v___x_811_ = lean_nat_add(v___y_808_, v___y_810_);
lean_dec(v___y_810_);
lean_dec(v___y_808_);
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 4, v_r_769_);
lean_ctor_set(v___x_803_, 3, v_r_798_);
lean_ctor_set(v___x_803_, 2, v_v_767_);
lean_ctor_set(v___x_803_, 1, v_k_766_);
lean_ctor_set(v___x_803_, 0, v___x_811_);
v___x_813_ = v___x_803_;
goto v_reusejp_812_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v___x_811_);
lean_ctor_set(v_reuseFailAlloc_817_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_817_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_817_, 3, v_r_798_);
lean_ctor_set(v_reuseFailAlloc_817_, 4, v_r_769_);
v___x_813_ = v_reuseFailAlloc_817_;
goto v_reusejp_812_;
}
v_reusejp_812_:
{
lean_object* v___x_815_; 
if (v_isShared_792_ == 0)
{
lean_ctor_set(v___x_791_, 4, v___x_813_);
lean_ctor_set(v___x_791_, 3, v___y_809_);
lean_ctor_set(v___x_791_, 2, v_v_796_);
lean_ctor_set(v___x_791_, 1, v_k_795_);
lean_ctor_set(v___x_791_, 0, v___x_806_);
v___x_815_ = v___x_791_;
goto v_reusejp_814_;
}
else
{
lean_object* v_reuseFailAlloc_816_; 
v_reuseFailAlloc_816_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_816_, 0, v___x_806_);
lean_ctor_set(v_reuseFailAlloc_816_, 1, v_k_795_);
lean_ctor_set(v_reuseFailAlloc_816_, 2, v_v_796_);
lean_ctor_set(v_reuseFailAlloc_816_, 3, v___y_809_);
lean_ctor_set(v_reuseFailAlloc_816_, 4, v___x_813_);
v___x_815_ = v_reuseFailAlloc_816_;
goto v_reusejp_814_;
}
v_reusejp_814_:
{
return v___x_815_;
}
}
}
v___jp_819_:
{
lean_object* v___x_821_; lean_object* v___x_823_; 
v___x_821_ = lean_nat_add(v___x_818_, v___y_820_);
lean_dec(v___y_820_);
lean_dec(v___x_818_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 4, v_l_797_);
lean_ctor_set(v___x_771_, 3, v_l_780_);
lean_ctor_set(v___x_771_, 2, v_v_779_);
lean_ctor_set(v___x_771_, 1, v_k_778_);
lean_ctor_set(v___x_771_, 0, v___x_821_);
v___x_823_ = v___x_771_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_827_; 
v_reuseFailAlloc_827_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_827_, 0, v___x_821_);
lean_ctor_set(v_reuseFailAlloc_827_, 1, v_k_778_);
lean_ctor_set(v_reuseFailAlloc_827_, 2, v_v_779_);
lean_ctor_set(v_reuseFailAlloc_827_, 3, v_l_780_);
lean_ctor_set(v_reuseFailAlloc_827_, 4, v_l_797_);
v___x_823_ = v_reuseFailAlloc_827_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
lean_object* v___x_824_; 
v___x_824_ = lean_nat_add(v___x_775_, v_size_776_);
if (lean_obj_tag(v_r_798_) == 0)
{
lean_object* v_size_825_; 
v_size_825_ = lean_ctor_get(v_r_798_, 0);
lean_inc(v_size_825_);
v___y_808_ = v___x_824_;
v___y_809_ = v___x_823_;
v___y_810_ = v_size_825_;
goto v___jp_807_;
}
else
{
lean_object* v___x_826_; 
v___x_826_ = lean_unsigned_to_nat(0u);
v___y_808_ = v___x_824_;
v___y_809_ = v___x_823_;
v___y_810_ = v___x_826_;
goto v___jp_807_;
}
}
}
}
}
else
{
lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_841_; 
lean_del_object(v___x_771_);
v___x_836_ = lean_nat_add(v___x_775_, v_size_777_);
lean_dec(v_size_777_);
v___x_837_ = lean_nat_add(v___x_836_, v_size_776_);
lean_dec(v___x_836_);
v___x_838_ = lean_nat_add(v___x_775_, v_size_776_);
v___x_839_ = lean_nat_add(v___x_838_, v_size_794_);
lean_dec(v___x_838_);
lean_inc_ref(v_r_769_);
if (v_isShared_792_ == 0)
{
lean_ctor_set(v___x_791_, 4, v_r_769_);
lean_ctor_set(v___x_791_, 3, v_r_781_);
lean_ctor_set(v___x_791_, 2, v_v_767_);
lean_ctor_set(v___x_791_, 1, v_k_766_);
lean_ctor_set(v___x_791_, 0, v___x_839_);
v___x_841_ = v___x_791_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v___x_839_);
lean_ctor_set(v_reuseFailAlloc_854_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_854_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_854_, 3, v_r_781_);
lean_ctor_set(v_reuseFailAlloc_854_, 4, v_r_769_);
v___x_841_ = v_reuseFailAlloc_854_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_848_; 
v_isSharedCheck_848_ = !lean_is_exclusive(v_r_769_);
if (v_isSharedCheck_848_ == 0)
{
lean_object* v_unused_849_; lean_object* v_unused_850_; lean_object* v_unused_851_; lean_object* v_unused_852_; lean_object* v_unused_853_; 
v_unused_849_ = lean_ctor_get(v_r_769_, 4);
lean_dec(v_unused_849_);
v_unused_850_ = lean_ctor_get(v_r_769_, 3);
lean_dec(v_unused_850_);
v_unused_851_ = lean_ctor_get(v_r_769_, 2);
lean_dec(v_unused_851_);
v_unused_852_ = lean_ctor_get(v_r_769_, 1);
lean_dec(v_unused_852_);
v_unused_853_ = lean_ctor_get(v_r_769_, 0);
lean_dec(v_unused_853_);
v___x_843_ = v_r_769_;
v_isShared_844_ = v_isSharedCheck_848_;
goto v_resetjp_842_;
}
else
{
lean_dec(v_r_769_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_848_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v___x_846_; 
if (v_isShared_844_ == 0)
{
lean_ctor_set(v___x_843_, 4, v___x_841_);
lean_ctor_set(v___x_843_, 3, v_l_780_);
lean_ctor_set(v___x_843_, 2, v_v_779_);
lean_ctor_set(v___x_843_, 1, v_k_778_);
lean_ctor_set(v___x_843_, 0, v___x_837_);
v___x_846_ = v___x_843_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v___x_837_);
lean_ctor_set(v_reuseFailAlloc_847_, 1, v_k_778_);
lean_ctor_set(v_reuseFailAlloc_847_, 2, v_v_779_);
lean_ctor_set(v_reuseFailAlloc_847_, 3, v_l_780_);
lean_ctor_set(v_reuseFailAlloc_847_, 4, v___x_841_);
v___x_846_ = v_reuseFailAlloc_847_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
return v___x_846_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_861_; 
v_l_861_ = lean_ctor_get(v_impl_774_, 3);
if (lean_obj_tag(v_l_861_) == 0)
{
lean_object* v_r_862_; lean_object* v_k_863_; lean_object* v_v_864_; lean_object* v___x_866_; uint8_t v_isShared_867_; uint8_t v_isSharedCheck_875_; 
lean_inc_ref(v_l_861_);
v_r_862_ = lean_ctor_get(v_impl_774_, 4);
v_k_863_ = lean_ctor_get(v_impl_774_, 1);
v_v_864_ = lean_ctor_get(v_impl_774_, 2);
v_isSharedCheck_875_ = !lean_is_exclusive(v_impl_774_);
if (v_isSharedCheck_875_ == 0)
{
lean_object* v_unused_876_; lean_object* v_unused_877_; 
v_unused_876_ = lean_ctor_get(v_impl_774_, 3);
lean_dec(v_unused_876_);
v_unused_877_ = lean_ctor_get(v_impl_774_, 0);
lean_dec(v_unused_877_);
v___x_866_ = v_impl_774_;
v_isShared_867_ = v_isSharedCheck_875_;
goto v_resetjp_865_;
}
else
{
lean_inc(v_r_862_);
lean_inc(v_v_864_);
lean_inc(v_k_863_);
lean_dec(v_impl_774_);
v___x_866_ = lean_box(0);
v_isShared_867_ = v_isSharedCheck_875_;
goto v_resetjp_865_;
}
v_resetjp_865_:
{
lean_object* v___x_868_; lean_object* v___x_870_; 
v___x_868_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_862_);
if (v_isShared_867_ == 0)
{
lean_ctor_set(v___x_866_, 3, v_r_862_);
lean_ctor_set(v___x_866_, 2, v_v_767_);
lean_ctor_set(v___x_866_, 1, v_k_766_);
lean_ctor_set(v___x_866_, 0, v___x_775_);
v___x_870_ = v___x_866_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v___x_775_);
lean_ctor_set(v_reuseFailAlloc_874_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_874_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_874_, 3, v_r_862_);
lean_ctor_set(v_reuseFailAlloc_874_, 4, v_r_862_);
v___x_870_ = v_reuseFailAlloc_874_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
lean_object* v___x_872_; 
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 4, v___x_870_);
lean_ctor_set(v___x_771_, 3, v_l_861_);
lean_ctor_set(v___x_771_, 2, v_v_864_);
lean_ctor_set(v___x_771_, 1, v_k_863_);
lean_ctor_set(v___x_771_, 0, v___x_868_);
v___x_872_ = v___x_771_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_873_; 
v_reuseFailAlloc_873_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_873_, 0, v___x_868_);
lean_ctor_set(v_reuseFailAlloc_873_, 1, v_k_863_);
lean_ctor_set(v_reuseFailAlloc_873_, 2, v_v_864_);
lean_ctor_set(v_reuseFailAlloc_873_, 3, v_l_861_);
lean_ctor_set(v_reuseFailAlloc_873_, 4, v___x_870_);
v___x_872_ = v_reuseFailAlloc_873_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
return v___x_872_;
}
}
}
}
else
{
lean_object* v_r_878_; 
v_r_878_ = lean_ctor_get(v_impl_774_, 4);
lean_inc(v_r_878_);
if (lean_obj_tag(v_r_878_) == 0)
{
lean_object* v_k_879_; lean_object* v_v_880_; lean_object* v___x_882_; uint8_t v_isShared_883_; uint8_t v_isSharedCheck_903_; 
lean_inc(v_l_861_);
v_k_879_ = lean_ctor_get(v_impl_774_, 1);
v_v_880_ = lean_ctor_get(v_impl_774_, 2);
v_isSharedCheck_903_ = !lean_is_exclusive(v_impl_774_);
if (v_isSharedCheck_903_ == 0)
{
lean_object* v_unused_904_; lean_object* v_unused_905_; lean_object* v_unused_906_; 
v_unused_904_ = lean_ctor_get(v_impl_774_, 4);
lean_dec(v_unused_904_);
v_unused_905_ = lean_ctor_get(v_impl_774_, 3);
lean_dec(v_unused_905_);
v_unused_906_ = lean_ctor_get(v_impl_774_, 0);
lean_dec(v_unused_906_);
v___x_882_ = v_impl_774_;
v_isShared_883_ = v_isSharedCheck_903_;
goto v_resetjp_881_;
}
else
{
lean_inc(v_v_880_);
lean_inc(v_k_879_);
lean_dec(v_impl_774_);
v___x_882_ = lean_box(0);
v_isShared_883_ = v_isSharedCheck_903_;
goto v_resetjp_881_;
}
v_resetjp_881_:
{
lean_object* v_k_884_; lean_object* v_v_885_; lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_899_; 
v_k_884_ = lean_ctor_get(v_r_878_, 1);
v_v_885_ = lean_ctor_get(v_r_878_, 2);
v_isSharedCheck_899_ = !lean_is_exclusive(v_r_878_);
if (v_isSharedCheck_899_ == 0)
{
lean_object* v_unused_900_; lean_object* v_unused_901_; lean_object* v_unused_902_; 
v_unused_900_ = lean_ctor_get(v_r_878_, 4);
lean_dec(v_unused_900_);
v_unused_901_ = lean_ctor_get(v_r_878_, 3);
lean_dec(v_unused_901_);
v_unused_902_ = lean_ctor_get(v_r_878_, 0);
lean_dec(v_unused_902_);
v___x_887_ = v_r_878_;
v_isShared_888_ = v_isSharedCheck_899_;
goto v_resetjp_886_;
}
else
{
lean_inc(v_v_885_);
lean_inc(v_k_884_);
lean_dec(v_r_878_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_899_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v___x_889_; lean_object* v___x_891_; 
v___x_889_ = lean_unsigned_to_nat(3u);
if (v_isShared_888_ == 0)
{
lean_ctor_set(v___x_887_, 4, v_l_861_);
lean_ctor_set(v___x_887_, 3, v_l_861_);
lean_ctor_set(v___x_887_, 2, v_v_880_);
lean_ctor_set(v___x_887_, 1, v_k_879_);
lean_ctor_set(v___x_887_, 0, v___x_775_);
v___x_891_ = v___x_887_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_898_; 
v_reuseFailAlloc_898_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_898_, 0, v___x_775_);
lean_ctor_set(v_reuseFailAlloc_898_, 1, v_k_879_);
lean_ctor_set(v_reuseFailAlloc_898_, 2, v_v_880_);
lean_ctor_set(v_reuseFailAlloc_898_, 3, v_l_861_);
lean_ctor_set(v_reuseFailAlloc_898_, 4, v_l_861_);
v___x_891_ = v_reuseFailAlloc_898_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
lean_object* v___x_893_; 
if (v_isShared_883_ == 0)
{
lean_ctor_set(v___x_882_, 4, v_l_861_);
lean_ctor_set(v___x_882_, 2, v_v_767_);
lean_ctor_set(v___x_882_, 1, v_k_766_);
lean_ctor_set(v___x_882_, 0, v___x_775_);
v___x_893_ = v___x_882_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v___x_775_);
lean_ctor_set(v_reuseFailAlloc_897_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_897_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_897_, 3, v_l_861_);
lean_ctor_set(v_reuseFailAlloc_897_, 4, v_l_861_);
v___x_893_ = v_reuseFailAlloc_897_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
lean_object* v___x_895_; 
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 4, v___x_893_);
lean_ctor_set(v___x_771_, 3, v___x_891_);
lean_ctor_set(v___x_771_, 2, v_v_885_);
lean_ctor_set(v___x_771_, 1, v_k_884_);
lean_ctor_set(v___x_771_, 0, v___x_889_);
v___x_895_ = v___x_771_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v___x_889_);
lean_ctor_set(v_reuseFailAlloc_896_, 1, v_k_884_);
lean_ctor_set(v_reuseFailAlloc_896_, 2, v_v_885_);
lean_ctor_set(v_reuseFailAlloc_896_, 3, v___x_891_);
lean_ctor_set(v_reuseFailAlloc_896_, 4, v___x_893_);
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
}
else
{
lean_object* v___x_907_; lean_object* v___x_909_; 
v___x_907_ = lean_unsigned_to_nat(2u);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 4, v_r_878_);
lean_ctor_set(v___x_771_, 3, v_impl_774_);
lean_ctor_set(v___x_771_, 0, v___x_907_);
v___x_909_ = v___x_771_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v___x_907_);
lean_ctor_set(v_reuseFailAlloc_910_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_910_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_910_, 3, v_impl_774_);
lean_ctor_set(v_reuseFailAlloc_910_, 4, v_r_878_);
v___x_909_ = v_reuseFailAlloc_910_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
return v___x_909_;
}
}
}
}
}
case 1:
{
lean_object* v___x_912_; 
lean_dec(v_v_767_);
lean_dec(v_k_766_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 2, v_v_763_);
lean_ctor_set(v___x_771_, 1, v_k_762_);
v___x_912_ = v___x_771_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v_size_765_);
lean_ctor_set(v_reuseFailAlloc_913_, 1, v_k_762_);
lean_ctor_set(v_reuseFailAlloc_913_, 2, v_v_763_);
lean_ctor_set(v_reuseFailAlloc_913_, 3, v_l_768_);
lean_ctor_set(v_reuseFailAlloc_913_, 4, v_r_769_);
v___x_912_ = v_reuseFailAlloc_913_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
return v___x_912_;
}
}
default: 
{
lean_object* v_impl_914_; lean_object* v___x_915_; 
lean_dec(v_size_765_);
v_impl_914_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_k_762_, v_v_763_, v_r_769_);
v___x_915_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_768_) == 0)
{
lean_object* v_size_916_; lean_object* v_size_917_; lean_object* v_k_918_; lean_object* v_v_919_; lean_object* v_l_920_; lean_object* v_r_921_; lean_object* v___x_922_; lean_object* v___x_923_; uint8_t v___x_924_; 
v_size_916_ = lean_ctor_get(v_l_768_, 0);
v_size_917_ = lean_ctor_get(v_impl_914_, 0);
v_k_918_ = lean_ctor_get(v_impl_914_, 1);
v_v_919_ = lean_ctor_get(v_impl_914_, 2);
v_l_920_ = lean_ctor_get(v_impl_914_, 3);
lean_inc(v_l_920_);
v_r_921_ = lean_ctor_get(v_impl_914_, 4);
v___x_922_ = lean_unsigned_to_nat(3u);
v___x_923_ = lean_nat_mul(v___x_922_, v_size_916_);
v___x_924_ = lean_nat_dec_lt(v___x_923_, v_size_917_);
lean_dec(v___x_923_);
if (v___x_924_ == 0)
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_928_; 
lean_dec(v_l_920_);
v___x_925_ = lean_nat_add(v___x_915_, v_size_916_);
v___x_926_ = lean_nat_add(v___x_925_, v_size_917_);
lean_dec(v___x_925_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 4, v_impl_914_);
lean_ctor_set(v___x_771_, 0, v___x_926_);
v___x_928_ = v___x_771_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_929_; 
v_reuseFailAlloc_929_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_929_, 0, v___x_926_);
lean_ctor_set(v_reuseFailAlloc_929_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_929_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_929_, 3, v_l_768_);
lean_ctor_set(v_reuseFailAlloc_929_, 4, v_impl_914_);
v___x_928_ = v_reuseFailAlloc_929_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
return v___x_928_;
}
}
else
{
lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_993_; 
lean_inc(v_r_921_);
lean_inc(v_v_919_);
lean_inc(v_k_918_);
lean_inc(v_size_917_);
v_isSharedCheck_993_ = !lean_is_exclusive(v_impl_914_);
if (v_isSharedCheck_993_ == 0)
{
lean_object* v_unused_994_; lean_object* v_unused_995_; lean_object* v_unused_996_; lean_object* v_unused_997_; lean_object* v_unused_998_; 
v_unused_994_ = lean_ctor_get(v_impl_914_, 4);
lean_dec(v_unused_994_);
v_unused_995_ = lean_ctor_get(v_impl_914_, 3);
lean_dec(v_unused_995_);
v_unused_996_ = lean_ctor_get(v_impl_914_, 2);
lean_dec(v_unused_996_);
v_unused_997_ = lean_ctor_get(v_impl_914_, 1);
lean_dec(v_unused_997_);
v_unused_998_ = lean_ctor_get(v_impl_914_, 0);
lean_dec(v_unused_998_);
v___x_931_ = v_impl_914_;
v_isShared_932_ = v_isSharedCheck_993_;
goto v_resetjp_930_;
}
else
{
lean_dec(v_impl_914_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_993_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
lean_object* v_size_933_; lean_object* v_k_934_; lean_object* v_v_935_; lean_object* v_l_936_; lean_object* v_r_937_; lean_object* v_size_938_; lean_object* v___x_939_; lean_object* v___x_940_; uint8_t v___x_941_; 
v_size_933_ = lean_ctor_get(v_l_920_, 0);
v_k_934_ = lean_ctor_get(v_l_920_, 1);
v_v_935_ = lean_ctor_get(v_l_920_, 2);
v_l_936_ = lean_ctor_get(v_l_920_, 3);
v_r_937_ = lean_ctor_get(v_l_920_, 4);
v_size_938_ = lean_ctor_get(v_r_921_, 0);
v___x_939_ = lean_unsigned_to_nat(2u);
v___x_940_ = lean_nat_mul(v___x_939_, v_size_938_);
v___x_941_ = lean_nat_dec_lt(v_size_933_, v___x_940_);
lean_dec(v___x_940_);
if (v___x_941_ == 0)
{
lean_object* v___x_943_; uint8_t v_isShared_944_; uint8_t v_isSharedCheck_969_; 
lean_inc(v_r_937_);
lean_inc(v_l_936_);
lean_inc(v_v_935_);
lean_inc(v_k_934_);
v_isSharedCheck_969_ = !lean_is_exclusive(v_l_920_);
if (v_isSharedCheck_969_ == 0)
{
lean_object* v_unused_970_; lean_object* v_unused_971_; lean_object* v_unused_972_; lean_object* v_unused_973_; lean_object* v_unused_974_; 
v_unused_970_ = lean_ctor_get(v_l_920_, 4);
lean_dec(v_unused_970_);
v_unused_971_ = lean_ctor_get(v_l_920_, 3);
lean_dec(v_unused_971_);
v_unused_972_ = lean_ctor_get(v_l_920_, 2);
lean_dec(v_unused_972_);
v_unused_973_ = lean_ctor_get(v_l_920_, 1);
lean_dec(v_unused_973_);
v_unused_974_ = lean_ctor_get(v_l_920_, 0);
lean_dec(v_unused_974_);
v___x_943_ = v_l_920_;
v_isShared_944_ = v_isSharedCheck_969_;
goto v_resetjp_942_;
}
else
{
lean_dec(v_l_920_);
v___x_943_ = lean_box(0);
v_isShared_944_ = v_isSharedCheck_969_;
goto v_resetjp_942_;
}
v_resetjp_942_:
{
lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___y_948_; lean_object* v___y_949_; lean_object* v___y_950_; lean_object* v___y_959_; 
v___x_945_ = lean_nat_add(v___x_915_, v_size_916_);
v___x_946_ = lean_nat_add(v___x_945_, v_size_917_);
lean_dec(v_size_917_);
if (lean_obj_tag(v_l_936_) == 0)
{
lean_object* v_size_967_; 
v_size_967_ = lean_ctor_get(v_l_936_, 0);
lean_inc(v_size_967_);
v___y_959_ = v_size_967_;
goto v___jp_958_;
}
else
{
lean_object* v___x_968_; 
v___x_968_ = lean_unsigned_to_nat(0u);
v___y_959_ = v___x_968_;
goto v___jp_958_;
}
v___jp_947_:
{
lean_object* v___x_951_; lean_object* v___x_953_; 
v___x_951_ = lean_nat_add(v___y_948_, v___y_950_);
lean_dec(v___y_950_);
lean_dec(v___y_948_);
if (v_isShared_944_ == 0)
{
lean_ctor_set(v___x_943_, 4, v_r_921_);
lean_ctor_set(v___x_943_, 3, v_r_937_);
lean_ctor_set(v___x_943_, 2, v_v_919_);
lean_ctor_set(v___x_943_, 1, v_k_918_);
lean_ctor_set(v___x_943_, 0, v___x_951_);
v___x_953_ = v___x_943_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v___x_951_);
lean_ctor_set(v_reuseFailAlloc_957_, 1, v_k_918_);
lean_ctor_set(v_reuseFailAlloc_957_, 2, v_v_919_);
lean_ctor_set(v_reuseFailAlloc_957_, 3, v_r_937_);
lean_ctor_set(v_reuseFailAlloc_957_, 4, v_r_921_);
v___x_953_ = v_reuseFailAlloc_957_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
lean_object* v___x_955_; 
if (v_isShared_932_ == 0)
{
lean_ctor_set(v___x_931_, 4, v___x_953_);
lean_ctor_set(v___x_931_, 3, v___y_949_);
lean_ctor_set(v___x_931_, 2, v_v_935_);
lean_ctor_set(v___x_931_, 1, v_k_934_);
lean_ctor_set(v___x_931_, 0, v___x_946_);
v___x_955_ = v___x_931_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_956_; 
v_reuseFailAlloc_956_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_956_, 0, v___x_946_);
lean_ctor_set(v_reuseFailAlloc_956_, 1, v_k_934_);
lean_ctor_set(v_reuseFailAlloc_956_, 2, v_v_935_);
lean_ctor_set(v_reuseFailAlloc_956_, 3, v___y_949_);
lean_ctor_set(v_reuseFailAlloc_956_, 4, v___x_953_);
v___x_955_ = v_reuseFailAlloc_956_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
return v___x_955_;
}
}
}
v___jp_958_:
{
lean_object* v___x_960_; lean_object* v___x_962_; 
v___x_960_ = lean_nat_add(v___x_945_, v___y_959_);
lean_dec(v___y_959_);
lean_dec(v___x_945_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 4, v_l_936_);
lean_ctor_set(v___x_771_, 0, v___x_960_);
v___x_962_ = v___x_771_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v___x_960_);
lean_ctor_set(v_reuseFailAlloc_966_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_966_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_966_, 3, v_l_768_);
lean_ctor_set(v_reuseFailAlloc_966_, 4, v_l_936_);
v___x_962_ = v_reuseFailAlloc_966_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
lean_object* v___x_963_; 
v___x_963_ = lean_nat_add(v___x_915_, v_size_938_);
if (lean_obj_tag(v_r_937_) == 0)
{
lean_object* v_size_964_; 
v_size_964_ = lean_ctor_get(v_r_937_, 0);
lean_inc(v_size_964_);
v___y_948_ = v___x_963_;
v___y_949_ = v___x_962_;
v___y_950_ = v_size_964_;
goto v___jp_947_;
}
else
{
lean_object* v___x_965_; 
v___x_965_ = lean_unsigned_to_nat(0u);
v___y_948_ = v___x_963_;
v___y_949_ = v___x_962_;
v___y_950_ = v___x_965_;
goto v___jp_947_;
}
}
}
}
}
else
{
lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_979_; 
lean_del_object(v___x_771_);
v___x_975_ = lean_nat_add(v___x_915_, v_size_916_);
v___x_976_ = lean_nat_add(v___x_975_, v_size_917_);
lean_dec(v_size_917_);
v___x_977_ = lean_nat_add(v___x_975_, v_size_933_);
lean_dec(v___x_975_);
lean_inc_ref(v_l_768_);
if (v_isShared_932_ == 0)
{
lean_ctor_set(v___x_931_, 4, v_l_920_);
lean_ctor_set(v___x_931_, 3, v_l_768_);
lean_ctor_set(v___x_931_, 2, v_v_767_);
lean_ctor_set(v___x_931_, 1, v_k_766_);
lean_ctor_set(v___x_931_, 0, v___x_977_);
v___x_979_ = v___x_931_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v___x_977_);
lean_ctor_set(v_reuseFailAlloc_992_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_992_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_992_, 3, v_l_768_);
lean_ctor_set(v_reuseFailAlloc_992_, 4, v_l_920_);
v___x_979_ = v_reuseFailAlloc_992_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_986_; 
v_isSharedCheck_986_ = !lean_is_exclusive(v_l_768_);
if (v_isSharedCheck_986_ == 0)
{
lean_object* v_unused_987_; lean_object* v_unused_988_; lean_object* v_unused_989_; lean_object* v_unused_990_; lean_object* v_unused_991_; 
v_unused_987_ = lean_ctor_get(v_l_768_, 4);
lean_dec(v_unused_987_);
v_unused_988_ = lean_ctor_get(v_l_768_, 3);
lean_dec(v_unused_988_);
v_unused_989_ = lean_ctor_get(v_l_768_, 2);
lean_dec(v_unused_989_);
v_unused_990_ = lean_ctor_get(v_l_768_, 1);
lean_dec(v_unused_990_);
v_unused_991_ = lean_ctor_get(v_l_768_, 0);
lean_dec(v_unused_991_);
v___x_981_ = v_l_768_;
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
else
{
lean_dec(v_l_768_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_984_; 
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 4, v_r_921_);
lean_ctor_set(v___x_981_, 3, v___x_979_);
lean_ctor_set(v___x_981_, 2, v_v_919_);
lean_ctor_set(v___x_981_, 1, v_k_918_);
lean_ctor_set(v___x_981_, 0, v___x_976_);
v___x_984_ = v___x_981_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v___x_976_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v_k_918_);
lean_ctor_set(v_reuseFailAlloc_985_, 2, v_v_919_);
lean_ctor_set(v_reuseFailAlloc_985_, 3, v___x_979_);
lean_ctor_set(v_reuseFailAlloc_985_, 4, v_r_921_);
v___x_984_ = v_reuseFailAlloc_985_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
return v___x_984_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_999_; 
v_l_999_ = lean_ctor_get(v_impl_914_, 3);
lean_inc(v_l_999_);
if (lean_obj_tag(v_l_999_) == 0)
{
lean_object* v_r_1000_; lean_object* v_k_1001_; lean_object* v_v_1002_; lean_object* v___x_1004_; uint8_t v_isShared_1005_; uint8_t v_isSharedCheck_1025_; 
v_r_1000_ = lean_ctor_get(v_impl_914_, 4);
v_k_1001_ = lean_ctor_get(v_impl_914_, 1);
v_v_1002_ = lean_ctor_get(v_impl_914_, 2);
v_isSharedCheck_1025_ = !lean_is_exclusive(v_impl_914_);
if (v_isSharedCheck_1025_ == 0)
{
lean_object* v_unused_1026_; lean_object* v_unused_1027_; 
v_unused_1026_ = lean_ctor_get(v_impl_914_, 3);
lean_dec(v_unused_1026_);
v_unused_1027_ = lean_ctor_get(v_impl_914_, 0);
lean_dec(v_unused_1027_);
v___x_1004_ = v_impl_914_;
v_isShared_1005_ = v_isSharedCheck_1025_;
goto v_resetjp_1003_;
}
else
{
lean_inc(v_r_1000_);
lean_inc(v_v_1002_);
lean_inc(v_k_1001_);
lean_dec(v_impl_914_);
v___x_1004_ = lean_box(0);
v_isShared_1005_ = v_isSharedCheck_1025_;
goto v_resetjp_1003_;
}
v_resetjp_1003_:
{
lean_object* v_k_1006_; lean_object* v_v_1007_; lean_object* v___x_1009_; uint8_t v_isShared_1010_; uint8_t v_isSharedCheck_1021_; 
v_k_1006_ = lean_ctor_get(v_l_999_, 1);
v_v_1007_ = lean_ctor_get(v_l_999_, 2);
v_isSharedCheck_1021_ = !lean_is_exclusive(v_l_999_);
if (v_isSharedCheck_1021_ == 0)
{
lean_object* v_unused_1022_; lean_object* v_unused_1023_; lean_object* v_unused_1024_; 
v_unused_1022_ = lean_ctor_get(v_l_999_, 4);
lean_dec(v_unused_1022_);
v_unused_1023_ = lean_ctor_get(v_l_999_, 3);
lean_dec(v_unused_1023_);
v_unused_1024_ = lean_ctor_get(v_l_999_, 0);
lean_dec(v_unused_1024_);
v___x_1009_ = v_l_999_;
v_isShared_1010_ = v_isSharedCheck_1021_;
goto v_resetjp_1008_;
}
else
{
lean_inc(v_v_1007_);
lean_inc(v_k_1006_);
lean_dec(v_l_999_);
v___x_1009_ = lean_box(0);
v_isShared_1010_ = v_isSharedCheck_1021_;
goto v_resetjp_1008_;
}
v_resetjp_1008_:
{
lean_object* v___x_1011_; lean_object* v___x_1013_; 
v___x_1011_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1000_, 2);
if (v_isShared_1010_ == 0)
{
lean_ctor_set(v___x_1009_, 4, v_r_1000_);
lean_ctor_set(v___x_1009_, 3, v_r_1000_);
lean_ctor_set(v___x_1009_, 2, v_v_767_);
lean_ctor_set(v___x_1009_, 1, v_k_766_);
lean_ctor_set(v___x_1009_, 0, v___x_915_);
v___x_1013_ = v___x_1009_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1020_; 
v_reuseFailAlloc_1020_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1020_, 0, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_1020_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_1020_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_1020_, 3, v_r_1000_);
lean_ctor_set(v_reuseFailAlloc_1020_, 4, v_r_1000_);
v___x_1013_ = v_reuseFailAlloc_1020_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
lean_object* v___x_1015_; 
lean_inc(v_r_1000_);
if (v_isShared_1005_ == 0)
{
lean_ctor_set(v___x_1004_, 3, v_r_1000_);
lean_ctor_set(v___x_1004_, 0, v___x_915_);
v___x_1015_ = v___x_1004_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_1019_, 1, v_k_1001_);
lean_ctor_set(v_reuseFailAlloc_1019_, 2, v_v_1002_);
lean_ctor_set(v_reuseFailAlloc_1019_, 3, v_r_1000_);
lean_ctor_set(v_reuseFailAlloc_1019_, 4, v_r_1000_);
v___x_1015_ = v_reuseFailAlloc_1019_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
lean_object* v___x_1017_; 
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 4, v___x_1015_);
lean_ctor_set(v___x_771_, 3, v___x_1013_);
lean_ctor_set(v___x_771_, 2, v_v_1007_);
lean_ctor_set(v___x_771_, 1, v_k_1006_);
lean_ctor_set(v___x_771_, 0, v___x_1011_);
v___x_1017_ = v___x_771_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v___x_1011_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v_k_1006_);
lean_ctor_set(v_reuseFailAlloc_1018_, 2, v_v_1007_);
lean_ctor_set(v_reuseFailAlloc_1018_, 3, v___x_1013_);
lean_ctor_set(v_reuseFailAlloc_1018_, 4, v___x_1015_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
return v___x_1017_;
}
}
}
}
}
}
else
{
lean_object* v_r_1028_; 
v_r_1028_ = lean_ctor_get(v_impl_914_, 4);
lean_inc(v_r_1028_);
if (lean_obj_tag(v_r_1028_) == 0)
{
lean_object* v_k_1029_; lean_object* v_v_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1041_; 
v_k_1029_ = lean_ctor_get(v_impl_914_, 1);
v_v_1030_ = lean_ctor_get(v_impl_914_, 2);
v_isSharedCheck_1041_ = !lean_is_exclusive(v_impl_914_);
if (v_isSharedCheck_1041_ == 0)
{
lean_object* v_unused_1042_; lean_object* v_unused_1043_; lean_object* v_unused_1044_; 
v_unused_1042_ = lean_ctor_get(v_impl_914_, 4);
lean_dec(v_unused_1042_);
v_unused_1043_ = lean_ctor_get(v_impl_914_, 3);
lean_dec(v_unused_1043_);
v_unused_1044_ = lean_ctor_get(v_impl_914_, 0);
lean_dec(v_unused_1044_);
v___x_1032_ = v_impl_914_;
v_isShared_1033_ = v_isSharedCheck_1041_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_v_1030_);
lean_inc(v_k_1029_);
lean_dec(v_impl_914_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1041_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v___x_1034_; lean_object* v___x_1036_; 
v___x_1034_ = lean_unsigned_to_nat(3u);
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 4, v_l_999_);
lean_ctor_set(v___x_1032_, 2, v_v_767_);
lean_ctor_set(v___x_1032_, 1, v_k_766_);
lean_ctor_set(v___x_1032_, 0, v___x_915_);
v___x_1036_ = v___x_1032_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_1040_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_1040_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_1040_, 3, v_l_999_);
lean_ctor_set(v_reuseFailAlloc_1040_, 4, v_l_999_);
v___x_1036_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
lean_object* v___x_1038_; 
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 4, v_r_1028_);
lean_ctor_set(v___x_771_, 3, v___x_1036_);
lean_ctor_set(v___x_771_, 2, v_v_1030_);
lean_ctor_set(v___x_771_, 1, v_k_1029_);
lean_ctor_set(v___x_771_, 0, v___x_1034_);
v___x_1038_ = v___x_771_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v___x_1034_);
lean_ctor_set(v_reuseFailAlloc_1039_, 1, v_k_1029_);
lean_ctor_set(v_reuseFailAlloc_1039_, 2, v_v_1030_);
lean_ctor_set(v_reuseFailAlloc_1039_, 3, v___x_1036_);
lean_ctor_set(v_reuseFailAlloc_1039_, 4, v_r_1028_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
}
else
{
lean_object* v___x_1045_; lean_object* v___x_1047_; 
v___x_1045_ = lean_unsigned_to_nat(2u);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 4, v_impl_914_);
lean_ctor_set(v___x_771_, 3, v_r_1028_);
lean_ctor_set(v___x_771_, 0, v___x_1045_);
v___x_1047_ = v___x_771_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v___x_1045_);
lean_ctor_set(v_reuseFailAlloc_1048_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_1048_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_1048_, 3, v_r_1028_);
lean_ctor_set(v_reuseFailAlloc_1048_, 4, v_impl_914_);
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
}
}
}
else
{
lean_object* v___x_1050_; lean_object* v___x_1051_; 
v___x_1050_ = lean_unsigned_to_nat(1u);
v___x_1051_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1051_, 0, v___x_1050_);
lean_ctor_set(v___x_1051_, 1, v_k_762_);
lean_ctor_set(v___x_1051_, 2, v_v_763_);
lean_ctor_set(v___x_1051_, 3, v_t_764_);
lean_ctor_set(v___x_1051_, 4, v_t_764_);
return v___x_1051_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(lean_object* v_k_1052_, lean_object* v_t_1053_){
_start:
{
if (lean_obj_tag(v_t_1053_) == 0)
{
lean_object* v_k_1054_; lean_object* v_l_1055_; lean_object* v_r_1056_; uint8_t v___x_1057_; 
v_k_1054_ = lean_ctor_get(v_t_1053_, 1);
v_l_1055_ = lean_ctor_get(v_t_1053_, 3);
v_r_1056_ = lean_ctor_get(v_t_1053_, 4);
v___x_1057_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1052_, v_k_1054_);
switch(v___x_1057_)
{
case 0:
{
v_t_1053_ = v_l_1055_;
goto _start;
}
case 1:
{
uint8_t v___x_1059_; 
v___x_1059_ = 1;
return v___x_1059_;
}
default: 
{
v_t_1053_ = v_r_1056_;
goto _start;
}
}
}
else
{
uint8_t v___x_1061_; 
v___x_1061_ = 0;
return v___x_1061_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg___boxed(lean_object* v_k_1062_, lean_object* v_t_1063_){
_start:
{
uint8_t v_res_1064_; lean_object* v_r_1065_; 
v_res_1064_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v_k_1062_, v_t_1063_);
lean_dec(v_t_1063_);
lean_dec(v_k_1062_);
v_r_1065_ = lean_box(v_res_1064_);
return v_r_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_instSingletonFVarIdFVarIdSet___lam__0(lean_object* v___y_1066_){
_start:
{
lean_object* v___x_1067_; uint8_t v___x_1068_; 
v___x_1067_ = lean_box(1);
v___x_1068_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v___y_1066_, v___x_1067_);
if (v___x_1068_ == 0)
{
lean_object* v___x_1069_; lean_object* v___x_1070_; 
v___x_1069_ = lean_box(0);
v___x_1070_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v___y_1066_, v___x_1069_, v___x_1067_);
return v___x_1070_;
}
else
{
lean_dec(v___y_1066_);
return v___x_1067_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0(lean_object* v_00_u03b2_1073_, lean_object* v_k_1074_, lean_object* v_t_1075_){
_start:
{
uint8_t v___x_1076_; 
v___x_1076_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v_k_1074_, v_t_1075_);
return v___x_1076_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___boxed(lean_object* v_00_u03b2_1077_, lean_object* v_k_1078_, lean_object* v_t_1079_){
_start:
{
uint8_t v_res_1080_; lean_object* v_r_1081_; 
v_res_1080_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0(v_00_u03b2_1077_, v_k_1078_, v_t_1079_);
lean_dec(v_t_1079_);
lean_dec(v_k_1078_);
v_r_1081_ = lean_box(v_res_1080_);
return v_r_1081_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1(lean_object* v_00_u03b2_1082_, lean_object* v_k_1083_, lean_object* v_v_1084_, lean_object* v_t_1085_, lean_object* v_hl_1086_){
_start:
{
lean_object* v___x_1087_; 
v___x_1087_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_k_1083_, v_v_1084_, v_t_1085_);
return v___x_1087_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0(lean_object* v_f_1088_, lean_object* v_a_1089_, lean_object* v_b_1090_, lean_object* v_c_1091_){
_start:
{
lean_object* v___x_1092_; 
v___x_1092_ = lean_apply_2(v_f_1088_, v_a_1089_, v_c_1091_);
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1(lean_object* v_toPure_1093_, lean_object* v_____do__lift_1094_){
_start:
{
lean_object* v_a_1095_; lean_object* v___x_1096_; 
v_a_1095_ = lean_ctor_get(v_____do__lift_1094_, 0);
lean_inc(v_a_1095_);
lean_dec_ref(v_____do__lift_1094_);
v___x_1096_ = lean_apply_2(v_toPure_1093_, lean_box(0), v_a_1095_);
return v___x_1096_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg(lean_object* v_inst_1097_, lean_object* v_m_1098_, lean_object* v_init_1099_, lean_object* v_f_1100_){
_start:
{
lean_object* v_toApplicative_1101_; lean_object* v_toBind_1102_; lean_object* v_toPure_1103_; lean_object* v___f_1104_; lean_object* v___x_1105_; lean_object* v___f_1106_; lean_object* v___x_1107_; 
v_toApplicative_1101_ = lean_ctor_get(v_inst_1097_, 0);
v_toBind_1102_ = lean_ctor_get(v_inst_1097_, 1);
lean_inc(v_toBind_1102_);
v_toPure_1103_ = lean_ctor_get(v_toApplicative_1101_, 1);
lean_inc(v_toPure_1103_);
v___f_1104_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1104_, 0, v_f_1100_);
v___x_1105_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1097_, v___f_1104_, v_init_1099_, v_m_1098_);
v___f_1106_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1106_, 0, v_toPure_1103_);
v___x_1107_ = lean_apply_4(v_toBind_1102_, lean_box(0), lean_box(0), v___x_1105_, v___f_1106_);
return v___x_1107_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1(lean_object* v_m_1108_, lean_object* v_inst_1109_, lean_object* v_00_u03b2_1110_, lean_object* v_m_1111_, lean_object* v_init_1112_, lean_object* v_f_1113_){
_start:
{
lean_object* v_toApplicative_1114_; lean_object* v_toBind_1115_; lean_object* v_toPure_1116_; lean_object* v___f_1117_; lean_object* v___x_1118_; lean_object* v___f_1119_; lean_object* v___x_1120_; 
v_toApplicative_1114_ = lean_ctor_get(v_inst_1109_, 0);
v_toBind_1115_ = lean_ctor_get(v_inst_1109_, 1);
lean_inc(v_toBind_1115_);
v_toPure_1116_ = lean_ctor_get(v_toApplicative_1114_, 1);
lean_inc(v_toPure_1116_);
v___f_1117_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1117_, 0, v_f_1113_);
v___x_1118_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1109_, v___f_1117_, v_init_1112_, v_m_1111_);
v___f_1119_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1119_, 0, v_toPure_1116_);
v___x_1120_ = lean_apply_4(v_toBind_1115_, lean_box(0), lean_box(0), v___x_1118_, v___f_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___redArg(lean_object* v_inst_1121_){
_start:
{
lean_object* v___x_1122_; 
v___x_1122_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1122_, 0, lean_box(0));
lean_closure_set(v___x_1122_, 1, v_inst_1121_);
return v___x_1122_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad(lean_object* v_m_1123_, lean_object* v_inst_1124_){
_start:
{
lean_object* v___x_1125_; 
v___x_1125_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1125_, 0, lean_box(0));
lean_closure_set(v___x_1125_, 1, v_inst_1124_);
return v___x_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_insert(lean_object* v_s_1126_, lean_object* v_fvarId_1127_){
_start:
{
uint8_t v___x_1128_; 
v___x_1128_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v_fvarId_1127_, v_s_1126_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1129_ = lean_box(0);
v___x_1130_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1127_, v___x_1129_, v_s_1126_);
return v___x_1130_;
}
else
{
lean_dec(v_fvarId_1127_);
return v_s_1126_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(lean_object* v_init_1131_, lean_object* v_x_1132_){
_start:
{
if (lean_obj_tag(v_x_1132_) == 0)
{
lean_object* v_k_1133_; lean_object* v_l_1134_; lean_object* v_r_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; 
v_k_1133_ = lean_ctor_get(v_x_1132_, 1);
lean_inc(v_k_1133_);
v_l_1134_ = lean_ctor_get(v_x_1132_, 3);
lean_inc(v_l_1134_);
v_r_1135_ = lean_ctor_get(v_x_1132_, 4);
lean_inc(v_r_1135_);
lean_dec_ref_known(v_x_1132_, 5);
v___x_1136_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(v_init_1131_, v_l_1134_);
v___x_1137_ = l_Lean_FVarIdSet_insert(v___x_1136_, v_k_1133_);
v_init_1131_ = v___x_1137_;
v_x_1132_ = v_r_1135_;
goto _start;
}
else
{
return v_init_1131_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_union(lean_object* v_vs_u2081_1139_, lean_object* v_vs_u2082_1140_){
_start:
{
lean_object* v___x_1141_; 
v___x_1141_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(v_vs_u2082_1140_, v_vs_u2081_1139_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0(lean_object* v_init_1142_, lean_object* v_t_1143_){
_start:
{
lean_object* v___x_1144_; 
v___x_1144_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(v_init_1142_, v_t_1143_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofList(lean_object* v_l_1145_){
_start:
{
lean_object* v___f_1146_; lean_object* v___x_1147_; 
v___f_1146_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1147_ = l_Std_TreeSet_ofList___redArg(v_l_1145_, v___f_1146_);
return v___x_1147_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofList___boxed(lean_object* v_l_1148_){
_start:
{
lean_object* v_res_1149_; 
v_res_1149_ = l_Lean_FVarIdSet_ofList(v_l_1148_);
lean_dec(v_l_1148_);
return v_res_1149_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofArray(lean_object* v_l_1150_){
_start:
{
lean_object* v___f_1151_; lean_object* v___x_1152_; 
v___f_1151_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1152_ = l_Std_TreeSet_ofArray___redArg(v_l_1150_, v___f_1151_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofArray___boxed(lean_object* v_l_1153_){
_start:
{
lean_object* v_res_1154_; 
v_res_1154_ = l_Lean_FVarIdSet_ofArray(v_l_1153_);
lean_dec_ref(v_l_1153_);
return v_res_1154_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0(void){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___x_1155_ = lean_box(0);
v___x_1156_ = lean_unsigned_to_nat(16u);
v___x_1157_ = lean_mk_array(v___x_1156_, v___x_1155_);
return v___x_1157_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1(void){
_start:
{
lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; 
v___x_1158_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0);
v___x_1159_ = lean_unsigned_to_nat(0u);
v___x_1160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1160_, 0, v___x_1159_);
lean_ctor_set(v___x_1160_, 1, v___x_1158_);
return v___x_1160_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet___aux__1(void){
_start:
{
lean_object* v___x_1161_; 
v___x_1161_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1161_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet(void){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1162_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdHashSet___aux__1(void){
_start:
{
lean_object* v___x_1163_; 
v___x_1163_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1163_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdHashSet(void){
_start:
{
lean_object* v___x_1164_; 
v___x_1164_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdMap_insert___redArg(lean_object* v_s_1165_, lean_object* v_fvarId_1166_, lean_object* v_a_1167_){
_start:
{
lean_object* v___x_1168_; 
v___x_1168_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1166_, v_a_1167_, v_s_1165_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdMap_insert(lean_object* v_00_u03b1_1169_, lean_object* v_s_1170_, lean_object* v_fvarId_1171_, lean_object* v_a_1172_){
_start:
{
lean_object* v___x_1173_; 
v___x_1173_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1171_, v_a_1172_, v_s_1170_);
return v___x_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg(){
_start:
{
lean_object* v___x_1175_; 
v___x_1175_ = lean_box(1);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg___boxed(lean_object* v___dummy_1176_){
_start:
{
lean_object* v_res_1177_; 
v_res_1177_ = l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg();
return v_res_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1(lean_object* v_00_u03b1_1178_){
_start:
{
lean_object* v___x_1179_; 
v___x_1179_ = lean_box(1);
return v___x_1179_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___redArg(){
_start:
{
lean_object* v___x_1181_; 
v___x_1181_ = lean_box(1);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___redArg___boxed(lean_object* v___dummy_1182_){
_start:
{
lean_object* v_res_1183_; 
v_res_1183_ = l_Lean_instEmptyCollectionFVarIdMap___redArg();
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap(lean_object* v_00_u03b1_1184_){
_start:
{
lean_object* v___x_1185_; 
v___x_1185_ = lean_box(1);
return v___x_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap___redArg(){
_start:
{
lean_object* v___x_1187_; 
v___x_1187_ = lean_box(1);
return v___x_1187_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap___redArg___boxed(lean_object* v___dummy_1188_){
_start:
{
lean_object* v_res_1189_; 
v_res_1189_ = l_Lean_instInhabitedFVarIdMap___redArg();
return v_res_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap(lean_object* v_00_u03b1_1190_){
_start:
{
lean_object* v___x_1191_; 
v___x_1191_ = lean_box(1);
return v___x_1191_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarId_default(void){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = lean_box(0);
return v___x_1192_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarId(void){
_start:
{
lean_object* v___x_1193_; 
v___x_1193_ = lean_box(0);
return v___x_1193_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqMVarId_beq(lean_object* v_x_1194_, lean_object* v_x_1195_){
_start:
{
uint8_t v___x_1196_; 
v___x_1196_ = lean_name_eq(v_x_1194_, v_x_1195_);
return v___x_1196_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqMVarId_beq___boxed(lean_object* v_x_1197_, lean_object* v_x_1198_){
_start:
{
uint8_t v_res_1199_; lean_object* v_r_1200_; 
v_res_1199_ = l_Lean_instBEqMVarId_beq(v_x_1197_, v_x_1198_);
lean_dec(v_x_1198_);
lean_dec(v_x_1197_);
v_r_1200_ = lean_box(v_res_1199_);
return v_r_1200_;
}
}
LEAN_EXPORT uint64_t l_Lean_instHashableMVarId_hash(lean_object* v_t_1203_){
_start:
{
if (lean_obj_tag(v_t_1203_) == 0)
{
uint64_t v___x_1204_; 
v___x_1204_ = 1723ULL;
return v___x_1204_;
}
else
{
uint64_t v_hash_1205_; 
v_hash_1205_ = lean_ctor_get_uint64(v_t_1203_, sizeof(void*)*2);
return v_hash_1205_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableMVarId_hash___boxed(lean_object* v_t_1206_){
_start:
{
uint64_t v_res_1207_; lean_object* v_r_1208_; 
v_res_1207_ = l_Lean_instHashableMVarId_hash(v_t_1206_);
lean_dec(v_t_1206_);
v_r_1208_ = lean_box_uint64(v_res_1207_);
return v_r_1208_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_1212_; 
v___x_1212_ = lean_box(1);
return v___x_1212_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarIdSet(void){
_start:
{
lean_object* v___x_1213_; 
v___x_1213_ = lean_box(1);
return v___x_1213_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionMVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_1214_; 
v___x_1214_ = lean_box(1);
return v___x_1214_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionMVarIdSet(void){
_start:
{
lean_object* v___x_1215_; 
v___x_1215_ = lean_box(1);
return v___x_1215_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(lean_object* v_k_1216_, lean_object* v_t_1217_){
_start:
{
if (lean_obj_tag(v_t_1217_) == 0)
{
lean_object* v_k_1218_; lean_object* v_l_1219_; lean_object* v_r_1220_; uint8_t v___x_1221_; 
v_k_1218_ = lean_ctor_get(v_t_1217_, 1);
v_l_1219_ = lean_ctor_get(v_t_1217_, 3);
v_r_1220_ = lean_ctor_get(v_t_1217_, 4);
v___x_1221_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1216_, v_k_1218_);
switch(v___x_1221_)
{
case 0:
{
v_t_1217_ = v_l_1219_;
goto _start;
}
case 1:
{
uint8_t v___x_1223_; 
v___x_1223_ = 1;
return v___x_1223_;
}
default: 
{
v_t_1217_ = v_r_1220_;
goto _start;
}
}
}
else
{
uint8_t v___x_1225_; 
v___x_1225_ = 0;
return v___x_1225_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg___boxed(lean_object* v_k_1226_, lean_object* v_t_1227_){
_start:
{
uint8_t v_res_1228_; lean_object* v_r_1229_; 
v_res_1228_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(v_k_1226_, v_t_1227_);
lean_dec(v_t_1227_);
lean_dec(v_k_1226_);
v_r_1229_ = lean_box(v_res_1228_);
return v_r_1229_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(lean_object* v_k_1230_, lean_object* v_v_1231_, lean_object* v_t_1232_){
_start:
{
if (lean_obj_tag(v_t_1232_) == 0)
{
lean_object* v_size_1233_; lean_object* v_k_1234_; lean_object* v_v_1235_; lean_object* v_l_1236_; lean_object* v_r_1237_; lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1517_; 
v_size_1233_ = lean_ctor_get(v_t_1232_, 0);
v_k_1234_ = lean_ctor_get(v_t_1232_, 1);
v_v_1235_ = lean_ctor_get(v_t_1232_, 2);
v_l_1236_ = lean_ctor_get(v_t_1232_, 3);
v_r_1237_ = lean_ctor_get(v_t_1232_, 4);
v_isSharedCheck_1517_ = !lean_is_exclusive(v_t_1232_);
if (v_isSharedCheck_1517_ == 0)
{
v___x_1239_ = v_t_1232_;
v_isShared_1240_ = v_isSharedCheck_1517_;
goto v_resetjp_1238_;
}
else
{
lean_inc(v_r_1237_);
lean_inc(v_l_1236_);
lean_inc(v_v_1235_);
lean_inc(v_k_1234_);
lean_inc(v_size_1233_);
lean_dec(v_t_1232_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1517_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
uint8_t v___x_1241_; 
v___x_1241_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1230_, v_k_1234_);
switch(v___x_1241_)
{
case 0:
{
lean_object* v_impl_1242_; lean_object* v___x_1243_; 
lean_dec(v_size_1233_);
v_impl_1242_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_k_1230_, v_v_1231_, v_l_1236_);
v___x_1243_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_1237_) == 0)
{
lean_object* v_size_1244_; lean_object* v_size_1245_; lean_object* v_k_1246_; lean_object* v_v_1247_; lean_object* v_l_1248_; lean_object* v_r_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; uint8_t v___x_1252_; 
v_size_1244_ = lean_ctor_get(v_r_1237_, 0);
v_size_1245_ = lean_ctor_get(v_impl_1242_, 0);
v_k_1246_ = lean_ctor_get(v_impl_1242_, 1);
v_v_1247_ = lean_ctor_get(v_impl_1242_, 2);
v_l_1248_ = lean_ctor_get(v_impl_1242_, 3);
v_r_1249_ = lean_ctor_get(v_impl_1242_, 4);
lean_inc(v_r_1249_);
v___x_1250_ = lean_unsigned_to_nat(3u);
v___x_1251_ = lean_nat_mul(v___x_1250_, v_size_1244_);
v___x_1252_ = lean_nat_dec_lt(v___x_1251_, v_size_1245_);
lean_dec(v___x_1251_);
if (v___x_1252_ == 0)
{
lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1256_; 
lean_dec(v_r_1249_);
v___x_1253_ = lean_nat_add(v___x_1243_, v_size_1245_);
v___x_1254_ = lean_nat_add(v___x_1253_, v_size_1244_);
lean_dec(v___x_1253_);
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 3, v_impl_1242_);
lean_ctor_set(v___x_1239_, 0, v___x_1254_);
v___x_1256_ = v___x_1239_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v___x_1254_);
lean_ctor_set(v_reuseFailAlloc_1257_, 1, v_k_1234_);
lean_ctor_set(v_reuseFailAlloc_1257_, 2, v_v_1235_);
lean_ctor_set(v_reuseFailAlloc_1257_, 3, v_impl_1242_);
lean_ctor_set(v_reuseFailAlloc_1257_, 4, v_r_1237_);
v___x_1256_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
return v___x_1256_;
}
}
else
{
lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1323_; 
lean_inc(v_l_1248_);
lean_inc(v_v_1247_);
lean_inc(v_k_1246_);
lean_inc(v_size_1245_);
v_isSharedCheck_1323_ = !lean_is_exclusive(v_impl_1242_);
if (v_isSharedCheck_1323_ == 0)
{
lean_object* v_unused_1324_; lean_object* v_unused_1325_; lean_object* v_unused_1326_; lean_object* v_unused_1327_; lean_object* v_unused_1328_; 
v_unused_1324_ = lean_ctor_get(v_impl_1242_, 4);
lean_dec(v_unused_1324_);
v_unused_1325_ = lean_ctor_get(v_impl_1242_, 3);
lean_dec(v_unused_1325_);
v_unused_1326_ = lean_ctor_get(v_impl_1242_, 2);
lean_dec(v_unused_1326_);
v_unused_1327_ = lean_ctor_get(v_impl_1242_, 1);
lean_dec(v_unused_1327_);
v_unused_1328_ = lean_ctor_get(v_impl_1242_, 0);
lean_dec(v_unused_1328_);
v___x_1259_ = v_impl_1242_;
v_isShared_1260_ = v_isSharedCheck_1323_;
goto v_resetjp_1258_;
}
else
{
lean_dec(v_impl_1242_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1323_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v_size_1261_; lean_object* v_size_1262_; lean_object* v_k_1263_; lean_object* v_v_1264_; lean_object* v_l_1265_; lean_object* v_r_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; uint8_t v___x_1269_; 
v_size_1261_ = lean_ctor_get(v_l_1248_, 0);
v_size_1262_ = lean_ctor_get(v_r_1249_, 0);
v_k_1263_ = lean_ctor_get(v_r_1249_, 1);
v_v_1264_ = lean_ctor_get(v_r_1249_, 2);
v_l_1265_ = lean_ctor_get(v_r_1249_, 3);
v_r_1266_ = lean_ctor_get(v_r_1249_, 4);
v___x_1267_ = lean_unsigned_to_nat(2u);
v___x_1268_ = lean_nat_mul(v___x_1267_, v_size_1261_);
v___x_1269_ = lean_nat_dec_lt(v_size_1262_, v___x_1268_);
lean_dec(v___x_1268_);
if (v___x_1269_ == 0)
{
lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1298_; 
lean_inc(v_r_1266_);
lean_inc(v_l_1265_);
lean_inc(v_v_1264_);
lean_inc(v_k_1263_);
v_isSharedCheck_1298_ = !lean_is_exclusive(v_r_1249_);
if (v_isSharedCheck_1298_ == 0)
{
lean_object* v_unused_1299_; lean_object* v_unused_1300_; lean_object* v_unused_1301_; lean_object* v_unused_1302_; lean_object* v_unused_1303_; 
v_unused_1299_ = lean_ctor_get(v_r_1249_, 4);
lean_dec(v_unused_1299_);
v_unused_1300_ = lean_ctor_get(v_r_1249_, 3);
lean_dec(v_unused_1300_);
v_unused_1301_ = lean_ctor_get(v_r_1249_, 2);
lean_dec(v_unused_1301_);
v_unused_1302_ = lean_ctor_get(v_r_1249_, 1);
lean_dec(v_unused_1302_);
v_unused_1303_ = lean_ctor_get(v_r_1249_, 0);
lean_dec(v_unused_1303_);
v___x_1271_ = v_r_1249_;
v_isShared_1272_ = v_isSharedCheck_1298_;
goto v_resetjp_1270_;
}
else
{
lean_dec(v_r_1249_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1298_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___y_1276_; lean_object* v___y_1277_; lean_object* v___y_1278_; lean_object* v___x_1286_; lean_object* v___y_1288_; 
v___x_1273_ = lean_nat_add(v___x_1243_, v_size_1245_);
lean_dec(v_size_1245_);
v___x_1274_ = lean_nat_add(v___x_1273_, v_size_1244_);
lean_dec(v___x_1273_);
v___x_1286_ = lean_nat_add(v___x_1243_, v_size_1261_);
if (lean_obj_tag(v_l_1265_) == 0)
{
lean_object* v_size_1296_; 
v_size_1296_ = lean_ctor_get(v_l_1265_, 0);
lean_inc(v_size_1296_);
v___y_1288_ = v_size_1296_;
goto v___jp_1287_;
}
else
{
lean_object* v___x_1297_; 
v___x_1297_ = lean_unsigned_to_nat(0u);
v___y_1288_ = v___x_1297_;
goto v___jp_1287_;
}
v___jp_1275_:
{
lean_object* v___x_1279_; lean_object* v___x_1281_; 
v___x_1279_ = lean_nat_add(v___y_1277_, v___y_1278_);
lean_dec(v___y_1278_);
lean_dec(v___y_1277_);
if (v_isShared_1272_ == 0)
{
lean_ctor_set(v___x_1271_, 4, v_r_1237_);
lean_ctor_set(v___x_1271_, 3, v_r_1266_);
lean_ctor_set(v___x_1271_, 2, v_v_1235_);
lean_ctor_set(v___x_1271_, 1, v_k_1234_);
lean_ctor_set(v___x_1271_, 0, v___x_1279_);
v___x_1281_ = v___x_1271_;
goto v_reusejp_1280_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v___x_1279_);
lean_ctor_set(v_reuseFailAlloc_1285_, 1, v_k_1234_);
lean_ctor_set(v_reuseFailAlloc_1285_, 2, v_v_1235_);
lean_ctor_set(v_reuseFailAlloc_1285_, 3, v_r_1266_);
lean_ctor_set(v_reuseFailAlloc_1285_, 4, v_r_1237_);
v___x_1281_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1280_;
}
v_reusejp_1280_:
{
lean_object* v___x_1283_; 
if (v_isShared_1260_ == 0)
{
lean_ctor_set(v___x_1259_, 4, v___x_1281_);
lean_ctor_set(v___x_1259_, 3, v___y_1276_);
lean_ctor_set(v___x_1259_, 2, v_v_1264_);
lean_ctor_set(v___x_1259_, 1, v_k_1263_);
lean_ctor_set(v___x_1259_, 0, v___x_1274_);
v___x_1283_ = v___x_1259_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v___x_1274_);
lean_ctor_set(v_reuseFailAlloc_1284_, 1, v_k_1263_);
lean_ctor_set(v_reuseFailAlloc_1284_, 2, v_v_1264_);
lean_ctor_set(v_reuseFailAlloc_1284_, 3, v___y_1276_);
lean_ctor_set(v_reuseFailAlloc_1284_, 4, v___x_1281_);
v___x_1283_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
return v___x_1283_;
}
}
}
v___jp_1287_:
{
lean_object* v___x_1289_; lean_object* v___x_1291_; 
v___x_1289_ = lean_nat_add(v___x_1286_, v___y_1288_);
lean_dec(v___y_1288_);
lean_dec(v___x_1286_);
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 4, v_l_1265_);
lean_ctor_set(v___x_1239_, 3, v_l_1248_);
lean_ctor_set(v___x_1239_, 2, v_v_1247_);
lean_ctor_set(v___x_1239_, 1, v_k_1246_);
lean_ctor_set(v___x_1239_, 0, v___x_1289_);
v___x_1291_ = v___x_1239_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v___x_1289_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v_k_1246_);
lean_ctor_set(v_reuseFailAlloc_1295_, 2, v_v_1247_);
lean_ctor_set(v_reuseFailAlloc_1295_, 3, v_l_1248_);
lean_ctor_set(v_reuseFailAlloc_1295_, 4, v_l_1265_);
v___x_1291_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
lean_object* v___x_1292_; 
v___x_1292_ = lean_nat_add(v___x_1243_, v_size_1244_);
if (lean_obj_tag(v_r_1266_) == 0)
{
lean_object* v_size_1293_; 
v_size_1293_ = lean_ctor_get(v_r_1266_, 0);
lean_inc(v_size_1293_);
v___y_1276_ = v___x_1291_;
v___y_1277_ = v___x_1292_;
v___y_1278_ = v_size_1293_;
goto v___jp_1275_;
}
else
{
lean_object* v___x_1294_; 
v___x_1294_ = lean_unsigned_to_nat(0u);
v___y_1276_ = v___x_1291_;
v___y_1277_ = v___x_1292_;
v___y_1278_ = v___x_1294_;
goto v___jp_1275_;
}
}
}
}
}
else
{
lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1309_; 
lean_del_object(v___x_1239_);
v___x_1304_ = lean_nat_add(v___x_1243_, v_size_1245_);
lean_dec(v_size_1245_);
v___x_1305_ = lean_nat_add(v___x_1304_, v_size_1244_);
lean_dec(v___x_1304_);
v___x_1306_ = lean_nat_add(v___x_1243_, v_size_1244_);
v___x_1307_ = lean_nat_add(v___x_1306_, v_size_1262_);
lean_dec(v___x_1306_);
lean_inc_ref(v_r_1237_);
if (v_isShared_1260_ == 0)
{
lean_ctor_set(v___x_1259_, 4, v_r_1237_);
lean_ctor_set(v___x_1259_, 3, v_r_1249_);
lean_ctor_set(v___x_1259_, 2, v_v_1235_);
lean_ctor_set(v___x_1259_, 1, v_k_1234_);
lean_ctor_set(v___x_1259_, 0, v___x_1307_);
v___x_1309_ = v___x_1259_;
goto v_reusejp_1308_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1322_, 0, v___x_1307_);
lean_ctor_set(v_reuseFailAlloc_1322_, 1, v_k_1234_);
lean_ctor_set(v_reuseFailAlloc_1322_, 2, v_v_1235_);
lean_ctor_set(v_reuseFailAlloc_1322_, 3, v_r_1249_);
lean_ctor_set(v_reuseFailAlloc_1322_, 4, v_r_1237_);
v___x_1309_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1308_;
}
v_reusejp_1308_:
{
lean_object* v___x_1311_; uint8_t v_isShared_1312_; uint8_t v_isSharedCheck_1316_; 
v_isSharedCheck_1316_ = !lean_is_exclusive(v_r_1237_);
if (v_isSharedCheck_1316_ == 0)
{
lean_object* v_unused_1317_; lean_object* v_unused_1318_; lean_object* v_unused_1319_; lean_object* v_unused_1320_; lean_object* v_unused_1321_; 
v_unused_1317_ = lean_ctor_get(v_r_1237_, 4);
lean_dec(v_unused_1317_);
v_unused_1318_ = lean_ctor_get(v_r_1237_, 3);
lean_dec(v_unused_1318_);
v_unused_1319_ = lean_ctor_get(v_r_1237_, 2);
lean_dec(v_unused_1319_);
v_unused_1320_ = lean_ctor_get(v_r_1237_, 1);
lean_dec(v_unused_1320_);
v_unused_1321_ = lean_ctor_get(v_r_1237_, 0);
lean_dec(v_unused_1321_);
v___x_1311_ = v_r_1237_;
v_isShared_1312_ = v_isSharedCheck_1316_;
goto v_resetjp_1310_;
}
else
{
lean_dec(v_r_1237_);
v___x_1311_ = lean_box(0);
v_isShared_1312_ = v_isSharedCheck_1316_;
goto v_resetjp_1310_;
}
v_resetjp_1310_:
{
lean_object* v___x_1314_; 
if (v_isShared_1312_ == 0)
{
lean_ctor_set(v___x_1311_, 4, v___x_1309_);
lean_ctor_set(v___x_1311_, 3, v_l_1248_);
lean_ctor_set(v___x_1311_, 2, v_v_1247_);
lean_ctor_set(v___x_1311_, 1, v_k_1246_);
lean_ctor_set(v___x_1311_, 0, v___x_1305_);
v___x_1314_ = v___x_1311_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v___x_1305_);
lean_ctor_set(v_reuseFailAlloc_1315_, 1, v_k_1246_);
lean_ctor_set(v_reuseFailAlloc_1315_, 2, v_v_1247_);
lean_ctor_set(v_reuseFailAlloc_1315_, 3, v_l_1248_);
lean_ctor_set(v_reuseFailAlloc_1315_, 4, v___x_1309_);
v___x_1314_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
return v___x_1314_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_1329_; 
v_l_1329_ = lean_ctor_get(v_impl_1242_, 3);
if (lean_obj_tag(v_l_1329_) == 0)
{
lean_object* v_r_1330_; lean_object* v_k_1331_; lean_object* v_v_1332_; lean_object* v___x_1334_; uint8_t v_isShared_1335_; uint8_t v_isSharedCheck_1343_; 
lean_inc_ref(v_l_1329_);
v_r_1330_ = lean_ctor_get(v_impl_1242_, 4);
v_k_1331_ = lean_ctor_get(v_impl_1242_, 1);
v_v_1332_ = lean_ctor_get(v_impl_1242_, 2);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_impl_1242_);
if (v_isSharedCheck_1343_ == 0)
{
lean_object* v_unused_1344_; lean_object* v_unused_1345_; 
v_unused_1344_ = lean_ctor_get(v_impl_1242_, 3);
lean_dec(v_unused_1344_);
v_unused_1345_ = lean_ctor_get(v_impl_1242_, 0);
lean_dec(v_unused_1345_);
v___x_1334_ = v_impl_1242_;
v_isShared_1335_ = v_isSharedCheck_1343_;
goto v_resetjp_1333_;
}
else
{
lean_inc(v_r_1330_);
lean_inc(v_v_1332_);
lean_inc(v_k_1331_);
lean_dec(v_impl_1242_);
v___x_1334_ = lean_box(0);
v_isShared_1335_ = v_isSharedCheck_1343_;
goto v_resetjp_1333_;
}
v_resetjp_1333_:
{
lean_object* v___x_1336_; lean_object* v___x_1338_; 
v___x_1336_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_1330_);
if (v_isShared_1335_ == 0)
{
lean_ctor_set(v___x_1334_, 3, v_r_1330_);
lean_ctor_set(v___x_1334_, 2, v_v_1235_);
lean_ctor_set(v___x_1334_, 1, v_k_1234_);
lean_ctor_set(v___x_1334_, 0, v___x_1243_);
v___x_1338_ = v___x_1334_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v___x_1243_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v_k_1234_);
lean_ctor_set(v_reuseFailAlloc_1342_, 2, v_v_1235_);
lean_ctor_set(v_reuseFailAlloc_1342_, 3, v_r_1330_);
lean_ctor_set(v_reuseFailAlloc_1342_, 4, v_r_1330_);
v___x_1338_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
lean_object* v___x_1340_; 
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 4, v___x_1338_);
lean_ctor_set(v___x_1239_, 3, v_l_1329_);
lean_ctor_set(v___x_1239_, 2, v_v_1332_);
lean_ctor_set(v___x_1239_, 1, v_k_1331_);
lean_ctor_set(v___x_1239_, 0, v___x_1336_);
v___x_1340_ = v___x_1239_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v___x_1336_);
lean_ctor_set(v_reuseFailAlloc_1341_, 1, v_k_1331_);
lean_ctor_set(v_reuseFailAlloc_1341_, 2, v_v_1332_);
lean_ctor_set(v_reuseFailAlloc_1341_, 3, v_l_1329_);
lean_ctor_set(v_reuseFailAlloc_1341_, 4, v___x_1338_);
v___x_1340_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
return v___x_1340_;
}
}
}
}
else
{
lean_object* v_r_1346_; 
v_r_1346_ = lean_ctor_get(v_impl_1242_, 4);
lean_inc(v_r_1346_);
if (lean_obj_tag(v_r_1346_) == 0)
{
lean_object* v_k_1347_; lean_object* v_v_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1371_; 
lean_inc(v_l_1329_);
v_k_1347_ = lean_ctor_get(v_impl_1242_, 1);
v_v_1348_ = lean_ctor_get(v_impl_1242_, 2);
v_isSharedCheck_1371_ = !lean_is_exclusive(v_impl_1242_);
if (v_isSharedCheck_1371_ == 0)
{
lean_object* v_unused_1372_; lean_object* v_unused_1373_; lean_object* v_unused_1374_; 
v_unused_1372_ = lean_ctor_get(v_impl_1242_, 4);
lean_dec(v_unused_1372_);
v_unused_1373_ = lean_ctor_get(v_impl_1242_, 3);
lean_dec(v_unused_1373_);
v_unused_1374_ = lean_ctor_get(v_impl_1242_, 0);
lean_dec(v_unused_1374_);
v___x_1350_ = v_impl_1242_;
v_isShared_1351_ = v_isSharedCheck_1371_;
goto v_resetjp_1349_;
}
else
{
lean_inc(v_v_1348_);
lean_inc(v_k_1347_);
lean_dec(v_impl_1242_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1371_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v_k_1352_; lean_object* v_v_1353_; lean_object* v___x_1355_; uint8_t v_isShared_1356_; uint8_t v_isSharedCheck_1367_; 
v_k_1352_ = lean_ctor_get(v_r_1346_, 1);
v_v_1353_ = lean_ctor_get(v_r_1346_, 2);
v_isSharedCheck_1367_ = !lean_is_exclusive(v_r_1346_);
if (v_isSharedCheck_1367_ == 0)
{
lean_object* v_unused_1368_; lean_object* v_unused_1369_; lean_object* v_unused_1370_; 
v_unused_1368_ = lean_ctor_get(v_r_1346_, 4);
lean_dec(v_unused_1368_);
v_unused_1369_ = lean_ctor_get(v_r_1346_, 3);
lean_dec(v_unused_1369_);
v_unused_1370_ = lean_ctor_get(v_r_1346_, 0);
lean_dec(v_unused_1370_);
v___x_1355_ = v_r_1346_;
v_isShared_1356_ = v_isSharedCheck_1367_;
goto v_resetjp_1354_;
}
else
{
lean_inc(v_v_1353_);
lean_inc(v_k_1352_);
lean_dec(v_r_1346_);
v___x_1355_ = lean_box(0);
v_isShared_1356_ = v_isSharedCheck_1367_;
goto v_resetjp_1354_;
}
v_resetjp_1354_:
{
lean_object* v___x_1357_; lean_object* v___x_1359_; 
v___x_1357_ = lean_unsigned_to_nat(3u);
if (v_isShared_1356_ == 0)
{
lean_ctor_set(v___x_1355_, 4, v_l_1329_);
lean_ctor_set(v___x_1355_, 3, v_l_1329_);
lean_ctor_set(v___x_1355_, 2, v_v_1348_);
lean_ctor_set(v___x_1355_, 1, v_k_1347_);
lean_ctor_set(v___x_1355_, 0, v___x_1243_);
v___x_1359_ = v___x_1355_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1366_, 0, v___x_1243_);
lean_ctor_set(v_reuseFailAlloc_1366_, 1, v_k_1347_);
lean_ctor_set(v_reuseFailAlloc_1366_, 2, v_v_1348_);
lean_ctor_set(v_reuseFailAlloc_1366_, 3, v_l_1329_);
lean_ctor_set(v_reuseFailAlloc_1366_, 4, v_l_1329_);
v___x_1359_ = v_reuseFailAlloc_1366_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
lean_object* v___x_1361_; 
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 4, v_l_1329_);
lean_ctor_set(v___x_1350_, 2, v_v_1235_);
lean_ctor_set(v___x_1350_, 1, v_k_1234_);
lean_ctor_set(v___x_1350_, 0, v___x_1243_);
v___x_1361_ = v___x_1350_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v___x_1243_);
lean_ctor_set(v_reuseFailAlloc_1365_, 1, v_k_1234_);
lean_ctor_set(v_reuseFailAlloc_1365_, 2, v_v_1235_);
lean_ctor_set(v_reuseFailAlloc_1365_, 3, v_l_1329_);
lean_ctor_set(v_reuseFailAlloc_1365_, 4, v_l_1329_);
v___x_1361_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
lean_object* v___x_1363_; 
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 4, v___x_1361_);
lean_ctor_set(v___x_1239_, 3, v___x_1359_);
lean_ctor_set(v___x_1239_, 2, v_v_1353_);
lean_ctor_set(v___x_1239_, 1, v_k_1352_);
lean_ctor_set(v___x_1239_, 0, v___x_1357_);
v___x_1363_ = v___x_1239_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v___x_1357_);
lean_ctor_set(v_reuseFailAlloc_1364_, 1, v_k_1352_);
lean_ctor_set(v_reuseFailAlloc_1364_, 2, v_v_1353_);
lean_ctor_set(v_reuseFailAlloc_1364_, 3, v___x_1359_);
lean_ctor_set(v_reuseFailAlloc_1364_, 4, v___x_1361_);
v___x_1363_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
return v___x_1363_;
}
}
}
}
}
}
else
{
lean_object* v___x_1375_; lean_object* v___x_1377_; 
v___x_1375_ = lean_unsigned_to_nat(2u);
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 4, v_r_1346_);
lean_ctor_set(v___x_1239_, 3, v_impl_1242_);
lean_ctor_set(v___x_1239_, 0, v___x_1375_);
v___x_1377_ = v___x_1239_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v___x_1375_);
lean_ctor_set(v_reuseFailAlloc_1378_, 1, v_k_1234_);
lean_ctor_set(v_reuseFailAlloc_1378_, 2, v_v_1235_);
lean_ctor_set(v_reuseFailAlloc_1378_, 3, v_impl_1242_);
lean_ctor_set(v_reuseFailAlloc_1378_, 4, v_r_1346_);
v___x_1377_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
return v___x_1377_;
}
}
}
}
}
case 1:
{
lean_object* v___x_1380_; 
lean_dec(v_v_1235_);
lean_dec(v_k_1234_);
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 2, v_v_1231_);
lean_ctor_set(v___x_1239_, 1, v_k_1230_);
v___x_1380_ = v___x_1239_;
goto v_reusejp_1379_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v_size_1233_);
lean_ctor_set(v_reuseFailAlloc_1381_, 1, v_k_1230_);
lean_ctor_set(v_reuseFailAlloc_1381_, 2, v_v_1231_);
lean_ctor_set(v_reuseFailAlloc_1381_, 3, v_l_1236_);
lean_ctor_set(v_reuseFailAlloc_1381_, 4, v_r_1237_);
v___x_1380_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
return v___x_1380_;
}
}
default: 
{
lean_object* v_impl_1382_; lean_object* v___x_1383_; 
lean_dec(v_size_1233_);
v_impl_1382_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_k_1230_, v_v_1231_, v_r_1237_);
v___x_1383_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_1236_) == 0)
{
lean_object* v_size_1384_; lean_object* v_size_1385_; lean_object* v_k_1386_; lean_object* v_v_1387_; lean_object* v_l_1388_; lean_object* v_r_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; uint8_t v___x_1392_; 
v_size_1384_ = lean_ctor_get(v_l_1236_, 0);
v_size_1385_ = lean_ctor_get(v_impl_1382_, 0);
v_k_1386_ = lean_ctor_get(v_impl_1382_, 1);
v_v_1387_ = lean_ctor_get(v_impl_1382_, 2);
v_l_1388_ = lean_ctor_get(v_impl_1382_, 3);
lean_inc(v_l_1388_);
v_r_1389_ = lean_ctor_get(v_impl_1382_, 4);
v___x_1390_ = lean_unsigned_to_nat(3u);
v___x_1391_ = lean_nat_mul(v___x_1390_, v_size_1384_);
v___x_1392_ = lean_nat_dec_lt(v___x_1391_, v_size_1385_);
lean_dec(v___x_1391_);
if (v___x_1392_ == 0)
{
lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1396_; 
lean_dec(v_l_1388_);
v___x_1393_ = lean_nat_add(v___x_1383_, v_size_1384_);
v___x_1394_ = lean_nat_add(v___x_1393_, v_size_1385_);
lean_dec(v___x_1393_);
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 4, v_impl_1382_);
lean_ctor_set(v___x_1239_, 0, v___x_1394_);
v___x_1396_ = v___x_1239_;
goto v_reusejp_1395_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v___x_1394_);
lean_ctor_set(v_reuseFailAlloc_1397_, 1, v_k_1234_);
lean_ctor_set(v_reuseFailAlloc_1397_, 2, v_v_1235_);
lean_ctor_set(v_reuseFailAlloc_1397_, 3, v_l_1236_);
lean_ctor_set(v_reuseFailAlloc_1397_, 4, v_impl_1382_);
v___x_1396_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1395_;
}
v_reusejp_1395_:
{
return v___x_1396_;
}
}
else
{
lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1461_; 
lean_inc(v_r_1389_);
lean_inc(v_v_1387_);
lean_inc(v_k_1386_);
lean_inc(v_size_1385_);
v_isSharedCheck_1461_ = !lean_is_exclusive(v_impl_1382_);
if (v_isSharedCheck_1461_ == 0)
{
lean_object* v_unused_1462_; lean_object* v_unused_1463_; lean_object* v_unused_1464_; lean_object* v_unused_1465_; lean_object* v_unused_1466_; 
v_unused_1462_ = lean_ctor_get(v_impl_1382_, 4);
lean_dec(v_unused_1462_);
v_unused_1463_ = lean_ctor_get(v_impl_1382_, 3);
lean_dec(v_unused_1463_);
v_unused_1464_ = lean_ctor_get(v_impl_1382_, 2);
lean_dec(v_unused_1464_);
v_unused_1465_ = lean_ctor_get(v_impl_1382_, 1);
lean_dec(v_unused_1465_);
v_unused_1466_ = lean_ctor_get(v_impl_1382_, 0);
lean_dec(v_unused_1466_);
v___x_1399_ = v_impl_1382_;
v_isShared_1400_ = v_isSharedCheck_1461_;
goto v_resetjp_1398_;
}
else
{
lean_dec(v_impl_1382_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1461_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v_size_1401_; lean_object* v_k_1402_; lean_object* v_v_1403_; lean_object* v_l_1404_; lean_object* v_r_1405_; lean_object* v_size_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; uint8_t v___x_1409_; 
v_size_1401_ = lean_ctor_get(v_l_1388_, 0);
v_k_1402_ = lean_ctor_get(v_l_1388_, 1);
v_v_1403_ = lean_ctor_get(v_l_1388_, 2);
v_l_1404_ = lean_ctor_get(v_l_1388_, 3);
v_r_1405_ = lean_ctor_get(v_l_1388_, 4);
v_size_1406_ = lean_ctor_get(v_r_1389_, 0);
v___x_1407_ = lean_unsigned_to_nat(2u);
v___x_1408_ = lean_nat_mul(v___x_1407_, v_size_1406_);
v___x_1409_ = lean_nat_dec_lt(v_size_1401_, v___x_1408_);
lean_dec(v___x_1408_);
if (v___x_1409_ == 0)
{
lean_object* v___x_1411_; uint8_t v_isShared_1412_; uint8_t v_isSharedCheck_1437_; 
lean_inc(v_r_1405_);
lean_inc(v_l_1404_);
lean_inc(v_v_1403_);
lean_inc(v_k_1402_);
v_isSharedCheck_1437_ = !lean_is_exclusive(v_l_1388_);
if (v_isSharedCheck_1437_ == 0)
{
lean_object* v_unused_1438_; lean_object* v_unused_1439_; lean_object* v_unused_1440_; lean_object* v_unused_1441_; lean_object* v_unused_1442_; 
v_unused_1438_ = lean_ctor_get(v_l_1388_, 4);
lean_dec(v_unused_1438_);
v_unused_1439_ = lean_ctor_get(v_l_1388_, 3);
lean_dec(v_unused_1439_);
v_unused_1440_ = lean_ctor_get(v_l_1388_, 2);
lean_dec(v_unused_1440_);
v_unused_1441_ = lean_ctor_get(v_l_1388_, 1);
lean_dec(v_unused_1441_);
v_unused_1442_ = lean_ctor_get(v_l_1388_, 0);
lean_dec(v_unused_1442_);
v___x_1411_ = v_l_1388_;
v_isShared_1412_ = v_isSharedCheck_1437_;
goto v_resetjp_1410_;
}
else
{
lean_dec(v_l_1388_);
v___x_1411_ = lean_box(0);
v_isShared_1412_ = v_isSharedCheck_1437_;
goto v_resetjp_1410_;
}
v_resetjp_1410_:
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___y_1416_; lean_object* v___y_1417_; lean_object* v___y_1418_; lean_object* v___y_1427_; 
v___x_1413_ = lean_nat_add(v___x_1383_, v_size_1384_);
v___x_1414_ = lean_nat_add(v___x_1413_, v_size_1385_);
lean_dec(v_size_1385_);
if (lean_obj_tag(v_l_1404_) == 0)
{
lean_object* v_size_1435_; 
v_size_1435_ = lean_ctor_get(v_l_1404_, 0);
lean_inc(v_size_1435_);
v___y_1427_ = v_size_1435_;
goto v___jp_1426_;
}
else
{
lean_object* v___x_1436_; 
v___x_1436_ = lean_unsigned_to_nat(0u);
v___y_1427_ = v___x_1436_;
goto v___jp_1426_;
}
v___jp_1415_:
{
lean_object* v___x_1419_; lean_object* v___x_1421_; 
v___x_1419_ = lean_nat_add(v___y_1416_, v___y_1418_);
lean_dec(v___y_1418_);
lean_dec(v___y_1416_);
if (v_isShared_1412_ == 0)
{
lean_ctor_set(v___x_1411_, 4, v_r_1389_);
lean_ctor_set(v___x_1411_, 3, v_r_1405_);
lean_ctor_set(v___x_1411_, 2, v_v_1387_);
lean_ctor_set(v___x_1411_, 1, v_k_1386_);
lean_ctor_set(v___x_1411_, 0, v___x_1419_);
v___x_1421_ = v___x_1411_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v___x_1419_);
lean_ctor_set(v_reuseFailAlloc_1425_, 1, v_k_1386_);
lean_ctor_set(v_reuseFailAlloc_1425_, 2, v_v_1387_);
lean_ctor_set(v_reuseFailAlloc_1425_, 3, v_r_1405_);
lean_ctor_set(v_reuseFailAlloc_1425_, 4, v_r_1389_);
v___x_1421_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
lean_object* v___x_1423_; 
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 4, v___x_1421_);
lean_ctor_set(v___x_1399_, 3, v___y_1417_);
lean_ctor_set(v___x_1399_, 2, v_v_1403_);
lean_ctor_set(v___x_1399_, 1, v_k_1402_);
lean_ctor_set(v___x_1399_, 0, v___x_1414_);
v___x_1423_ = v___x_1399_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v___x_1414_);
lean_ctor_set(v_reuseFailAlloc_1424_, 1, v_k_1402_);
lean_ctor_set(v_reuseFailAlloc_1424_, 2, v_v_1403_);
lean_ctor_set(v_reuseFailAlloc_1424_, 3, v___y_1417_);
lean_ctor_set(v_reuseFailAlloc_1424_, 4, v___x_1421_);
v___x_1423_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
return v___x_1423_;
}
}
}
v___jp_1426_:
{
lean_object* v___x_1428_; lean_object* v___x_1430_; 
v___x_1428_ = lean_nat_add(v___x_1413_, v___y_1427_);
lean_dec(v___y_1427_);
lean_dec(v___x_1413_);
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 4, v_l_1404_);
lean_ctor_set(v___x_1239_, 0, v___x_1428_);
v___x_1430_ = v___x_1239_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1428_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v_k_1234_);
lean_ctor_set(v_reuseFailAlloc_1434_, 2, v_v_1235_);
lean_ctor_set(v_reuseFailAlloc_1434_, 3, v_l_1236_);
lean_ctor_set(v_reuseFailAlloc_1434_, 4, v_l_1404_);
v___x_1430_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
lean_object* v___x_1431_; 
v___x_1431_ = lean_nat_add(v___x_1383_, v_size_1406_);
if (lean_obj_tag(v_r_1405_) == 0)
{
lean_object* v_size_1432_; 
v_size_1432_ = lean_ctor_get(v_r_1405_, 0);
lean_inc(v_size_1432_);
v___y_1416_ = v___x_1431_;
v___y_1417_ = v___x_1430_;
v___y_1418_ = v_size_1432_;
goto v___jp_1415_;
}
else
{
lean_object* v___x_1433_; 
v___x_1433_ = lean_unsigned_to_nat(0u);
v___y_1416_ = v___x_1431_;
v___y_1417_ = v___x_1430_;
v___y_1418_ = v___x_1433_;
goto v___jp_1415_;
}
}
}
}
}
else
{
lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1447_; 
lean_del_object(v___x_1239_);
v___x_1443_ = lean_nat_add(v___x_1383_, v_size_1384_);
v___x_1444_ = lean_nat_add(v___x_1443_, v_size_1385_);
lean_dec(v_size_1385_);
v___x_1445_ = lean_nat_add(v___x_1443_, v_size_1401_);
lean_dec(v___x_1443_);
lean_inc_ref(v_l_1236_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 4, v_l_1388_);
lean_ctor_set(v___x_1399_, 3, v_l_1236_);
lean_ctor_set(v___x_1399_, 2, v_v_1235_);
lean_ctor_set(v___x_1399_, 1, v_k_1234_);
lean_ctor_set(v___x_1399_, 0, v___x_1445_);
v___x_1447_ = v___x_1399_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v___x_1445_);
lean_ctor_set(v_reuseFailAlloc_1460_, 1, v_k_1234_);
lean_ctor_set(v_reuseFailAlloc_1460_, 2, v_v_1235_);
lean_ctor_set(v_reuseFailAlloc_1460_, 3, v_l_1236_);
lean_ctor_set(v_reuseFailAlloc_1460_, 4, v_l_1388_);
v___x_1447_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
lean_object* v___x_1449_; uint8_t v_isShared_1450_; uint8_t v_isSharedCheck_1454_; 
v_isSharedCheck_1454_ = !lean_is_exclusive(v_l_1236_);
if (v_isSharedCheck_1454_ == 0)
{
lean_object* v_unused_1455_; lean_object* v_unused_1456_; lean_object* v_unused_1457_; lean_object* v_unused_1458_; lean_object* v_unused_1459_; 
v_unused_1455_ = lean_ctor_get(v_l_1236_, 4);
lean_dec(v_unused_1455_);
v_unused_1456_ = lean_ctor_get(v_l_1236_, 3);
lean_dec(v_unused_1456_);
v_unused_1457_ = lean_ctor_get(v_l_1236_, 2);
lean_dec(v_unused_1457_);
v_unused_1458_ = lean_ctor_get(v_l_1236_, 1);
lean_dec(v_unused_1458_);
v_unused_1459_ = lean_ctor_get(v_l_1236_, 0);
lean_dec(v_unused_1459_);
v___x_1449_ = v_l_1236_;
v_isShared_1450_ = v_isSharedCheck_1454_;
goto v_resetjp_1448_;
}
else
{
lean_dec(v_l_1236_);
v___x_1449_ = lean_box(0);
v_isShared_1450_ = v_isSharedCheck_1454_;
goto v_resetjp_1448_;
}
v_resetjp_1448_:
{
lean_object* v___x_1452_; 
if (v_isShared_1450_ == 0)
{
lean_ctor_set(v___x_1449_, 4, v_r_1389_);
lean_ctor_set(v___x_1449_, 3, v___x_1447_);
lean_ctor_set(v___x_1449_, 2, v_v_1387_);
lean_ctor_set(v___x_1449_, 1, v_k_1386_);
lean_ctor_set(v___x_1449_, 0, v___x_1444_);
v___x_1452_ = v___x_1449_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1453_; 
v_reuseFailAlloc_1453_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1453_, 0, v___x_1444_);
lean_ctor_set(v_reuseFailAlloc_1453_, 1, v_k_1386_);
lean_ctor_set(v_reuseFailAlloc_1453_, 2, v_v_1387_);
lean_ctor_set(v_reuseFailAlloc_1453_, 3, v___x_1447_);
lean_ctor_set(v_reuseFailAlloc_1453_, 4, v_r_1389_);
v___x_1452_ = v_reuseFailAlloc_1453_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
return v___x_1452_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_1467_; 
v_l_1467_ = lean_ctor_get(v_impl_1382_, 3);
lean_inc(v_l_1467_);
if (lean_obj_tag(v_l_1467_) == 0)
{
lean_object* v_r_1468_; lean_object* v_k_1469_; lean_object* v_v_1470_; lean_object* v___x_1472_; uint8_t v_isShared_1473_; uint8_t v_isSharedCheck_1493_; 
v_r_1468_ = lean_ctor_get(v_impl_1382_, 4);
v_k_1469_ = lean_ctor_get(v_impl_1382_, 1);
v_v_1470_ = lean_ctor_get(v_impl_1382_, 2);
v_isSharedCheck_1493_ = !lean_is_exclusive(v_impl_1382_);
if (v_isSharedCheck_1493_ == 0)
{
lean_object* v_unused_1494_; lean_object* v_unused_1495_; 
v_unused_1494_ = lean_ctor_get(v_impl_1382_, 3);
lean_dec(v_unused_1494_);
v_unused_1495_ = lean_ctor_get(v_impl_1382_, 0);
lean_dec(v_unused_1495_);
v___x_1472_ = v_impl_1382_;
v_isShared_1473_ = v_isSharedCheck_1493_;
goto v_resetjp_1471_;
}
else
{
lean_inc(v_r_1468_);
lean_inc(v_v_1470_);
lean_inc(v_k_1469_);
lean_dec(v_impl_1382_);
v___x_1472_ = lean_box(0);
v_isShared_1473_ = v_isSharedCheck_1493_;
goto v_resetjp_1471_;
}
v_resetjp_1471_:
{
lean_object* v_k_1474_; lean_object* v_v_1475_; lean_object* v___x_1477_; uint8_t v_isShared_1478_; uint8_t v_isSharedCheck_1489_; 
v_k_1474_ = lean_ctor_get(v_l_1467_, 1);
v_v_1475_ = lean_ctor_get(v_l_1467_, 2);
v_isSharedCheck_1489_ = !lean_is_exclusive(v_l_1467_);
if (v_isSharedCheck_1489_ == 0)
{
lean_object* v_unused_1490_; lean_object* v_unused_1491_; lean_object* v_unused_1492_; 
v_unused_1490_ = lean_ctor_get(v_l_1467_, 4);
lean_dec(v_unused_1490_);
v_unused_1491_ = lean_ctor_get(v_l_1467_, 3);
lean_dec(v_unused_1491_);
v_unused_1492_ = lean_ctor_get(v_l_1467_, 0);
lean_dec(v_unused_1492_);
v___x_1477_ = v_l_1467_;
v_isShared_1478_ = v_isSharedCheck_1489_;
goto v_resetjp_1476_;
}
else
{
lean_inc(v_v_1475_);
lean_inc(v_k_1474_);
lean_dec(v_l_1467_);
v___x_1477_ = lean_box(0);
v_isShared_1478_ = v_isSharedCheck_1489_;
goto v_resetjp_1476_;
}
v_resetjp_1476_:
{
lean_object* v___x_1479_; lean_object* v___x_1481_; 
v___x_1479_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1468_, 2);
if (v_isShared_1478_ == 0)
{
lean_ctor_set(v___x_1477_, 4, v_r_1468_);
lean_ctor_set(v___x_1477_, 3, v_r_1468_);
lean_ctor_set(v___x_1477_, 2, v_v_1235_);
lean_ctor_set(v___x_1477_, 1, v_k_1234_);
lean_ctor_set(v___x_1477_, 0, v___x_1383_);
v___x_1481_ = v___x_1477_;
goto v_reusejp_1480_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v___x_1383_);
lean_ctor_set(v_reuseFailAlloc_1488_, 1, v_k_1234_);
lean_ctor_set(v_reuseFailAlloc_1488_, 2, v_v_1235_);
lean_ctor_set(v_reuseFailAlloc_1488_, 3, v_r_1468_);
lean_ctor_set(v_reuseFailAlloc_1488_, 4, v_r_1468_);
v___x_1481_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1480_;
}
v_reusejp_1480_:
{
lean_object* v___x_1483_; 
lean_inc(v_r_1468_);
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 3, v_r_1468_);
lean_ctor_set(v___x_1472_, 0, v___x_1383_);
v___x_1483_ = v___x_1472_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v___x_1383_);
lean_ctor_set(v_reuseFailAlloc_1487_, 1, v_k_1469_);
lean_ctor_set(v_reuseFailAlloc_1487_, 2, v_v_1470_);
lean_ctor_set(v_reuseFailAlloc_1487_, 3, v_r_1468_);
lean_ctor_set(v_reuseFailAlloc_1487_, 4, v_r_1468_);
v___x_1483_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1482_;
}
v_reusejp_1482_:
{
lean_object* v___x_1485_; 
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 4, v___x_1483_);
lean_ctor_set(v___x_1239_, 3, v___x_1481_);
lean_ctor_set(v___x_1239_, 2, v_v_1475_);
lean_ctor_set(v___x_1239_, 1, v_k_1474_);
lean_ctor_set(v___x_1239_, 0, v___x_1479_);
v___x_1485_ = v___x_1239_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v___x_1479_);
lean_ctor_set(v_reuseFailAlloc_1486_, 1, v_k_1474_);
lean_ctor_set(v_reuseFailAlloc_1486_, 2, v_v_1475_);
lean_ctor_set(v_reuseFailAlloc_1486_, 3, v___x_1481_);
lean_ctor_set(v_reuseFailAlloc_1486_, 4, v___x_1483_);
v___x_1485_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
return v___x_1485_;
}
}
}
}
}
}
else
{
lean_object* v_r_1496_; 
v_r_1496_ = lean_ctor_get(v_impl_1382_, 4);
lean_inc(v_r_1496_);
if (lean_obj_tag(v_r_1496_) == 0)
{
lean_object* v_k_1497_; lean_object* v_v_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1509_; 
v_k_1497_ = lean_ctor_get(v_impl_1382_, 1);
v_v_1498_ = lean_ctor_get(v_impl_1382_, 2);
v_isSharedCheck_1509_ = !lean_is_exclusive(v_impl_1382_);
if (v_isSharedCheck_1509_ == 0)
{
lean_object* v_unused_1510_; lean_object* v_unused_1511_; lean_object* v_unused_1512_; 
v_unused_1510_ = lean_ctor_get(v_impl_1382_, 4);
lean_dec(v_unused_1510_);
v_unused_1511_ = lean_ctor_get(v_impl_1382_, 3);
lean_dec(v_unused_1511_);
v_unused_1512_ = lean_ctor_get(v_impl_1382_, 0);
lean_dec(v_unused_1512_);
v___x_1500_ = v_impl_1382_;
v_isShared_1501_ = v_isSharedCheck_1509_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_v_1498_);
lean_inc(v_k_1497_);
lean_dec(v_impl_1382_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1509_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1502_; lean_object* v___x_1504_; 
v___x_1502_ = lean_unsigned_to_nat(3u);
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 4, v_l_1467_);
lean_ctor_set(v___x_1500_, 2, v_v_1235_);
lean_ctor_set(v___x_1500_, 1, v_k_1234_);
lean_ctor_set(v___x_1500_, 0, v___x_1383_);
v___x_1504_ = v___x_1500_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1508_; 
v_reuseFailAlloc_1508_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1508_, 0, v___x_1383_);
lean_ctor_set(v_reuseFailAlloc_1508_, 1, v_k_1234_);
lean_ctor_set(v_reuseFailAlloc_1508_, 2, v_v_1235_);
lean_ctor_set(v_reuseFailAlloc_1508_, 3, v_l_1467_);
lean_ctor_set(v_reuseFailAlloc_1508_, 4, v_l_1467_);
v___x_1504_ = v_reuseFailAlloc_1508_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
lean_object* v___x_1506_; 
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 4, v_r_1496_);
lean_ctor_set(v___x_1239_, 3, v___x_1504_);
lean_ctor_set(v___x_1239_, 2, v_v_1498_);
lean_ctor_set(v___x_1239_, 1, v_k_1497_);
lean_ctor_set(v___x_1239_, 0, v___x_1502_);
v___x_1506_ = v___x_1239_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1507_; 
v_reuseFailAlloc_1507_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1507_, 0, v___x_1502_);
lean_ctor_set(v_reuseFailAlloc_1507_, 1, v_k_1497_);
lean_ctor_set(v_reuseFailAlloc_1507_, 2, v_v_1498_);
lean_ctor_set(v_reuseFailAlloc_1507_, 3, v___x_1504_);
lean_ctor_set(v_reuseFailAlloc_1507_, 4, v_r_1496_);
v___x_1506_ = v_reuseFailAlloc_1507_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
return v___x_1506_;
}
}
}
}
else
{
lean_object* v___x_1513_; lean_object* v___x_1515_; 
v___x_1513_ = lean_unsigned_to_nat(2u);
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 4, v_impl_1382_);
lean_ctor_set(v___x_1239_, 3, v_r_1496_);
lean_ctor_set(v___x_1239_, 0, v___x_1513_);
v___x_1515_ = v___x_1239_;
goto v_reusejp_1514_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v___x_1513_);
lean_ctor_set(v_reuseFailAlloc_1516_, 1, v_k_1234_);
lean_ctor_set(v_reuseFailAlloc_1516_, 2, v_v_1235_);
lean_ctor_set(v_reuseFailAlloc_1516_, 3, v_r_1496_);
lean_ctor_set(v_reuseFailAlloc_1516_, 4, v_impl_1382_);
v___x_1515_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1514_;
}
v_reusejp_1514_:
{
return v___x_1515_;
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
lean_object* v___x_1518_; lean_object* v___x_1519_; 
v___x_1518_ = lean_unsigned_to_nat(1u);
v___x_1519_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1519_, 0, v___x_1518_);
lean_ctor_set(v___x_1519_, 1, v_k_1230_);
lean_ctor_set(v___x_1519_, 2, v_v_1231_);
lean_ctor_set(v___x_1519_, 3, v_t_1232_);
lean_ctor_set(v___x_1519_, 4, v_t_1232_);
return v___x_1519_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_insert(lean_object* v_s_1520_, lean_object* v_mvarId_1521_){
_start:
{
uint8_t v___x_1522_; 
v___x_1522_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(v_mvarId_1521_, v_s_1520_);
if (v___x_1522_ == 0)
{
lean_object* v___x_1523_; lean_object* v___x_1524_; 
v___x_1523_ = lean_box(0);
v___x_1524_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_mvarId_1521_, v___x_1523_, v_s_1520_);
return v___x_1524_;
}
else
{
lean_dec(v_mvarId_1521_);
return v_s_1520_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0(lean_object* v_00_u03b2_1525_, lean_object* v_k_1526_, lean_object* v_t_1527_){
_start:
{
uint8_t v___x_1528_; 
v___x_1528_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(v_k_1526_, v_t_1527_);
return v___x_1528_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___boxed(lean_object* v_00_u03b2_1529_, lean_object* v_k_1530_, lean_object* v_t_1531_){
_start:
{
uint8_t v_res_1532_; lean_object* v_r_1533_; 
v_res_1532_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0(v_00_u03b2_1529_, v_k_1530_, v_t_1531_);
lean_dec(v_t_1531_);
lean_dec(v_k_1530_);
v_r_1533_ = lean_box(v_res_1532_);
return v_r_1533_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1(lean_object* v_00_u03b2_1534_, lean_object* v_k_1535_, lean_object* v_v_1536_, lean_object* v_t_1537_, lean_object* v_hl_1538_){
_start:
{
lean_object* v___x_1539_; 
v___x_1539_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_k_1535_, v_v_1536_, v_t_1537_);
return v___x_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofList(lean_object* v_l_1540_){
_start:
{
lean_object* v___f_1541_; lean_object* v___x_1542_; 
v___f_1541_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1542_ = l_Std_TreeSet_ofList___redArg(v_l_1540_, v___f_1541_);
return v___x_1542_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofList___boxed(lean_object* v_l_1543_){
_start:
{
lean_object* v_res_1544_; 
v_res_1544_ = l_Lean_MVarIdSet_ofList(v_l_1543_);
lean_dec(v_l_1543_);
return v_res_1544_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofArray(lean_object* v_l_1545_){
_start:
{
lean_object* v___f_1546_; lean_object* v___x_1547_; 
v___f_1546_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1547_ = l_Std_TreeSet_ofArray___redArg(v_l_1545_, v___f_1546_);
return v___x_1547_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofArray___boxed(lean_object* v_l_1548_){
_start:
{
lean_object* v_res_1549_; 
v_res_1549_ = l_Lean_MVarIdSet_ofArray(v_l_1548_);
lean_dec_ref(v_l_1548_);
return v_res_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1___redArg(lean_object* v_inst_1550_, lean_object* v_m_1551_, lean_object* v_init_1552_, lean_object* v_f_1553_){
_start:
{
lean_object* v_toApplicative_1554_; lean_object* v_toBind_1555_; lean_object* v_toPure_1556_; lean_object* v___f_1557_; lean_object* v___x_1558_; lean_object* v___f_1559_; lean_object* v___x_1560_; 
v_toApplicative_1554_ = lean_ctor_get(v_inst_1550_, 0);
v_toBind_1555_ = lean_ctor_get(v_inst_1550_, 1);
lean_inc(v_toBind_1555_);
v_toPure_1556_ = lean_ctor_get(v_toApplicative_1554_, 1);
lean_inc(v_toPure_1556_);
v___f_1557_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1557_, 0, v_f_1553_);
v___x_1558_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1550_, v___f_1557_, v_init_1552_, v_m_1551_);
v___f_1559_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1559_, 0, v_toPure_1556_);
v___x_1560_ = lean_apply_4(v_toBind_1555_, lean_box(0), lean_box(0), v___x_1558_, v___f_1559_);
return v___x_1560_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1(lean_object* v_m_1561_, lean_object* v_inst_1562_, lean_object* v_00_u03b2_1563_, lean_object* v_m_1564_, lean_object* v_init_1565_, lean_object* v_f_1566_){
_start:
{
lean_object* v_toApplicative_1567_; lean_object* v_toBind_1568_; lean_object* v_toPure_1569_; lean_object* v___f_1570_; lean_object* v___x_1571_; lean_object* v___f_1572_; lean_object* v___x_1573_; 
v_toApplicative_1567_ = lean_ctor_get(v_inst_1562_, 0);
v_toBind_1568_ = lean_ctor_get(v_inst_1562_, 1);
lean_inc(v_toBind_1568_);
v_toPure_1569_ = lean_ctor_get(v_toApplicative_1567_, 1);
lean_inc(v_toPure_1569_);
v___f_1570_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1570_, 0, v_f_1566_);
v___x_1571_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1562_, v___f_1570_, v_init_1565_, v_m_1564_);
v___f_1572_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1572_, 0, v_toPure_1569_);
v___x_1573_ = lean_apply_4(v_toBind_1568_, lean_box(0), lean_box(0), v___x_1571_, v___f_1572_);
return v___x_1573_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___redArg(lean_object* v_inst_1574_){
_start:
{
lean_object* v___x_1575_; 
v___x_1575_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1575_, 0, lean_box(0));
lean_closure_set(v___x_1575_, 1, v_inst_1574_);
return v___x_1575_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad(lean_object* v_m_1576_, lean_object* v_inst_1577_){
_start:
{
lean_object* v___x_1578_; 
v___x_1578_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1578_, 0, lean_box(0));
lean_closure_set(v___x_1578_, 1, v_inst_1577_);
return v___x_1578_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdMap_insert___redArg(lean_object* v_s_1579_, lean_object* v_mvarId_1580_, lean_object* v_a_1581_){
_start:
{
lean_object* v___x_1582_; 
v___x_1582_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_mvarId_1580_, v_a_1581_, v_s_1579_);
return v___x_1582_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdMap_insert(lean_object* v_00_u03b1_1583_, lean_object* v_s_1584_, lean_object* v_mvarId_1585_, lean_object* v_a_1586_){
_start:
{
lean_object* v___x_1587_; 
v___x_1587_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_mvarId_1585_, v_a_1586_, v_s_1584_);
return v___x_1587_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg(){
_start:
{
lean_object* v___x_1589_; 
v___x_1589_ = lean_box(1);
return v___x_1589_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg___boxed(lean_object* v___dummy_1590_){
_start:
{
lean_object* v_res_1591_; 
v_res_1591_ = l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg();
return v_res_1591_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1(lean_object* v_00_u03b1_1592_){
_start:
{
lean_object* v___x_1593_; 
v___x_1593_ = lean_box(1);
return v___x_1593_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___redArg(){
_start:
{
lean_object* v___x_1595_; 
v___x_1595_ = lean_box(1);
return v___x_1595_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___redArg___boxed(lean_object* v___dummy_1596_){
_start:
{
lean_object* v_res_1597_; 
v_res_1597_ = l_Lean_instEmptyCollectionMVarIdMap___redArg();
return v_res_1597_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap(lean_object* v_00_u03b1_1598_){
_start:
{
lean_object* v___x_1599_; 
v___x_1599_ = lean_box(1);
return v___x_1599_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0(lean_object* v_f_1600_, lean_object* v_a_1601_, lean_object* v_b_1602_, lean_object* v_c_1603_){
_start:
{
lean_object* v___x_1604_; lean_object* v___x_1605_; 
v___x_1604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1604_, 0, v_a_1601_);
lean_ctor_set(v___x_1604_, 1, v_b_1602_);
v___x_1605_ = lean_apply_2(v_f_1600_, v___x_1604_, v_c_1603_);
return v___x_1605_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg(lean_object* v_inst_1606_, lean_object* v_m_1607_, lean_object* v_init_1608_, lean_object* v_f_1609_){
_start:
{
lean_object* v_toApplicative_1610_; lean_object* v_toBind_1611_; lean_object* v_toPure_1612_; lean_object* v___f_1613_; lean_object* v___x_1614_; lean_object* v___f_1615_; lean_object* v___x_1616_; 
v_toApplicative_1610_ = lean_ctor_get(v_inst_1606_, 0);
v_toBind_1611_ = lean_ctor_get(v_inst_1606_, 1);
lean_inc(v_toBind_1611_);
v_toPure_1612_ = lean_ctor_get(v_toApplicative_1610_, 1);
lean_inc(v_toPure_1612_);
v___f_1613_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1613_, 0, v_f_1609_);
v___x_1614_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1606_, v___f_1613_, v_init_1608_, v_m_1607_);
v___f_1615_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1615_, 0, v_toPure_1612_);
v___x_1616_ = lean_apply_4(v_toBind_1611_, lean_box(0), lean_box(0), v___x_1614_, v___f_1615_);
return v___x_1616_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1(lean_object* v_m_1617_, lean_object* v_00_u03b1_1618_, lean_object* v_inst_1619_, lean_object* v_00_u03b2_1620_, lean_object* v_m_1621_, lean_object* v_init_1622_, lean_object* v_f_1623_){
_start:
{
lean_object* v_toApplicative_1624_; lean_object* v_toBind_1625_; lean_object* v_toPure_1626_; lean_object* v___f_1627_; lean_object* v___x_1628_; lean_object* v___f_1629_; lean_object* v___x_1630_; 
v_toApplicative_1624_ = lean_ctor_get(v_inst_1619_, 0);
v_toBind_1625_ = lean_ctor_get(v_inst_1619_, 1);
lean_inc(v_toBind_1625_);
v_toPure_1626_ = lean_ctor_get(v_toApplicative_1624_, 1);
lean_inc(v_toPure_1626_);
v___f_1627_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1627_, 0, v_f_1623_);
v___x_1628_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1619_, v___f_1627_, v_init_1622_, v_m_1621_);
v___f_1629_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1629_, 0, v_toPure_1626_);
v___x_1630_ = lean_apply_4(v_toBind_1625_, lean_box(0), lean_box(0), v___x_1628_, v___f_1629_);
return v___x_1630_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___redArg(lean_object* v_inst_1631_){
_start:
{
lean_object* v___x_1632_; 
v___x_1632_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_1632_, 0, lean_box(0));
lean_closure_set(v___x_1632_, 1, lean_box(0));
lean_closure_set(v___x_1632_, 2, v_inst_1631_);
return v___x_1632_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad(lean_object* v_m_1633_, lean_object* v_00_u03b1_1634_, lean_object* v_inst_1635_){
_start:
{
lean_object* v___x_1636_; 
v___x_1636_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_1636_, 0, lean_box(0));
lean_closure_set(v___x_1636_, 1, lean_box(0));
lean_closure_set(v___x_1636_, 2, v_inst_1635_);
return v___x_1636_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap___redArg(){
_start:
{
lean_object* v___x_1638_; 
v___x_1638_ = lean_box(1);
return v___x_1638_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap___redArg___boxed(lean_object* v___dummy_1639_){
_start:
{
lean_object* v_res_1640_; 
v_res_1640_ = l_Lean_instInhabitedMVarIdMap___redArg();
return v_res_1640_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap(lean_object* v_00_u03b1_1641_){
_start:
{
lean_object* v___x_1642_; 
v___x_1642_ = lean_box(1);
return v___x_1642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorIdx___impl(lean_object* v_x_1643_){
_start:
{
lean_object* v___x_1644_; 
v___x_1644_ = lean_obj_tag_nat(v_x_1643_);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorIdx___impl___boxed(lean_object* v_x_1645_){
_start:
{
lean_object* v_res_1646_; 
v_res_1646_ = l_Lean_Expr_ctorIdx___impl(v_x_1645_);
lean_dec_ref(v_x_1645_);
return v_res_1646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim___redArg(lean_object* v_t_1647_, lean_object* v_k_1648_){
_start:
{
switch(lean_obj_tag(v_t_1647_))
{
case 4:
{
lean_object* v_declName_1649_; lean_object* v_us_1650_; lean_object* v___x_1651_; 
v_declName_1649_ = lean_ctor_get(v_t_1647_, 0);
lean_inc(v_declName_1649_);
v_us_1650_ = lean_ctor_get(v_t_1647_, 1);
lean_inc(v_us_1650_);
lean_dec_ref_known(v_t_1647_, 2);
v___x_1651_ = lean_apply_2(v_k_1648_, v_declName_1649_, v_us_1650_);
return v___x_1651_;
}
case 5:
{
lean_object* v_fn_1652_; lean_object* v_arg_1653_; lean_object* v___x_1654_; 
v_fn_1652_ = lean_ctor_get(v_t_1647_, 0);
lean_inc_ref(v_fn_1652_);
v_arg_1653_ = lean_ctor_get(v_t_1647_, 1);
lean_inc_ref(v_arg_1653_);
lean_dec_ref_known(v_t_1647_, 2);
v___x_1654_ = lean_apply_2(v_k_1648_, v_fn_1652_, v_arg_1653_);
return v___x_1654_;
}
case 6:
{
lean_object* v_binderName_1655_; lean_object* v_binderType_1656_; lean_object* v_body_1657_; uint8_t v_binderInfo_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; 
v_binderName_1655_ = lean_ctor_get(v_t_1647_, 0);
lean_inc(v_binderName_1655_);
v_binderType_1656_ = lean_ctor_get(v_t_1647_, 1);
lean_inc_ref(v_binderType_1656_);
v_body_1657_ = lean_ctor_get(v_t_1647_, 2);
lean_inc_ref(v_body_1657_);
v_binderInfo_1658_ = lean_ctor_get_uint8(v_t_1647_, sizeof(void*)*3);
lean_dec_ref_known(v_t_1647_, 3);
v___x_1659_ = lean_box(v_binderInfo_1658_);
v___x_1660_ = lean_apply_4(v_k_1648_, v_binderName_1655_, v_binderType_1656_, v_body_1657_, v___x_1659_);
return v___x_1660_;
}
case 7:
{
lean_object* v_binderName_1661_; lean_object* v_binderType_1662_; lean_object* v_body_1663_; uint8_t v_binderInfo_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; 
v_binderName_1661_ = lean_ctor_get(v_t_1647_, 0);
lean_inc(v_binderName_1661_);
v_binderType_1662_ = lean_ctor_get(v_t_1647_, 1);
lean_inc_ref(v_binderType_1662_);
v_body_1663_ = lean_ctor_get(v_t_1647_, 2);
lean_inc_ref(v_body_1663_);
v_binderInfo_1664_ = lean_ctor_get_uint8(v_t_1647_, sizeof(void*)*3);
lean_dec_ref_known(v_t_1647_, 3);
v___x_1665_ = lean_box(v_binderInfo_1664_);
v___x_1666_ = lean_apply_4(v_k_1648_, v_binderName_1661_, v_binderType_1662_, v_body_1663_, v___x_1665_);
return v___x_1666_;
}
case 8:
{
lean_object* v_declName_1667_; lean_object* v_type_1668_; lean_object* v_value_1669_; lean_object* v_body_1670_; uint8_t v_nondep_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; 
v_declName_1667_ = lean_ctor_get(v_t_1647_, 0);
lean_inc(v_declName_1667_);
v_type_1668_ = lean_ctor_get(v_t_1647_, 1);
lean_inc_ref(v_type_1668_);
v_value_1669_ = lean_ctor_get(v_t_1647_, 2);
lean_inc_ref(v_value_1669_);
v_body_1670_ = lean_ctor_get(v_t_1647_, 3);
lean_inc_ref(v_body_1670_);
v_nondep_1671_ = lean_ctor_get_uint8(v_t_1647_, sizeof(void*)*4);
lean_dec_ref_known(v_t_1647_, 4);
v___x_1672_ = lean_box(v_nondep_1671_);
v___x_1673_ = lean_apply_5(v_k_1648_, v_declName_1667_, v_type_1668_, v_value_1669_, v_body_1670_, v___x_1672_);
return v___x_1673_;
}
case 9:
{
lean_object* v_a_1674_; lean_object* v___x_1675_; 
v_a_1674_ = lean_ctor_get(v_t_1647_, 0);
lean_inc_ref(v_a_1674_);
lean_dec_ref_known(v_t_1647_, 1);
v___x_1675_ = lean_apply_1(v_k_1648_, v_a_1674_);
return v___x_1675_;
}
case 10:
{
lean_object* v_data_1676_; lean_object* v_expr_1677_; lean_object* v___x_1678_; 
v_data_1676_ = lean_ctor_get(v_t_1647_, 0);
lean_inc(v_data_1676_);
v_expr_1677_ = lean_ctor_get(v_t_1647_, 1);
lean_inc_ref(v_expr_1677_);
lean_dec_ref_known(v_t_1647_, 2);
v___x_1678_ = lean_apply_2(v_k_1648_, v_data_1676_, v_expr_1677_);
return v___x_1678_;
}
case 11:
{
lean_object* v_typeName_1679_; lean_object* v_idx_1680_; lean_object* v_struct_1681_; lean_object* v___x_1682_; 
v_typeName_1679_ = lean_ctor_get(v_t_1647_, 0);
lean_inc(v_typeName_1679_);
v_idx_1680_ = lean_ctor_get(v_t_1647_, 1);
lean_inc(v_idx_1680_);
v_struct_1681_ = lean_ctor_get(v_t_1647_, 2);
lean_inc_ref(v_struct_1681_);
lean_dec_ref_known(v_t_1647_, 3);
v___x_1682_ = lean_apply_3(v_k_1648_, v_typeName_1679_, v_idx_1680_, v_struct_1681_);
return v___x_1682_;
}
default: 
{
lean_object* v_deBruijnIndex_1683_; lean_object* v___x_1684_; 
v_deBruijnIndex_1683_ = lean_ctor_get(v_t_1647_, 0);
lean_inc(v_deBruijnIndex_1683_);
lean_dec_ref(v_t_1647_);
v___x_1684_ = lean_apply_1(v_k_1648_, v_deBruijnIndex_1683_);
return v___x_1684_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim(lean_object* v_motive_1685_, lean_object* v_ctorIdx_1686_, lean_object* v_t_1687_, lean_object* v_h_1688_, lean_object* v_k_1689_){
_start:
{
lean_object* v___x_1690_; 
v___x_1690_ = l_Lean_Expr_ctorElim___redArg(v_t_1687_, v_k_1689_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim___boxed(lean_object* v_motive_1691_, lean_object* v_ctorIdx_1692_, lean_object* v_t_1693_, lean_object* v_h_1694_, lean_object* v_k_1695_){
_start:
{
lean_object* v_res_1696_; 
v_res_1696_ = l_Lean_Expr_ctorElim(v_motive_1691_, v_ctorIdx_1692_, v_t_1693_, v_h_1694_, v_k_1695_);
lean_dec(v_ctorIdx_1692_);
return v_res_1696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvar_elim___redArg(lean_object* v_t_1697_, lean_object* v_bvar_1698_){
_start:
{
lean_object* v___x_1699_; 
v___x_1699_ = l_Lean_Expr_ctorElim___redArg(v_t_1697_, v_bvar_1698_);
return v___x_1699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvar_elim(lean_object* v_motive_1700_, lean_object* v_t_1701_, lean_object* v_h_1702_, lean_object* v_bvar_1703_){
_start:
{
lean_object* v___x_1704_; 
v___x_1704_ = l_Lean_Expr_ctorElim___redArg(v_t_1701_, v_bvar_1703_);
return v___x_1704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvar_elim___redArg(lean_object* v_t_1705_, lean_object* v_fvar_1706_){
_start:
{
lean_object* v___x_1707_; 
v___x_1707_ = l_Lean_Expr_ctorElim___redArg(v_t_1705_, v_fvar_1706_);
return v___x_1707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvar_elim(lean_object* v_motive_1708_, lean_object* v_t_1709_, lean_object* v_h_1710_, lean_object* v_fvar_1711_){
_start:
{
lean_object* v___x_1712_; 
v___x_1712_ = l_Lean_Expr_ctorElim___redArg(v_t_1709_, v_fvar_1711_);
return v___x_1712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvar_elim___redArg(lean_object* v_t_1713_, lean_object* v_mvar_1714_){
_start:
{
lean_object* v___x_1715_; 
v___x_1715_ = l_Lean_Expr_ctorElim___redArg(v_t_1713_, v_mvar_1714_);
return v___x_1715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvar_elim(lean_object* v_motive_1716_, lean_object* v_t_1717_, lean_object* v_h_1718_, lean_object* v_mvar_1719_){
_start:
{
lean_object* v___x_1720_; 
v___x_1720_ = l_Lean_Expr_ctorElim___redArg(v_t_1717_, v_mvar_1719_);
return v___x_1720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sort_elim___redArg(lean_object* v_t_1721_, lean_object* v_sort_1722_){
_start:
{
lean_object* v___x_1723_; 
v___x_1723_ = l_Lean_Expr_ctorElim___redArg(v_t_1721_, v_sort_1722_);
return v___x_1723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sort_elim(lean_object* v_motive_1724_, lean_object* v_t_1725_, lean_object* v_h_1726_, lean_object* v_sort_1727_){
_start:
{
lean_object* v___x_1728_; 
v___x_1728_ = l_Lean_Expr_ctorElim___redArg(v_t_1725_, v_sort_1727_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_const_elim___redArg(lean_object* v_t_1729_, lean_object* v_const_1730_){
_start:
{
lean_object* v___x_1731_; 
v___x_1731_ = l_Lean_Expr_ctorElim___redArg(v_t_1729_, v_const_1730_);
return v___x_1731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_const_elim(lean_object* v_motive_1732_, lean_object* v_t_1733_, lean_object* v_h_1734_, lean_object* v_const_1735_){
_start:
{
lean_object* v___x_1736_; 
v___x_1736_ = l_Lean_Expr_ctorElim___redArg(v_t_1733_, v_const_1735_);
return v___x_1736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app_elim___redArg(lean_object* v_t_1737_, lean_object* v_app_1738_){
_start:
{
lean_object* v___x_1739_; 
v___x_1739_ = l_Lean_Expr_ctorElim___redArg(v_t_1737_, v_app_1738_);
return v___x_1739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app_elim(lean_object* v_motive_1740_, lean_object* v_t_1741_, lean_object* v_h_1742_, lean_object* v_app_1743_){
_start:
{
lean_object* v___x_1744_; 
v___x_1744_ = l_Lean_Expr_ctorElim___redArg(v_t_1741_, v_app_1743_);
return v___x_1744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam_elim___redArg(lean_object* v_t_1745_, lean_object* v_lam_1746_){
_start:
{
lean_object* v___x_1747_; 
v___x_1747_ = l_Lean_Expr_ctorElim___redArg(v_t_1745_, v_lam_1746_);
return v___x_1747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam_elim(lean_object* v_motive_1748_, lean_object* v_t_1749_, lean_object* v_h_1750_, lean_object* v_lam_1751_){
_start:
{
lean_object* v___x_1752_; 
v___x_1752_ = l_Lean_Expr_ctorElim___redArg(v_t_1749_, v_lam_1751_);
return v___x_1752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE_elim___redArg(lean_object* v_t_1753_, lean_object* v_forallE_1754_){
_start:
{
lean_object* v___x_1755_; 
v___x_1755_ = l_Lean_Expr_ctorElim___redArg(v_t_1753_, v_forallE_1754_);
return v___x_1755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE_elim(lean_object* v_motive_1756_, lean_object* v_t_1757_, lean_object* v_h_1758_, lean_object* v_forallE_1759_){
_start:
{
lean_object* v___x_1760_; 
v___x_1760_ = l_Lean_Expr_ctorElim___redArg(v_t_1757_, v_forallE_1759_);
return v___x_1760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE_elim___redArg(lean_object* v_t_1761_, lean_object* v_letE_1762_){
_start:
{
lean_object* v___x_1763_; 
v___x_1763_ = l_Lean_Expr_ctorElim___redArg(v_t_1761_, v_letE_1762_);
return v___x_1763_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE_elim(lean_object* v_motive_1764_, lean_object* v_t_1765_, lean_object* v_h_1766_, lean_object* v_letE_1767_){
_start:
{
lean_object* v___x_1768_; 
v___x_1768_ = l_Lean_Expr_ctorElim___redArg(v_t_1765_, v_letE_1767_);
return v___x_1768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lit_elim___redArg(lean_object* v_t_1769_, lean_object* v_lit_1770_){
_start:
{
lean_object* v___x_1771_; 
v___x_1771_ = l_Lean_Expr_ctorElim___redArg(v_t_1769_, v_lit_1770_);
return v___x_1771_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lit_elim(lean_object* v_motive_1772_, lean_object* v_t_1773_, lean_object* v_h_1774_, lean_object* v_lit_1775_){
_start:
{
lean_object* v___x_1776_; 
v___x_1776_ = l_Lean_Expr_ctorElim___redArg(v_t_1773_, v_lit_1775_);
return v___x_1776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdata_elim___redArg(lean_object* v_t_1777_, lean_object* v_mdata_1778_){
_start:
{
lean_object* v___x_1779_; 
v___x_1779_ = l_Lean_Expr_ctorElim___redArg(v_t_1777_, v_mdata_1778_);
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdata_elim(lean_object* v_motive_1780_, lean_object* v_t_1781_, lean_object* v_h_1782_, lean_object* v_mdata_1783_){
_start:
{
lean_object* v___x_1784_; 
v___x_1784_ = l_Lean_Expr_ctorElim___redArg(v_t_1781_, v_mdata_1783_);
return v___x_1784_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_proj_elim___redArg(lean_object* v_t_1785_, lean_object* v_proj_1786_){
_start:
{
lean_object* v___x_1787_; 
v___x_1787_ = l_Lean_Expr_ctorElim___redArg(v_t_1785_, v_proj_1786_);
return v___x_1787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_proj_elim(lean_object* v_motive_1788_, lean_object* v_t_1789_, lean_object* v_h_1790_, lean_object* v_proj_1791_){
_start:
{
lean_object* v___x_1792_; 
v___x_1792_ = l_Lean_Expr_ctorElim___redArg(v_t_1789_, v_proj_1791_);
return v___x_1792_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_data___boxed(lean_object* v_a_00___x40___internal___hyg_1794_){
_start:
{
uint64_t v_res_1795_; lean_object* v_r_1796_; 
v_res_1795_ = lean_expr_data(v_a_00___x40___internal___hyg_1794_);
lean_dec_ref(v_a_00___x40___internal___hyg_1794_);
v_r_1796_ = lean_box_uint64(v_res_1795_);
return v_r_1796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_casesOn___override___redArg(lean_object* v_t_1797_, lean_object* v_bvar_1798_, lean_object* v_fvar_1799_, lean_object* v_mvar_1800_, lean_object* v_sort_1801_, lean_object* v_const_1802_, lean_object* v_app_1803_, lean_object* v_lam_1804_, lean_object* v_forallE_1805_, lean_object* v_letE_1806_, lean_object* v_lit_1807_, lean_object* v_mdata_1808_, lean_object* v_proj_1809_){
_start:
{
switch(lean_obj_tag(v_t_1797_))
{
case 0:
{
lean_object* v_deBruijnIndex_1810_; lean_object* v___x_1811_; 
lean_dec(v_proj_1809_);
lean_dec(v_mdata_1808_);
lean_dec(v_lit_1807_);
lean_dec(v_letE_1806_);
lean_dec(v_forallE_1805_);
lean_dec(v_lam_1804_);
lean_dec(v_app_1803_);
lean_dec(v_const_1802_);
lean_dec(v_sort_1801_);
lean_dec(v_mvar_1800_);
lean_dec(v_fvar_1799_);
v_deBruijnIndex_1810_ = lean_ctor_get(v_t_1797_, 0);
lean_inc(v_deBruijnIndex_1810_);
lean_dec_ref_known(v_t_1797_, 1);
v___x_1811_ = lean_apply_1(v_bvar_1798_, v_deBruijnIndex_1810_);
return v___x_1811_;
}
case 1:
{
lean_object* v_fvarId_1812_; lean_object* v___x_1813_; 
lean_dec(v_proj_1809_);
lean_dec(v_mdata_1808_);
lean_dec(v_lit_1807_);
lean_dec(v_letE_1806_);
lean_dec(v_forallE_1805_);
lean_dec(v_lam_1804_);
lean_dec(v_app_1803_);
lean_dec(v_const_1802_);
lean_dec(v_sort_1801_);
lean_dec(v_mvar_1800_);
lean_dec(v_bvar_1798_);
v_fvarId_1812_ = lean_ctor_get(v_t_1797_, 0);
lean_inc(v_fvarId_1812_);
lean_dec_ref_known(v_t_1797_, 1);
v___x_1813_ = lean_apply_1(v_fvar_1799_, v_fvarId_1812_);
return v___x_1813_;
}
case 2:
{
lean_object* v_mvarId_1814_; lean_object* v___x_1815_; 
lean_dec(v_proj_1809_);
lean_dec(v_mdata_1808_);
lean_dec(v_lit_1807_);
lean_dec(v_letE_1806_);
lean_dec(v_forallE_1805_);
lean_dec(v_lam_1804_);
lean_dec(v_app_1803_);
lean_dec(v_const_1802_);
lean_dec(v_sort_1801_);
lean_dec(v_fvar_1799_);
lean_dec(v_bvar_1798_);
v_mvarId_1814_ = lean_ctor_get(v_t_1797_, 0);
lean_inc(v_mvarId_1814_);
lean_dec_ref_known(v_t_1797_, 1);
v___x_1815_ = lean_apply_1(v_mvar_1800_, v_mvarId_1814_);
return v___x_1815_;
}
case 3:
{
lean_object* v_u_1816_; lean_object* v___x_1817_; 
lean_dec(v_proj_1809_);
lean_dec(v_mdata_1808_);
lean_dec(v_lit_1807_);
lean_dec(v_letE_1806_);
lean_dec(v_forallE_1805_);
lean_dec(v_lam_1804_);
lean_dec(v_app_1803_);
lean_dec(v_const_1802_);
lean_dec(v_mvar_1800_);
lean_dec(v_fvar_1799_);
lean_dec(v_bvar_1798_);
v_u_1816_ = lean_ctor_get(v_t_1797_, 0);
lean_inc(v_u_1816_);
lean_dec_ref_known(v_t_1797_, 1);
v___x_1817_ = lean_apply_1(v_sort_1801_, v_u_1816_);
return v___x_1817_;
}
case 4:
{
lean_object* v_declName_1818_; lean_object* v_us_1819_; lean_object* v___x_1820_; 
lean_dec(v_proj_1809_);
lean_dec(v_mdata_1808_);
lean_dec(v_lit_1807_);
lean_dec(v_letE_1806_);
lean_dec(v_forallE_1805_);
lean_dec(v_lam_1804_);
lean_dec(v_app_1803_);
lean_dec(v_sort_1801_);
lean_dec(v_mvar_1800_);
lean_dec(v_fvar_1799_);
lean_dec(v_bvar_1798_);
v_declName_1818_ = lean_ctor_get(v_t_1797_, 0);
lean_inc(v_declName_1818_);
v_us_1819_ = lean_ctor_get(v_t_1797_, 1);
lean_inc(v_us_1819_);
lean_dec_ref_known(v_t_1797_, 2);
v___x_1820_ = lean_apply_2(v_const_1802_, v_declName_1818_, v_us_1819_);
return v___x_1820_;
}
case 5:
{
lean_object* v_fn_1821_; lean_object* v_arg_1822_; lean_object* v___x_1823_; 
lean_dec(v_proj_1809_);
lean_dec(v_mdata_1808_);
lean_dec(v_lit_1807_);
lean_dec(v_letE_1806_);
lean_dec(v_forallE_1805_);
lean_dec(v_lam_1804_);
lean_dec(v_const_1802_);
lean_dec(v_sort_1801_);
lean_dec(v_mvar_1800_);
lean_dec(v_fvar_1799_);
lean_dec(v_bvar_1798_);
v_fn_1821_ = lean_ctor_get(v_t_1797_, 0);
lean_inc_ref(v_fn_1821_);
v_arg_1822_ = lean_ctor_get(v_t_1797_, 1);
lean_inc_ref(v_arg_1822_);
lean_dec_ref_known(v_t_1797_, 2);
v___x_1823_ = lean_apply_2(v_app_1803_, v_fn_1821_, v_arg_1822_);
return v___x_1823_;
}
case 6:
{
lean_object* v_binderName_1824_; lean_object* v_binderType_1825_; lean_object* v_body_1826_; uint8_t v_binderInfo_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; 
lean_dec(v_proj_1809_);
lean_dec(v_mdata_1808_);
lean_dec(v_lit_1807_);
lean_dec(v_letE_1806_);
lean_dec(v_forallE_1805_);
lean_dec(v_app_1803_);
lean_dec(v_const_1802_);
lean_dec(v_sort_1801_);
lean_dec(v_mvar_1800_);
lean_dec(v_fvar_1799_);
lean_dec(v_bvar_1798_);
v_binderName_1824_ = lean_ctor_get(v_t_1797_, 0);
lean_inc(v_binderName_1824_);
v_binderType_1825_ = lean_ctor_get(v_t_1797_, 1);
lean_inc_ref(v_binderType_1825_);
v_body_1826_ = lean_ctor_get(v_t_1797_, 2);
lean_inc_ref(v_body_1826_);
v_binderInfo_1827_ = lean_ctor_get_uint8(v_t_1797_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1797_, 3);
v___x_1828_ = lean_box(v_binderInfo_1827_);
v___x_1829_ = lean_apply_4(v_lam_1804_, v_binderName_1824_, v_binderType_1825_, v_body_1826_, v___x_1828_);
return v___x_1829_;
}
case 7:
{
lean_object* v_binderName_1830_; lean_object* v_binderType_1831_; lean_object* v_body_1832_; uint8_t v_binderInfo_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; 
lean_dec(v_proj_1809_);
lean_dec(v_mdata_1808_);
lean_dec(v_lit_1807_);
lean_dec(v_letE_1806_);
lean_dec(v_lam_1804_);
lean_dec(v_app_1803_);
lean_dec(v_const_1802_);
lean_dec(v_sort_1801_);
lean_dec(v_mvar_1800_);
lean_dec(v_fvar_1799_);
lean_dec(v_bvar_1798_);
v_binderName_1830_ = lean_ctor_get(v_t_1797_, 0);
lean_inc(v_binderName_1830_);
v_binderType_1831_ = lean_ctor_get(v_t_1797_, 1);
lean_inc_ref(v_binderType_1831_);
v_body_1832_ = lean_ctor_get(v_t_1797_, 2);
lean_inc_ref(v_body_1832_);
v_binderInfo_1833_ = lean_ctor_get_uint8(v_t_1797_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1797_, 3);
v___x_1834_ = lean_box(v_binderInfo_1833_);
v___x_1835_ = lean_apply_4(v_forallE_1805_, v_binderName_1830_, v_binderType_1831_, v_body_1832_, v___x_1834_);
return v___x_1835_;
}
case 8:
{
lean_object* v_declName_1836_; lean_object* v_type_1837_; lean_object* v_value_1838_; lean_object* v_body_1839_; uint8_t v_nondep_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; 
lean_dec(v_proj_1809_);
lean_dec(v_mdata_1808_);
lean_dec(v_lit_1807_);
lean_dec(v_forallE_1805_);
lean_dec(v_lam_1804_);
lean_dec(v_app_1803_);
lean_dec(v_const_1802_);
lean_dec(v_sort_1801_);
lean_dec(v_mvar_1800_);
lean_dec(v_fvar_1799_);
lean_dec(v_bvar_1798_);
v_declName_1836_ = lean_ctor_get(v_t_1797_, 0);
lean_inc(v_declName_1836_);
v_type_1837_ = lean_ctor_get(v_t_1797_, 1);
lean_inc_ref(v_type_1837_);
v_value_1838_ = lean_ctor_get(v_t_1797_, 2);
lean_inc_ref(v_value_1838_);
v_body_1839_ = lean_ctor_get(v_t_1797_, 3);
lean_inc_ref(v_body_1839_);
v_nondep_1840_ = lean_ctor_get_uint8(v_t_1797_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_t_1797_, 4);
v___x_1841_ = lean_box(v_nondep_1840_);
v___x_1842_ = lean_apply_5(v_letE_1806_, v_declName_1836_, v_type_1837_, v_value_1838_, v_body_1839_, v___x_1841_);
return v___x_1842_;
}
case 9:
{
lean_object* v_a_1843_; lean_object* v___x_1844_; 
lean_dec(v_proj_1809_);
lean_dec(v_mdata_1808_);
lean_dec(v_letE_1806_);
lean_dec(v_forallE_1805_);
lean_dec(v_lam_1804_);
lean_dec(v_app_1803_);
lean_dec(v_const_1802_);
lean_dec(v_sort_1801_);
lean_dec(v_mvar_1800_);
lean_dec(v_fvar_1799_);
lean_dec(v_bvar_1798_);
v_a_1843_ = lean_ctor_get(v_t_1797_, 0);
lean_inc_ref(v_a_1843_);
lean_dec_ref_known(v_t_1797_, 1);
v___x_1844_ = lean_apply_1(v_lit_1807_, v_a_1843_);
return v___x_1844_;
}
case 10:
{
lean_object* v_data_1845_; lean_object* v_expr_1846_; lean_object* v___x_1847_; 
lean_dec(v_proj_1809_);
lean_dec(v_lit_1807_);
lean_dec(v_letE_1806_);
lean_dec(v_forallE_1805_);
lean_dec(v_lam_1804_);
lean_dec(v_app_1803_);
lean_dec(v_const_1802_);
lean_dec(v_sort_1801_);
lean_dec(v_mvar_1800_);
lean_dec(v_fvar_1799_);
lean_dec(v_bvar_1798_);
v_data_1845_ = lean_ctor_get(v_t_1797_, 0);
lean_inc(v_data_1845_);
v_expr_1846_ = lean_ctor_get(v_t_1797_, 1);
lean_inc_ref(v_expr_1846_);
lean_dec_ref_known(v_t_1797_, 2);
v___x_1847_ = lean_apply_2(v_mdata_1808_, v_data_1845_, v_expr_1846_);
return v___x_1847_;
}
default: 
{
lean_object* v_typeName_1848_; lean_object* v_idx_1849_; lean_object* v_struct_1850_; lean_object* v___x_1851_; 
lean_dec(v_mdata_1808_);
lean_dec(v_lit_1807_);
lean_dec(v_letE_1806_);
lean_dec(v_forallE_1805_);
lean_dec(v_lam_1804_);
lean_dec(v_app_1803_);
lean_dec(v_const_1802_);
lean_dec(v_sort_1801_);
lean_dec(v_mvar_1800_);
lean_dec(v_fvar_1799_);
lean_dec(v_bvar_1798_);
v_typeName_1848_ = lean_ctor_get(v_t_1797_, 0);
lean_inc(v_typeName_1848_);
v_idx_1849_ = lean_ctor_get(v_t_1797_, 1);
lean_inc(v_idx_1849_);
v_struct_1850_ = lean_ctor_get(v_t_1797_, 2);
lean_inc_ref(v_struct_1850_);
lean_dec_ref_known(v_t_1797_, 3);
v___x_1851_ = lean_apply_3(v_proj_1809_, v_typeName_1848_, v_idx_1849_, v_struct_1850_);
return v___x_1851_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_casesOn___override(lean_object* v_motive_1852_, lean_object* v_t_1853_, lean_object* v_bvar_1854_, lean_object* v_fvar_1855_, lean_object* v_mvar_1856_, lean_object* v_sort_1857_, lean_object* v_const_1858_, lean_object* v_app_1859_, lean_object* v_lam_1860_, lean_object* v_forallE_1861_, lean_object* v_letE_1862_, lean_object* v_lit_1863_, lean_object* v_mdata_1864_, lean_object* v_proj_1865_){
_start:
{
switch(lean_obj_tag(v_t_1853_))
{
case 0:
{
lean_object* v_deBruijnIndex_1866_; lean_object* v___x_1867_; 
lean_dec(v_proj_1865_);
lean_dec(v_mdata_1864_);
lean_dec(v_lit_1863_);
lean_dec(v_letE_1862_);
lean_dec(v_forallE_1861_);
lean_dec(v_lam_1860_);
lean_dec(v_app_1859_);
lean_dec(v_const_1858_);
lean_dec(v_sort_1857_);
lean_dec(v_mvar_1856_);
lean_dec(v_fvar_1855_);
v_deBruijnIndex_1866_ = lean_ctor_get(v_t_1853_, 0);
lean_inc(v_deBruijnIndex_1866_);
lean_dec_ref_known(v_t_1853_, 1);
v___x_1867_ = lean_apply_1(v_bvar_1854_, v_deBruijnIndex_1866_);
return v___x_1867_;
}
case 1:
{
lean_object* v_fvarId_1868_; lean_object* v___x_1869_; 
lean_dec(v_proj_1865_);
lean_dec(v_mdata_1864_);
lean_dec(v_lit_1863_);
lean_dec(v_letE_1862_);
lean_dec(v_forallE_1861_);
lean_dec(v_lam_1860_);
lean_dec(v_app_1859_);
lean_dec(v_const_1858_);
lean_dec(v_sort_1857_);
lean_dec(v_mvar_1856_);
lean_dec(v_bvar_1854_);
v_fvarId_1868_ = lean_ctor_get(v_t_1853_, 0);
lean_inc(v_fvarId_1868_);
lean_dec_ref_known(v_t_1853_, 1);
v___x_1869_ = lean_apply_1(v_fvar_1855_, v_fvarId_1868_);
return v___x_1869_;
}
case 2:
{
lean_object* v_mvarId_1870_; lean_object* v___x_1871_; 
lean_dec(v_proj_1865_);
lean_dec(v_mdata_1864_);
lean_dec(v_lit_1863_);
lean_dec(v_letE_1862_);
lean_dec(v_forallE_1861_);
lean_dec(v_lam_1860_);
lean_dec(v_app_1859_);
lean_dec(v_const_1858_);
lean_dec(v_sort_1857_);
lean_dec(v_fvar_1855_);
lean_dec(v_bvar_1854_);
v_mvarId_1870_ = lean_ctor_get(v_t_1853_, 0);
lean_inc(v_mvarId_1870_);
lean_dec_ref_known(v_t_1853_, 1);
v___x_1871_ = lean_apply_1(v_mvar_1856_, v_mvarId_1870_);
return v___x_1871_;
}
case 3:
{
lean_object* v_u_1872_; lean_object* v___x_1873_; 
lean_dec(v_proj_1865_);
lean_dec(v_mdata_1864_);
lean_dec(v_lit_1863_);
lean_dec(v_letE_1862_);
lean_dec(v_forallE_1861_);
lean_dec(v_lam_1860_);
lean_dec(v_app_1859_);
lean_dec(v_const_1858_);
lean_dec(v_mvar_1856_);
lean_dec(v_fvar_1855_);
lean_dec(v_bvar_1854_);
v_u_1872_ = lean_ctor_get(v_t_1853_, 0);
lean_inc(v_u_1872_);
lean_dec_ref_known(v_t_1853_, 1);
v___x_1873_ = lean_apply_1(v_sort_1857_, v_u_1872_);
return v___x_1873_;
}
case 4:
{
lean_object* v_declName_1874_; lean_object* v_us_1875_; lean_object* v___x_1876_; 
lean_dec(v_proj_1865_);
lean_dec(v_mdata_1864_);
lean_dec(v_lit_1863_);
lean_dec(v_letE_1862_);
lean_dec(v_forallE_1861_);
lean_dec(v_lam_1860_);
lean_dec(v_app_1859_);
lean_dec(v_sort_1857_);
lean_dec(v_mvar_1856_);
lean_dec(v_fvar_1855_);
lean_dec(v_bvar_1854_);
v_declName_1874_ = lean_ctor_get(v_t_1853_, 0);
lean_inc(v_declName_1874_);
v_us_1875_ = lean_ctor_get(v_t_1853_, 1);
lean_inc(v_us_1875_);
lean_dec_ref_known(v_t_1853_, 2);
v___x_1876_ = lean_apply_2(v_const_1858_, v_declName_1874_, v_us_1875_);
return v___x_1876_;
}
case 5:
{
lean_object* v_fn_1877_; lean_object* v_arg_1878_; lean_object* v___x_1879_; 
lean_dec(v_proj_1865_);
lean_dec(v_mdata_1864_);
lean_dec(v_lit_1863_);
lean_dec(v_letE_1862_);
lean_dec(v_forallE_1861_);
lean_dec(v_lam_1860_);
lean_dec(v_const_1858_);
lean_dec(v_sort_1857_);
lean_dec(v_mvar_1856_);
lean_dec(v_fvar_1855_);
lean_dec(v_bvar_1854_);
v_fn_1877_ = lean_ctor_get(v_t_1853_, 0);
lean_inc_ref(v_fn_1877_);
v_arg_1878_ = lean_ctor_get(v_t_1853_, 1);
lean_inc_ref(v_arg_1878_);
lean_dec_ref_known(v_t_1853_, 2);
v___x_1879_ = lean_apply_2(v_app_1859_, v_fn_1877_, v_arg_1878_);
return v___x_1879_;
}
case 6:
{
lean_object* v_binderName_1880_; lean_object* v_binderType_1881_; lean_object* v_body_1882_; uint8_t v_binderInfo_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; 
lean_dec(v_proj_1865_);
lean_dec(v_mdata_1864_);
lean_dec(v_lit_1863_);
lean_dec(v_letE_1862_);
lean_dec(v_forallE_1861_);
lean_dec(v_app_1859_);
lean_dec(v_const_1858_);
lean_dec(v_sort_1857_);
lean_dec(v_mvar_1856_);
lean_dec(v_fvar_1855_);
lean_dec(v_bvar_1854_);
v_binderName_1880_ = lean_ctor_get(v_t_1853_, 0);
lean_inc(v_binderName_1880_);
v_binderType_1881_ = lean_ctor_get(v_t_1853_, 1);
lean_inc_ref(v_binderType_1881_);
v_body_1882_ = lean_ctor_get(v_t_1853_, 2);
lean_inc_ref(v_body_1882_);
v_binderInfo_1883_ = lean_ctor_get_uint8(v_t_1853_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1853_, 3);
v___x_1884_ = lean_box(v_binderInfo_1883_);
v___x_1885_ = lean_apply_4(v_lam_1860_, v_binderName_1880_, v_binderType_1881_, v_body_1882_, v___x_1884_);
return v___x_1885_;
}
case 7:
{
lean_object* v_binderName_1886_; lean_object* v_binderType_1887_; lean_object* v_body_1888_; uint8_t v_binderInfo_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; 
lean_dec(v_proj_1865_);
lean_dec(v_mdata_1864_);
lean_dec(v_lit_1863_);
lean_dec(v_letE_1862_);
lean_dec(v_lam_1860_);
lean_dec(v_app_1859_);
lean_dec(v_const_1858_);
lean_dec(v_sort_1857_);
lean_dec(v_mvar_1856_);
lean_dec(v_fvar_1855_);
lean_dec(v_bvar_1854_);
v_binderName_1886_ = lean_ctor_get(v_t_1853_, 0);
lean_inc(v_binderName_1886_);
v_binderType_1887_ = lean_ctor_get(v_t_1853_, 1);
lean_inc_ref(v_binderType_1887_);
v_body_1888_ = lean_ctor_get(v_t_1853_, 2);
lean_inc_ref(v_body_1888_);
v_binderInfo_1889_ = lean_ctor_get_uint8(v_t_1853_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1853_, 3);
v___x_1890_ = lean_box(v_binderInfo_1889_);
v___x_1891_ = lean_apply_4(v_forallE_1861_, v_binderName_1886_, v_binderType_1887_, v_body_1888_, v___x_1890_);
return v___x_1891_;
}
case 8:
{
lean_object* v_declName_1892_; lean_object* v_type_1893_; lean_object* v_value_1894_; lean_object* v_body_1895_; uint8_t v_nondep_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; 
lean_dec(v_proj_1865_);
lean_dec(v_mdata_1864_);
lean_dec(v_lit_1863_);
lean_dec(v_forallE_1861_);
lean_dec(v_lam_1860_);
lean_dec(v_app_1859_);
lean_dec(v_const_1858_);
lean_dec(v_sort_1857_);
lean_dec(v_mvar_1856_);
lean_dec(v_fvar_1855_);
lean_dec(v_bvar_1854_);
v_declName_1892_ = lean_ctor_get(v_t_1853_, 0);
lean_inc(v_declName_1892_);
v_type_1893_ = lean_ctor_get(v_t_1853_, 1);
lean_inc_ref(v_type_1893_);
v_value_1894_ = lean_ctor_get(v_t_1853_, 2);
lean_inc_ref(v_value_1894_);
v_body_1895_ = lean_ctor_get(v_t_1853_, 3);
lean_inc_ref(v_body_1895_);
v_nondep_1896_ = lean_ctor_get_uint8(v_t_1853_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_t_1853_, 4);
v___x_1897_ = lean_box(v_nondep_1896_);
v___x_1898_ = lean_apply_5(v_letE_1862_, v_declName_1892_, v_type_1893_, v_value_1894_, v_body_1895_, v___x_1897_);
return v___x_1898_;
}
case 9:
{
lean_object* v_a_1899_; lean_object* v___x_1900_; 
lean_dec(v_proj_1865_);
lean_dec(v_mdata_1864_);
lean_dec(v_letE_1862_);
lean_dec(v_forallE_1861_);
lean_dec(v_lam_1860_);
lean_dec(v_app_1859_);
lean_dec(v_const_1858_);
lean_dec(v_sort_1857_);
lean_dec(v_mvar_1856_);
lean_dec(v_fvar_1855_);
lean_dec(v_bvar_1854_);
v_a_1899_ = lean_ctor_get(v_t_1853_, 0);
lean_inc_ref(v_a_1899_);
lean_dec_ref_known(v_t_1853_, 1);
v___x_1900_ = lean_apply_1(v_lit_1863_, v_a_1899_);
return v___x_1900_;
}
case 10:
{
lean_object* v_data_1901_; lean_object* v_expr_1902_; lean_object* v___x_1903_; 
lean_dec(v_proj_1865_);
lean_dec(v_lit_1863_);
lean_dec(v_letE_1862_);
lean_dec(v_forallE_1861_);
lean_dec(v_lam_1860_);
lean_dec(v_app_1859_);
lean_dec(v_const_1858_);
lean_dec(v_sort_1857_);
lean_dec(v_mvar_1856_);
lean_dec(v_fvar_1855_);
lean_dec(v_bvar_1854_);
v_data_1901_ = lean_ctor_get(v_t_1853_, 0);
lean_inc(v_data_1901_);
v_expr_1902_ = lean_ctor_get(v_t_1853_, 1);
lean_inc_ref(v_expr_1902_);
lean_dec_ref_known(v_t_1853_, 2);
v___x_1903_ = lean_apply_2(v_mdata_1864_, v_data_1901_, v_expr_1902_);
return v___x_1903_;
}
default: 
{
lean_object* v_typeName_1904_; lean_object* v_idx_1905_; lean_object* v_struct_1906_; lean_object* v___x_1907_; 
lean_dec(v_mdata_1864_);
lean_dec(v_lit_1863_);
lean_dec(v_letE_1862_);
lean_dec(v_forallE_1861_);
lean_dec(v_lam_1860_);
lean_dec(v_app_1859_);
lean_dec(v_const_1858_);
lean_dec(v_sort_1857_);
lean_dec(v_mvar_1856_);
lean_dec(v_fvar_1855_);
lean_dec(v_bvar_1854_);
v_typeName_1904_ = lean_ctor_get(v_t_1853_, 0);
lean_inc(v_typeName_1904_);
v_idx_1905_ = lean_ctor_get(v_t_1853_, 1);
lean_inc(v_idx_1905_);
v_struct_1906_ = lean_ctor_get(v_t_1853_, 2);
lean_inc_ref(v_struct_1906_);
lean_dec_ref_known(v_t_1853_, 3);
v___x_1907_ = lean_apply_3(v_proj_1865_, v_typeName_1904_, v_idx_1905_, v_struct_1906_);
return v___x_1907_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvar___override(lean_object* v_deBruijnIndex_1908_){
_start:
{
uint64_t v___x_1909_; uint64_t v___x_1910_; uint64_t v___x_1911_; uint32_t v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; uint32_t v___x_1915_; uint8_t v___x_1916_; uint64_t v___x_1917_; lean_object* v___x_1918_; 
v___x_1909_ = 7ULL;
v___x_1910_ = lean_uint64_of_nat(v_deBruijnIndex_1908_);
v___x_1911_ = lean_uint64_mix_hash(v___x_1909_, v___x_1910_);
v___x_1912_ = lean_uint64_to_uint32(v___x_1911_);
v___x_1913_ = lean_unsigned_to_nat(1u);
v___x_1914_ = lean_nat_add(v_deBruijnIndex_1908_, v___x_1913_);
v___x_1915_ = 0;
v___x_1916_ = 0;
v___x_1917_ = lean_expr_mk_data(v___x_1912_, v___x_1914_, v___x_1915_, v___x_1916_, v___x_1916_, v___x_1916_, v___x_1916_);
v___x_1918_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1918_, 0, v_deBruijnIndex_1908_);
lean_ctor_set_uint64(v___x_1918_, sizeof(void*)*1, v___x_1917_);
return v___x_1918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvar___override(lean_object* v_fvarId_1919_){
_start:
{
uint64_t v___x_1920_; uint64_t v___x_1921_; uint64_t v___x_1922_; uint32_t v___x_1923_; lean_object* v___x_1924_; uint32_t v___x_1925_; uint8_t v___x_1926_; uint8_t v___x_1927_; uint64_t v___x_1928_; lean_object* v___x_1929_; 
v___x_1920_ = 13ULL;
v___x_1921_ = l_Lean_instHashableFVarId_hash(v_fvarId_1919_);
v___x_1922_ = lean_uint64_mix_hash(v___x_1920_, v___x_1921_);
v___x_1923_ = lean_uint64_to_uint32(v___x_1922_);
v___x_1924_ = lean_unsigned_to_nat(0u);
v___x_1925_ = 0;
v___x_1926_ = 1;
v___x_1927_ = 0;
v___x_1928_ = lean_expr_mk_data(v___x_1923_, v___x_1924_, v___x_1925_, v___x_1926_, v___x_1927_, v___x_1927_, v___x_1927_);
v___x_1929_ = lean_alloc_ctor(1, 1, 8);
lean_ctor_set(v___x_1929_, 0, v_fvarId_1919_);
lean_ctor_set_uint64(v___x_1929_, sizeof(void*)*1, v___x_1928_);
return v___x_1929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvar___override(lean_object* v_mvarId_1930_){
_start:
{
uint64_t v___x_1931_; uint64_t v___x_1932_; uint64_t v___x_1933_; uint32_t v___x_1934_; lean_object* v___x_1935_; uint32_t v___x_1936_; uint8_t v___x_1937_; uint8_t v___x_1938_; uint64_t v___x_1939_; lean_object* v___x_1940_; 
v___x_1931_ = 17ULL;
v___x_1932_ = l_Lean_instHashableMVarId_hash(v_mvarId_1930_);
v___x_1933_ = lean_uint64_mix_hash(v___x_1931_, v___x_1932_);
v___x_1934_ = lean_uint64_to_uint32(v___x_1933_);
v___x_1935_ = lean_unsigned_to_nat(0u);
v___x_1936_ = 0;
v___x_1937_ = 0;
v___x_1938_ = 1;
v___x_1939_ = lean_expr_mk_data(v___x_1934_, v___x_1935_, v___x_1936_, v___x_1937_, v___x_1938_, v___x_1937_, v___x_1937_);
v___x_1940_ = lean_alloc_ctor(2, 1, 8);
lean_ctor_set(v___x_1940_, 0, v_mvarId_1930_);
lean_ctor_set_uint64(v___x_1940_, sizeof(void*)*1, v___x_1939_);
return v___x_1940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sort___override(lean_object* v_u_1941_){
_start:
{
uint64_t v___x_1942_; uint64_t v___x_1943_; uint64_t v___x_1944_; uint32_t v___x_1945_; lean_object* v___x_1946_; uint32_t v___x_1947_; uint8_t v___x_1948_; uint8_t v___x_1949_; uint8_t v___x_1950_; uint64_t v___x_1951_; lean_object* v___x_1952_; 
v___x_1942_ = 11ULL;
v___x_1943_ = l_Lean_Level_hash(v_u_1941_);
v___x_1944_ = lean_uint64_mix_hash(v___x_1942_, v___x_1943_);
v___x_1945_ = lean_uint64_to_uint32(v___x_1944_);
v___x_1946_ = lean_unsigned_to_nat(0u);
v___x_1947_ = 0;
v___x_1948_ = 0;
v___x_1949_ = l_Lean_Level_hasMVar(v_u_1941_);
v___x_1950_ = l_Lean_Level_hasParam(v_u_1941_);
v___x_1951_ = lean_expr_mk_data(v___x_1945_, v___x_1946_, v___x_1947_, v___x_1948_, v___x_1948_, v___x_1949_, v___x_1950_);
v___x_1952_ = lean_alloc_ctor(3, 1, 8);
lean_ctor_set(v___x_1952_, 0, v_u_1941_);
lean_ctor_set_uint64(v___x_1952_, sizeof(void*)*1, v___x_1951_);
return v___x_1952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app___override(lean_object* v_fn_1953_, lean_object* v_arg_1954_){
_start:
{
uint64_t v___x_1955_; uint64_t v___x_1956_; uint64_t v___x_1957_; lean_object* v___x_1958_; 
v___x_1955_ = lean_expr_data(v_fn_1953_);
v___x_1956_ = lean_expr_data(v_arg_1954_);
v___x_1957_ = lean_expr_mk_app_data(v___x_1955_, v___x_1956_);
v___x_1958_ = lean_alloc_ctor(5, 2, 8);
lean_ctor_set(v___x_1958_, 0, v_fn_1953_);
lean_ctor_set(v___x_1958_, 1, v_arg_1954_);
lean_ctor_set_uint64(v___x_1958_, sizeof(void*)*2, v___x_1957_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam___override(lean_object* v_binderName_1959_, lean_object* v_binderType_1960_, lean_object* v_body_1961_, uint8_t v_binderInfo_1962_){
_start:
{
uint32_t v___x_1963_; uint64_t v___x_1964_; uint32_t v___x_1965_; uint32_t v___x_1966_; uint64_t v___x_1967_; uint32_t v___x_1968_; uint32_t v___x_1969_; uint32_t v___y_1971_; uint8_t v___y_1972_; uint8_t v___y_1973_; uint8_t v___y_1974_; lean_object* v___y_1975_; uint8_t v___y_1976_; uint32_t v___y_1980_; uint8_t v___y_1981_; uint8_t v___y_1982_; lean_object* v___y_1983_; uint8_t v___y_1984_; uint32_t v___y_1988_; uint8_t v___y_1989_; lean_object* v___y_1990_; uint8_t v___y_1991_; uint32_t v___y_1995_; lean_object* v___y_1996_; uint8_t v___y_1997_; lean_object* v___y_2001_; uint32_t v___y_2002_; lean_object* v___y_2008_; uint32_t v___x_2014_; lean_object* v___x_2015_; uint32_t v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; uint8_t v___x_2020_; 
v___x_1963_ = 29;
v___x_1964_ = lean_expr_data(v_binderType_1960_);
v___x_1965_ = lean_uint64_to_uint32(v___x_1964_);
v___x_1966_ = lean_uint32_mix_hash(v___x_1963_, v___x_1965_);
v___x_1967_ = lean_expr_data(v_body_1961_);
v___x_1968_ = lean_uint64_to_uint32(v___x_1967_);
v___x_1969_ = lean_uint32_mix_hash(v___x_1966_, v___x_1968_);
v___x_2014_ = l_Lean_Expr_Data_looseBVarRange(v___x_1964_);
v___x_2015_ = lean_uint32_to_nat(v___x_2014_);
v___x_2016_ = l_Lean_Expr_Data_looseBVarRange(v___x_1967_);
v___x_2017_ = lean_uint32_to_nat(v___x_2016_);
v___x_2018_ = lean_unsigned_to_nat(1u);
v___x_2019_ = lean_nat_sub(v___x_2017_, v___x_2018_);
lean_dec(v___x_2017_);
v___x_2020_ = lean_nat_dec_le(v___x_2015_, v___x_2019_);
if (v___x_2020_ == 0)
{
lean_dec(v___x_2019_);
v___y_2008_ = v___x_2015_;
goto v___jp_2007_;
}
else
{
lean_dec(v___x_2015_);
v___y_2008_ = v___x_2019_;
goto v___jp_2007_;
}
v___jp_1970_:
{
uint64_t v___x_1977_; lean_object* v___x_1978_; 
v___x_1977_ = lean_expr_mk_data(v___x_1969_, v___y_1975_, v___y_1971_, v___y_1973_, v___y_1972_, v___y_1974_, v___y_1976_);
v___x_1978_ = lean_alloc_ctor(6, 3, 9);
lean_ctor_set(v___x_1978_, 0, v_binderName_1959_);
lean_ctor_set(v___x_1978_, 1, v_binderType_1960_);
lean_ctor_set(v___x_1978_, 2, v_body_1961_);
lean_ctor_set_uint64(v___x_1978_, sizeof(void*)*3, v___x_1977_);
lean_ctor_set_uint8(v___x_1978_, sizeof(void*)*3 + 8, v_binderInfo_1962_);
return v___x_1978_;
}
v___jp_1979_:
{
uint8_t v___x_1985_; 
v___x_1985_ = l_Lean_Expr_Data_hasLevelParam(v___x_1964_);
if (v___x_1985_ == 0)
{
uint8_t v___x_1986_; 
v___x_1986_ = l_Lean_Expr_Data_hasLevelParam(v___x_1967_);
v___y_1971_ = v___y_1980_;
v___y_1972_ = v___y_1981_;
v___y_1973_ = v___y_1982_;
v___y_1974_ = v___y_1984_;
v___y_1975_ = v___y_1983_;
v___y_1976_ = v___x_1986_;
goto v___jp_1970_;
}
else
{
v___y_1971_ = v___y_1980_;
v___y_1972_ = v___y_1981_;
v___y_1973_ = v___y_1982_;
v___y_1974_ = v___y_1984_;
v___y_1975_ = v___y_1983_;
v___y_1976_ = v___x_1985_;
goto v___jp_1970_;
}
}
v___jp_1987_:
{
uint8_t v___x_1992_; 
v___x_1992_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1964_);
if (v___x_1992_ == 0)
{
uint8_t v___x_1993_; 
v___x_1993_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1967_);
v___y_1980_ = v___y_1988_;
v___y_1981_ = v___y_1991_;
v___y_1982_ = v___y_1989_;
v___y_1983_ = v___y_1990_;
v___y_1984_ = v___x_1993_;
goto v___jp_1979_;
}
else
{
v___y_1980_ = v___y_1988_;
v___y_1981_ = v___y_1991_;
v___y_1982_ = v___y_1989_;
v___y_1983_ = v___y_1990_;
v___y_1984_ = v___x_1992_;
goto v___jp_1979_;
}
}
v___jp_1994_:
{
uint8_t v___x_1998_; 
v___x_1998_ = l_Lean_Expr_Data_hasExprMVar(v___x_1964_);
if (v___x_1998_ == 0)
{
uint8_t v___x_1999_; 
v___x_1999_ = l_Lean_Expr_Data_hasExprMVar(v___x_1967_);
v___y_1988_ = v___y_1995_;
v___y_1989_ = v___y_1997_;
v___y_1990_ = v___y_1996_;
v___y_1991_ = v___x_1999_;
goto v___jp_1987_;
}
else
{
v___y_1988_ = v___y_1995_;
v___y_1989_ = v___y_1997_;
v___y_1990_ = v___y_1996_;
v___y_1991_ = v___x_1998_;
goto v___jp_1987_;
}
}
v___jp_2000_:
{
uint32_t v___x_2003_; uint32_t v___x_2004_; uint8_t v___x_2005_; 
v___x_2003_ = 1;
v___x_2004_ = lean_uint32_add(v___y_2002_, v___x_2003_);
v___x_2005_ = l_Lean_Expr_Data_hasFVar(v___x_1964_);
if (v___x_2005_ == 0)
{
uint8_t v___x_2006_; 
v___x_2006_ = l_Lean_Expr_Data_hasFVar(v___x_1967_);
v___y_1995_ = v___x_2004_;
v___y_1996_ = v___y_2001_;
v___y_1997_ = v___x_2006_;
goto v___jp_1994_;
}
else
{
v___y_1995_ = v___x_2004_;
v___y_1996_ = v___y_2001_;
v___y_1997_ = v___x_2005_;
goto v___jp_1994_;
}
}
v___jp_2007_:
{
uint8_t v___x_2009_; uint32_t v___x_2010_; uint8_t v___x_2011_; uint32_t v___x_2012_; uint8_t v___x_2013_; 
v___x_2009_ = l_Lean_Expr_Data_approxDepth(v___x_1964_);
v___x_2010_ = lean_uint8_to_uint32(v___x_2009_);
v___x_2011_ = l_Lean_Expr_Data_approxDepth(v___x_1967_);
v___x_2012_ = lean_uint8_to_uint32(v___x_2011_);
v___x_2013_ = lean_uint32_dec_le(v___x_2010_, v___x_2012_);
if (v___x_2013_ == 0)
{
v___y_2001_ = v___y_2008_;
v___y_2002_ = v___x_2010_;
goto v___jp_2000_;
}
else
{
v___y_2001_ = v___y_2008_;
v___y_2002_ = v___x_2012_;
goto v___jp_2000_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam___override___boxed(lean_object* v_binderName_2021_, lean_object* v_binderType_2022_, lean_object* v_body_2023_, lean_object* v_binderInfo_2024_){
_start:
{
uint8_t v_binderInfo_boxed_2025_; lean_object* v_res_2026_; 
v_binderInfo_boxed_2025_ = lean_unbox(v_binderInfo_2024_);
v_res_2026_ = l_Lean_Expr_lam___override(v_binderName_2021_, v_binderType_2022_, v_body_2023_, v_binderInfo_boxed_2025_);
return v_res_2026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE___override(lean_object* v_binderName_2027_, lean_object* v_binderType_2028_, lean_object* v_body_2029_, uint8_t v_binderInfo_2030_){
_start:
{
uint32_t v___x_2031_; uint64_t v___x_2032_; uint32_t v___x_2033_; uint32_t v___x_2034_; uint64_t v___x_2035_; uint32_t v___x_2036_; uint32_t v___x_2037_; uint8_t v___y_2039_; lean_object* v___y_2040_; uint8_t v___y_2041_; uint8_t v___y_2042_; uint32_t v___y_2043_; uint8_t v___y_2044_; lean_object* v___y_2048_; uint8_t v___y_2049_; uint8_t v___y_2050_; uint32_t v___y_2051_; uint8_t v___y_2052_; lean_object* v___y_2056_; uint8_t v___y_2057_; uint32_t v___y_2058_; uint8_t v___y_2059_; lean_object* v___y_2063_; uint32_t v___y_2064_; uint8_t v___y_2065_; lean_object* v___y_2069_; uint32_t v___y_2070_; lean_object* v___y_2076_; uint32_t v___x_2082_; lean_object* v___x_2083_; uint32_t v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; uint8_t v___x_2088_; 
v___x_2031_ = 31;
v___x_2032_ = lean_expr_data(v_binderType_2028_);
v___x_2033_ = lean_uint64_to_uint32(v___x_2032_);
v___x_2034_ = lean_uint32_mix_hash(v___x_2031_, v___x_2033_);
v___x_2035_ = lean_expr_data(v_body_2029_);
v___x_2036_ = lean_uint64_to_uint32(v___x_2035_);
v___x_2037_ = lean_uint32_mix_hash(v___x_2034_, v___x_2036_);
v___x_2082_ = l_Lean_Expr_Data_looseBVarRange(v___x_2032_);
v___x_2083_ = lean_uint32_to_nat(v___x_2082_);
v___x_2084_ = l_Lean_Expr_Data_looseBVarRange(v___x_2035_);
v___x_2085_ = lean_uint32_to_nat(v___x_2084_);
v___x_2086_ = lean_unsigned_to_nat(1u);
v___x_2087_ = lean_nat_sub(v___x_2085_, v___x_2086_);
lean_dec(v___x_2085_);
v___x_2088_ = lean_nat_dec_le(v___x_2083_, v___x_2087_);
if (v___x_2088_ == 0)
{
lean_dec(v___x_2087_);
v___y_2076_ = v___x_2083_;
goto v___jp_2075_;
}
else
{
lean_dec(v___x_2083_);
v___y_2076_ = v___x_2087_;
goto v___jp_2075_;
}
v___jp_2038_:
{
uint64_t v___x_2045_; lean_object* v___x_2046_; 
v___x_2045_ = lean_expr_mk_data(v___x_2037_, v___y_2040_, v___y_2043_, v___y_2041_, v___y_2042_, v___y_2039_, v___y_2044_);
v___x_2046_ = lean_alloc_ctor(7, 3, 9);
lean_ctor_set(v___x_2046_, 0, v_binderName_2027_);
lean_ctor_set(v___x_2046_, 1, v_binderType_2028_);
lean_ctor_set(v___x_2046_, 2, v_body_2029_);
lean_ctor_set_uint64(v___x_2046_, sizeof(void*)*3, v___x_2045_);
lean_ctor_set_uint8(v___x_2046_, sizeof(void*)*3 + 8, v_binderInfo_2030_);
return v___x_2046_;
}
v___jp_2047_:
{
uint8_t v___x_2053_; 
v___x_2053_ = l_Lean_Expr_Data_hasLevelParam(v___x_2032_);
if (v___x_2053_ == 0)
{
uint8_t v___x_2054_; 
v___x_2054_ = l_Lean_Expr_Data_hasLevelParam(v___x_2035_);
v___y_2039_ = v___y_2052_;
v___y_2040_ = v___y_2048_;
v___y_2041_ = v___y_2049_;
v___y_2042_ = v___y_2050_;
v___y_2043_ = v___y_2051_;
v___y_2044_ = v___x_2054_;
goto v___jp_2038_;
}
else
{
v___y_2039_ = v___y_2052_;
v___y_2040_ = v___y_2048_;
v___y_2041_ = v___y_2049_;
v___y_2042_ = v___y_2050_;
v___y_2043_ = v___y_2051_;
v___y_2044_ = v___x_2053_;
goto v___jp_2038_;
}
}
v___jp_2055_:
{
uint8_t v___x_2060_; 
v___x_2060_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2032_);
if (v___x_2060_ == 0)
{
uint8_t v___x_2061_; 
v___x_2061_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2035_);
v___y_2048_ = v___y_2056_;
v___y_2049_ = v___y_2057_;
v___y_2050_ = v___y_2059_;
v___y_2051_ = v___y_2058_;
v___y_2052_ = v___x_2061_;
goto v___jp_2047_;
}
else
{
v___y_2048_ = v___y_2056_;
v___y_2049_ = v___y_2057_;
v___y_2050_ = v___y_2059_;
v___y_2051_ = v___y_2058_;
v___y_2052_ = v___x_2060_;
goto v___jp_2047_;
}
}
v___jp_2062_:
{
uint8_t v___x_2066_; 
v___x_2066_ = l_Lean_Expr_Data_hasExprMVar(v___x_2032_);
if (v___x_2066_ == 0)
{
uint8_t v___x_2067_; 
v___x_2067_ = l_Lean_Expr_Data_hasExprMVar(v___x_2035_);
v___y_2056_ = v___y_2063_;
v___y_2057_ = v___y_2065_;
v___y_2058_ = v___y_2064_;
v___y_2059_ = v___x_2067_;
goto v___jp_2055_;
}
else
{
v___y_2056_ = v___y_2063_;
v___y_2057_ = v___y_2065_;
v___y_2058_ = v___y_2064_;
v___y_2059_ = v___x_2066_;
goto v___jp_2055_;
}
}
v___jp_2068_:
{
uint32_t v___x_2071_; uint32_t v___x_2072_; uint8_t v___x_2073_; 
v___x_2071_ = 1;
v___x_2072_ = lean_uint32_add(v___y_2070_, v___x_2071_);
v___x_2073_ = l_Lean_Expr_Data_hasFVar(v___x_2032_);
if (v___x_2073_ == 0)
{
uint8_t v___x_2074_; 
v___x_2074_ = l_Lean_Expr_Data_hasFVar(v___x_2035_);
v___y_2063_ = v___y_2069_;
v___y_2064_ = v___x_2072_;
v___y_2065_ = v___x_2074_;
goto v___jp_2062_;
}
else
{
v___y_2063_ = v___y_2069_;
v___y_2064_ = v___x_2072_;
v___y_2065_ = v___x_2073_;
goto v___jp_2062_;
}
}
v___jp_2075_:
{
uint8_t v___x_2077_; uint32_t v___x_2078_; uint8_t v___x_2079_; uint32_t v___x_2080_; uint8_t v___x_2081_; 
v___x_2077_ = l_Lean_Expr_Data_approxDepth(v___x_2032_);
v___x_2078_ = lean_uint8_to_uint32(v___x_2077_);
v___x_2079_ = l_Lean_Expr_Data_approxDepth(v___x_2035_);
v___x_2080_ = lean_uint8_to_uint32(v___x_2079_);
v___x_2081_ = lean_uint32_dec_le(v___x_2078_, v___x_2080_);
if (v___x_2081_ == 0)
{
v___y_2069_ = v___y_2076_;
v___y_2070_ = v___x_2078_;
goto v___jp_2068_;
}
else
{
v___y_2069_ = v___y_2076_;
v___y_2070_ = v___x_2080_;
goto v___jp_2068_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE___override___boxed(lean_object* v_binderName_2089_, lean_object* v_binderType_2090_, lean_object* v_body_2091_, lean_object* v_binderInfo_2092_){
_start:
{
uint8_t v_binderInfo_boxed_2093_; lean_object* v_res_2094_; 
v_binderInfo_boxed_2093_ = lean_unbox(v_binderInfo_2092_);
v_res_2094_ = l_Lean_Expr_forallE___override(v_binderName_2089_, v_binderType_2090_, v_body_2091_, v_binderInfo_boxed_2093_);
return v_res_2094_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE___override(lean_object* v_declName_2095_, lean_object* v_type_2096_, lean_object* v_value_2097_, lean_object* v_body_2098_, uint8_t v_nondep_2099_){
_start:
{
uint8_t v___y_2101_; uint32_t v___y_2102_; uint32_t v___y_2103_; uint8_t v___y_2104_; lean_object* v___y_2105_; uint8_t v___y_2106_; uint8_t v___y_2107_; uint8_t v___x_2110_; uint32_t v___y_2112_; uint32_t v___y_2113_; uint64_t v___y_2114_; uint8_t v___y_2115_; lean_object* v___y_2116_; uint64_t v___y_2117_; uint64_t v___y_2118_; uint8_t v___y_2119_; uint8_t v___y_2120_; uint32_t v___y_2125_; uint32_t v___y_2126_; uint64_t v___y_2127_; lean_object* v___y_2128_; uint64_t v___y_2129_; uint64_t v___y_2130_; uint8_t v___y_2131_; uint8_t v___y_2132_; uint32_t v___y_2137_; uint32_t v___y_2138_; uint64_t v___y_2139_; lean_object* v___y_2140_; uint64_t v___y_2141_; uint64_t v___y_2142_; uint8_t v___y_2143_; uint32_t v___y_2148_; uint64_t v___y_2149_; lean_object* v___y_2150_; uint64_t v___y_2151_; uint64_t v___y_2152_; uint32_t v___y_2153_; uint32_t v___y_2160_; uint64_t v___y_2161_; lean_object* v___y_2162_; uint64_t v___y_2163_; uint64_t v___y_2164_; uint32_t v___y_2165_; uint32_t v___y_2170_; uint64_t v___y_2171_; uint64_t v___y_2172_; uint64_t v___y_2173_; lean_object* v___y_2174_; uint32_t v___y_2181_; uint64_t v___y_2182_; uint64_t v___y_2183_; uint64_t v___y_2184_; lean_object* v___y_2185_; uint32_t v___y_2192_; 
v___x_2110_ = 1;
if (v_nondep_2099_ == 0)
{
uint32_t v___x_2207_; 
v___x_2207_ = 37;
v___y_2192_ = v___x_2207_;
goto v___jp_2191_;
}
else
{
uint32_t v___x_2208_; 
v___x_2208_ = 41;
v___y_2192_ = v___x_2208_;
goto v___jp_2191_;
}
v___jp_2100_:
{
uint64_t v___x_2108_; lean_object* v___x_2109_; 
v___x_2108_ = lean_expr_mk_data(v___y_2102_, v___y_2105_, v___y_2103_, v___y_2106_, v___y_2104_, v___y_2101_, v___y_2107_);
v___x_2109_ = lean_alloc_ctor(8, 4, 9);
lean_ctor_set(v___x_2109_, 0, v_declName_2095_);
lean_ctor_set(v___x_2109_, 1, v_type_2096_);
lean_ctor_set(v___x_2109_, 2, v_value_2097_);
lean_ctor_set(v___x_2109_, 3, v_body_2098_);
lean_ctor_set_uint64(v___x_2109_, sizeof(void*)*4, v___x_2108_);
lean_ctor_set_uint8(v___x_2109_, sizeof(void*)*4 + 8, v_nondep_2099_);
return v___x_2109_;
}
v___jp_2111_:
{
uint8_t v___x_2121_; 
v___x_2121_ = l_Lean_Expr_Data_hasLevelParam(v___y_2118_);
if (v___x_2121_ == 0)
{
uint8_t v___x_2122_; 
v___x_2122_ = l_Lean_Expr_Data_hasLevelParam(v___y_2114_);
if (v___x_2122_ == 0)
{
uint8_t v___x_2123_; 
v___x_2123_ = l_Lean_Expr_Data_hasLevelParam(v___y_2117_);
v___y_2101_ = v___y_2120_;
v___y_2102_ = v___y_2112_;
v___y_2103_ = v___y_2113_;
v___y_2104_ = v___y_2115_;
v___y_2105_ = v___y_2116_;
v___y_2106_ = v___y_2119_;
v___y_2107_ = v___x_2123_;
goto v___jp_2100_;
}
else
{
v___y_2101_ = v___y_2120_;
v___y_2102_ = v___y_2112_;
v___y_2103_ = v___y_2113_;
v___y_2104_ = v___y_2115_;
v___y_2105_ = v___y_2116_;
v___y_2106_ = v___y_2119_;
v___y_2107_ = v___x_2110_;
goto v___jp_2100_;
}
}
else
{
v___y_2101_ = v___y_2120_;
v___y_2102_ = v___y_2112_;
v___y_2103_ = v___y_2113_;
v___y_2104_ = v___y_2115_;
v___y_2105_ = v___y_2116_;
v___y_2106_ = v___y_2119_;
v___y_2107_ = v___x_2110_;
goto v___jp_2100_;
}
}
v___jp_2124_:
{
uint8_t v___x_2133_; 
v___x_2133_ = l_Lean_Expr_Data_hasLevelMVar(v___y_2130_);
if (v___x_2133_ == 0)
{
uint8_t v___x_2134_; 
v___x_2134_ = l_Lean_Expr_Data_hasLevelMVar(v___y_2127_);
if (v___x_2134_ == 0)
{
uint8_t v___x_2135_; 
v___x_2135_ = l_Lean_Expr_Data_hasLevelMVar(v___y_2129_);
v___y_2112_ = v___y_2125_;
v___y_2113_ = v___y_2126_;
v___y_2114_ = v___y_2127_;
v___y_2115_ = v___y_2132_;
v___y_2116_ = v___y_2128_;
v___y_2117_ = v___y_2129_;
v___y_2118_ = v___y_2130_;
v___y_2119_ = v___y_2131_;
v___y_2120_ = v___x_2135_;
goto v___jp_2111_;
}
else
{
v___y_2112_ = v___y_2125_;
v___y_2113_ = v___y_2126_;
v___y_2114_ = v___y_2127_;
v___y_2115_ = v___y_2132_;
v___y_2116_ = v___y_2128_;
v___y_2117_ = v___y_2129_;
v___y_2118_ = v___y_2130_;
v___y_2119_ = v___y_2131_;
v___y_2120_ = v___x_2110_;
goto v___jp_2111_;
}
}
else
{
v___y_2112_ = v___y_2125_;
v___y_2113_ = v___y_2126_;
v___y_2114_ = v___y_2127_;
v___y_2115_ = v___y_2132_;
v___y_2116_ = v___y_2128_;
v___y_2117_ = v___y_2129_;
v___y_2118_ = v___y_2130_;
v___y_2119_ = v___y_2131_;
v___y_2120_ = v___x_2110_;
goto v___jp_2111_;
}
}
v___jp_2136_:
{
uint8_t v___x_2144_; 
v___x_2144_ = l_Lean_Expr_Data_hasExprMVar(v___y_2142_);
if (v___x_2144_ == 0)
{
uint8_t v___x_2145_; 
v___x_2145_ = l_Lean_Expr_Data_hasExprMVar(v___y_2139_);
if (v___x_2145_ == 0)
{
uint8_t v___x_2146_; 
v___x_2146_ = l_Lean_Expr_Data_hasExprMVar(v___y_2141_);
v___y_2125_ = v___y_2137_;
v___y_2126_ = v___y_2138_;
v___y_2127_ = v___y_2139_;
v___y_2128_ = v___y_2140_;
v___y_2129_ = v___y_2141_;
v___y_2130_ = v___y_2142_;
v___y_2131_ = v___y_2143_;
v___y_2132_ = v___x_2146_;
goto v___jp_2124_;
}
else
{
v___y_2125_ = v___y_2137_;
v___y_2126_ = v___y_2138_;
v___y_2127_ = v___y_2139_;
v___y_2128_ = v___y_2140_;
v___y_2129_ = v___y_2141_;
v___y_2130_ = v___y_2142_;
v___y_2131_ = v___y_2143_;
v___y_2132_ = v___x_2110_;
goto v___jp_2124_;
}
}
else
{
v___y_2125_ = v___y_2137_;
v___y_2126_ = v___y_2138_;
v___y_2127_ = v___y_2139_;
v___y_2128_ = v___y_2140_;
v___y_2129_ = v___y_2141_;
v___y_2130_ = v___y_2142_;
v___y_2131_ = v___y_2143_;
v___y_2132_ = v___x_2110_;
goto v___jp_2124_;
}
}
v___jp_2147_:
{
uint32_t v___x_2154_; uint32_t v___x_2155_; uint8_t v___x_2156_; 
v___x_2154_ = 1;
v___x_2155_ = lean_uint32_add(v___y_2153_, v___x_2154_);
v___x_2156_ = l_Lean_Expr_Data_hasFVar(v___y_2152_);
if (v___x_2156_ == 0)
{
uint8_t v___x_2157_; 
v___x_2157_ = l_Lean_Expr_Data_hasFVar(v___y_2149_);
if (v___x_2157_ == 0)
{
uint8_t v___x_2158_; 
v___x_2158_ = l_Lean_Expr_Data_hasFVar(v___y_2151_);
v___y_2137_ = v___y_2148_;
v___y_2138_ = v___x_2155_;
v___y_2139_ = v___y_2149_;
v___y_2140_ = v___y_2150_;
v___y_2141_ = v___y_2151_;
v___y_2142_ = v___y_2152_;
v___y_2143_ = v___x_2158_;
goto v___jp_2136_;
}
else
{
v___y_2137_ = v___y_2148_;
v___y_2138_ = v___x_2155_;
v___y_2139_ = v___y_2149_;
v___y_2140_ = v___y_2150_;
v___y_2141_ = v___y_2151_;
v___y_2142_ = v___y_2152_;
v___y_2143_ = v___x_2110_;
goto v___jp_2136_;
}
}
else
{
v___y_2137_ = v___y_2148_;
v___y_2138_ = v___x_2155_;
v___y_2139_ = v___y_2149_;
v___y_2140_ = v___y_2150_;
v___y_2141_ = v___y_2151_;
v___y_2142_ = v___y_2152_;
v___y_2143_ = v___x_2110_;
goto v___jp_2136_;
}
}
v___jp_2159_:
{
uint8_t v___x_2166_; uint32_t v___x_2167_; uint8_t v___x_2168_; 
v___x_2166_ = l_Lean_Expr_Data_approxDepth(v___y_2163_);
v___x_2167_ = lean_uint8_to_uint32(v___x_2166_);
v___x_2168_ = lean_uint32_dec_le(v___y_2165_, v___x_2167_);
if (v___x_2168_ == 0)
{
v___y_2148_ = v___y_2160_;
v___y_2149_ = v___y_2161_;
v___y_2150_ = v___y_2162_;
v___y_2151_ = v___y_2163_;
v___y_2152_ = v___y_2164_;
v___y_2153_ = v___y_2165_;
goto v___jp_2147_;
}
else
{
v___y_2148_ = v___y_2160_;
v___y_2149_ = v___y_2161_;
v___y_2150_ = v___y_2162_;
v___y_2151_ = v___y_2163_;
v___y_2152_ = v___y_2164_;
v___y_2153_ = v___x_2167_;
goto v___jp_2147_;
}
}
v___jp_2169_:
{
uint8_t v___x_2175_; uint32_t v___x_2176_; uint8_t v___x_2177_; uint32_t v___x_2178_; uint8_t v___x_2179_; 
v___x_2175_ = l_Lean_Expr_Data_approxDepth(v___y_2173_);
v___x_2176_ = lean_uint8_to_uint32(v___x_2175_);
v___x_2177_ = l_Lean_Expr_Data_approxDepth(v___y_2171_);
v___x_2178_ = lean_uint8_to_uint32(v___x_2177_);
v___x_2179_ = lean_uint32_dec_le(v___x_2176_, v___x_2178_);
if (v___x_2179_ == 0)
{
v___y_2160_ = v___y_2170_;
v___y_2161_ = v___y_2171_;
v___y_2162_ = v___y_2174_;
v___y_2163_ = v___y_2172_;
v___y_2164_ = v___y_2173_;
v___y_2165_ = v___x_2176_;
goto v___jp_2159_;
}
else
{
v___y_2160_ = v___y_2170_;
v___y_2161_ = v___y_2171_;
v___y_2162_ = v___y_2174_;
v___y_2163_ = v___y_2172_;
v___y_2164_ = v___y_2173_;
v___y_2165_ = v___x_2178_;
goto v___jp_2159_;
}
}
v___jp_2180_:
{
uint32_t v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; uint8_t v___x_2190_; 
v___x_2186_ = l_Lean_Expr_Data_looseBVarRange(v___y_2183_);
v___x_2187_ = lean_uint32_to_nat(v___x_2186_);
v___x_2188_ = lean_unsigned_to_nat(1u);
v___x_2189_ = lean_nat_sub(v___x_2187_, v___x_2188_);
lean_dec(v___x_2187_);
v___x_2190_ = lean_nat_dec_le(v___y_2185_, v___x_2189_);
if (v___x_2190_ == 0)
{
lean_dec(v___x_2189_);
v___y_2170_ = v___y_2181_;
v___y_2171_ = v___y_2182_;
v___y_2172_ = v___y_2183_;
v___y_2173_ = v___y_2184_;
v___y_2174_ = v___y_2185_;
goto v___jp_2169_;
}
else
{
lean_dec(v___y_2185_);
v___y_2170_ = v___y_2181_;
v___y_2171_ = v___y_2182_;
v___y_2172_ = v___y_2183_;
v___y_2173_ = v___y_2184_;
v___y_2174_ = v___x_2189_;
goto v___jp_2169_;
}
}
v___jp_2191_:
{
uint64_t v___x_2193_; uint32_t v___x_2194_; uint32_t v___x_2195_; uint64_t v___x_2196_; uint32_t v___x_2197_; uint32_t v___x_2198_; uint64_t v___x_2199_; uint32_t v___x_2200_; uint32_t v___x_2201_; uint32_t v___x_2202_; lean_object* v___x_2203_; uint32_t v___x_2204_; lean_object* v___x_2205_; uint8_t v___x_2206_; 
v___x_2193_ = lean_expr_data(v_type_2096_);
v___x_2194_ = lean_uint64_to_uint32(v___x_2193_);
v___x_2195_ = lean_uint32_mix_hash(v___y_2192_, v___x_2194_);
v___x_2196_ = lean_expr_data(v_value_2097_);
v___x_2197_ = lean_uint64_to_uint32(v___x_2196_);
v___x_2198_ = lean_uint32_mix_hash(v___x_2195_, v___x_2197_);
v___x_2199_ = lean_expr_data(v_body_2098_);
v___x_2200_ = lean_uint64_to_uint32(v___x_2199_);
v___x_2201_ = lean_uint32_mix_hash(v___x_2198_, v___x_2200_);
v___x_2202_ = l_Lean_Expr_Data_looseBVarRange(v___x_2193_);
v___x_2203_ = lean_uint32_to_nat(v___x_2202_);
v___x_2204_ = l_Lean_Expr_Data_looseBVarRange(v___x_2196_);
v___x_2205_ = lean_uint32_to_nat(v___x_2204_);
v___x_2206_ = lean_nat_dec_le(v___x_2203_, v___x_2205_);
if (v___x_2206_ == 0)
{
lean_dec(v___x_2205_);
v___y_2181_ = v___x_2201_;
v___y_2182_ = v___x_2196_;
v___y_2183_ = v___x_2199_;
v___y_2184_ = v___x_2193_;
v___y_2185_ = v___x_2203_;
goto v___jp_2180_;
}
else
{
lean_dec(v___x_2203_);
v___y_2181_ = v___x_2201_;
v___y_2182_ = v___x_2196_;
v___y_2183_ = v___x_2199_;
v___y_2184_ = v___x_2193_;
v___y_2185_ = v___x_2205_;
goto v___jp_2180_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE___override___boxed(lean_object* v_declName_2209_, lean_object* v_type_2210_, lean_object* v_value_2211_, lean_object* v_body_2212_, lean_object* v_nondep_2213_){
_start:
{
uint8_t v_nondep_boxed_2214_; lean_object* v_res_2215_; 
v_nondep_boxed_2214_ = lean_unbox(v_nondep_2213_);
v_res_2215_ = l_Lean_Expr_letE___override(v_declName_2209_, v_type_2210_, v_value_2211_, v_body_2212_, v_nondep_boxed_2214_);
return v_res_2215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lit___override(lean_object* v_a_2216_){
_start:
{
uint64_t v___x_2217_; uint64_t v___x_2218_; uint64_t v___x_2219_; uint32_t v___x_2220_; lean_object* v___x_2221_; uint32_t v___x_2222_; uint8_t v___x_2223_; uint64_t v___x_2224_; lean_object* v___x_2225_; 
v___x_2217_ = 3ULL;
v___x_2218_ = l_Lean_Literal_hash(v_a_2216_);
v___x_2219_ = lean_uint64_mix_hash(v___x_2217_, v___x_2218_);
v___x_2220_ = lean_uint64_to_uint32(v___x_2219_);
v___x_2221_ = lean_unsigned_to_nat(0u);
v___x_2222_ = 0;
v___x_2223_ = 0;
v___x_2224_ = lean_expr_mk_data(v___x_2220_, v___x_2221_, v___x_2222_, v___x_2223_, v___x_2223_, v___x_2223_, v___x_2223_);
v___x_2225_ = lean_alloc_ctor(9, 1, 8);
lean_ctor_set(v___x_2225_, 0, v_a_2216_);
lean_ctor_set_uint64(v___x_2225_, sizeof(void*)*1, v___x_2224_);
return v___x_2225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdata___override(lean_object* v_data_2226_, lean_object* v_expr_2227_){
_start:
{
uint32_t v___x_2228_; uint64_t v___x_2229_; uint32_t v___x_2230_; uint32_t v___x_2231_; uint32_t v___x_2232_; lean_object* v___x_2233_; uint8_t v___x_2234_; uint32_t v___x_2235_; uint32_t v___x_2236_; uint32_t v___x_2237_; uint8_t v___x_2238_; uint8_t v___x_2239_; uint8_t v___x_2240_; uint8_t v___x_2241_; uint64_t v___x_2242_; lean_object* v___x_2243_; 
v___x_2228_ = 19;
v___x_2229_ = lean_expr_data(v_expr_2227_);
v___x_2230_ = lean_uint64_to_uint32(v___x_2229_);
v___x_2231_ = lean_uint32_mix_hash(v___x_2228_, v___x_2230_);
v___x_2232_ = l_Lean_Expr_Data_looseBVarRange(v___x_2229_);
v___x_2233_ = lean_uint32_to_nat(v___x_2232_);
v___x_2234_ = l_Lean_Expr_Data_approxDepth(v___x_2229_);
v___x_2235_ = lean_uint8_to_uint32(v___x_2234_);
v___x_2236_ = 1;
v___x_2237_ = lean_uint32_add(v___x_2235_, v___x_2236_);
v___x_2238_ = l_Lean_Expr_Data_hasFVar(v___x_2229_);
v___x_2239_ = l_Lean_Expr_Data_hasExprMVar(v___x_2229_);
v___x_2240_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2229_);
v___x_2241_ = l_Lean_Expr_Data_hasLevelParam(v___x_2229_);
v___x_2242_ = lean_expr_mk_data(v___x_2231_, v___x_2233_, v___x_2237_, v___x_2238_, v___x_2239_, v___x_2240_, v___x_2241_);
v___x_2243_ = lean_alloc_ctor(10, 2, 8);
lean_ctor_set(v___x_2243_, 0, v_data_2226_);
lean_ctor_set(v___x_2243_, 1, v_expr_2227_);
lean_ctor_set_uint64(v___x_2243_, sizeof(void*)*2, v___x_2242_);
return v___x_2243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_proj___override(lean_object* v_typeName_2244_, lean_object* v_idx_2245_, lean_object* v_struct_2246_){
_start:
{
uint64_t v___x_2247_; uint64_t v___y_2249_; 
v___x_2247_ = 23ULL;
if (lean_obj_tag(v_typeName_2244_) == 0)
{
uint64_t v___x_2269_; 
v___x_2269_ = 1723ULL;
v___y_2249_ = v___x_2269_;
goto v___jp_2248_;
}
else
{
uint64_t v_hash_2270_; 
v_hash_2270_ = lean_ctor_get_uint64(v_typeName_2244_, sizeof(void*)*2);
v___y_2249_ = v_hash_2270_;
goto v___jp_2248_;
}
v___jp_2248_:
{
uint64_t v___x_2250_; uint64_t v___x_2251_; uint64_t v___x_2252_; uint32_t v___x_2253_; uint64_t v___x_2254_; uint32_t v___x_2255_; uint32_t v___x_2256_; uint32_t v___x_2257_; lean_object* v___x_2258_; uint8_t v___x_2259_; uint32_t v___x_2260_; uint32_t v___x_2261_; uint32_t v___x_2262_; uint8_t v___x_2263_; uint8_t v___x_2264_; uint8_t v___x_2265_; uint8_t v___x_2266_; uint64_t v___x_2267_; lean_object* v___x_2268_; 
v___x_2250_ = lean_uint64_of_nat(v_idx_2245_);
v___x_2251_ = lean_uint64_mix_hash(v___y_2249_, v___x_2250_);
v___x_2252_ = lean_uint64_mix_hash(v___x_2247_, v___x_2251_);
v___x_2253_ = lean_uint64_to_uint32(v___x_2252_);
v___x_2254_ = lean_expr_data(v_struct_2246_);
v___x_2255_ = lean_uint64_to_uint32(v___x_2254_);
v___x_2256_ = lean_uint32_mix_hash(v___x_2253_, v___x_2255_);
v___x_2257_ = l_Lean_Expr_Data_looseBVarRange(v___x_2254_);
v___x_2258_ = lean_uint32_to_nat(v___x_2257_);
v___x_2259_ = l_Lean_Expr_Data_approxDepth(v___x_2254_);
v___x_2260_ = lean_uint8_to_uint32(v___x_2259_);
v___x_2261_ = 1;
v___x_2262_ = lean_uint32_add(v___x_2260_, v___x_2261_);
v___x_2263_ = l_Lean_Expr_Data_hasFVar(v___x_2254_);
v___x_2264_ = l_Lean_Expr_Data_hasExprMVar(v___x_2254_);
v___x_2265_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2254_);
v___x_2266_ = l_Lean_Expr_Data_hasLevelParam(v___x_2254_);
v___x_2267_ = lean_expr_mk_data(v___x_2256_, v___x_2258_, v___x_2262_, v___x_2263_, v___x_2264_, v___x_2265_, v___x_2266_);
v___x_2268_ = lean_alloc_ctor(11, 3, 8);
lean_ctor_set(v___x_2268_, 0, v_typeName_2244_);
lean_ctor_set(v___x_2268_, 1, v_idx_2245_);
lean_ctor_set(v___x_2268_, 2, v_struct_2246_);
lean_ctor_set_uint64(v___x_2268_, sizeof(void*)*3, v___x_2267_);
return v___x_2268_;
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Expr_const___override_spec__5(lean_object* v_x_2271_){
_start:
{
if (lean_obj_tag(v_x_2271_) == 0)
{
uint8_t v___x_2272_; 
v___x_2272_ = 0;
return v___x_2272_;
}
else
{
lean_object* v_head_2273_; lean_object* v_tail_2274_; uint8_t v___x_2275_; 
v_head_2273_ = lean_ctor_get(v_x_2271_, 0);
v_tail_2274_ = lean_ctor_get(v_x_2271_, 1);
v___x_2275_ = l_Lean_Level_hasMVar(v_head_2273_);
if (v___x_2275_ == 0)
{
v_x_2271_ = v_tail_2274_;
goto _start;
}
else
{
return v___x_2275_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Expr_const___override_spec__5___boxed(lean_object* v_x_2277_){
_start:
{
uint8_t v_res_2278_; lean_object* v_r_2279_; 
v_res_2278_ = l_List_any___at___00Lean_Expr_const___override_spec__5(v_x_2277_);
lean_dec(v_x_2277_);
v_r_2279_ = lean_box(v_res_2278_);
return v_r_2279_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Expr_const___override_spec__6(lean_object* v_x_2280_){
_start:
{
if (lean_obj_tag(v_x_2280_) == 0)
{
uint8_t v___x_2281_; 
v___x_2281_ = 0;
return v___x_2281_;
}
else
{
lean_object* v_head_2282_; lean_object* v_tail_2283_; uint8_t v___x_2284_; 
v_head_2282_ = lean_ctor_get(v_x_2280_, 0);
v_tail_2283_ = lean_ctor_get(v_x_2280_, 1);
v___x_2284_ = l_Lean_Level_hasParam(v_head_2282_);
if (v___x_2284_ == 0)
{
v_x_2280_ = v_tail_2283_;
goto _start;
}
else
{
return v___x_2284_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Expr_const___override_spec__6___boxed(lean_object* v_x_2286_){
_start:
{
uint8_t v_res_2287_; lean_object* v_r_2288_; 
v_res_2287_ = l_List_any___at___00Lean_Expr_const___override_spec__6(v_x_2286_);
lean_dec(v_x_2286_);
v_r_2288_ = lean_box(v_res_2287_);
return v_r_2288_;
}
}
LEAN_EXPORT uint64_t l_List_foldl___at___00Lean_Expr_const___override_spec__4(uint64_t v_x_2289_, lean_object* v_x_2290_){
_start:
{
if (lean_obj_tag(v_x_2290_) == 0)
{
return v_x_2289_;
}
else
{
lean_object* v_head_2291_; lean_object* v_tail_2292_; uint64_t v___x_2293_; uint64_t v___x_2294_; 
v_head_2291_ = lean_ctor_get(v_x_2290_, 0);
v_tail_2292_ = lean_ctor_get(v_x_2290_, 1);
v___x_2293_ = l_Lean_Level_hash(v_head_2291_);
v___x_2294_ = lean_uint64_mix_hash(v_x_2289_, v___x_2293_);
v_x_2289_ = v___x_2294_;
v_x_2290_ = v_tail_2292_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Expr_const___override_spec__4___boxed(lean_object* v_x_2296_, lean_object* v_x_2297_){
_start:
{
uint64_t v_x_1721__boxed_2298_; uint64_t v_res_2299_; lean_object* v_r_2300_; 
v_x_1721__boxed_2298_ = lean_unbox_uint64(v_x_2296_);
lean_dec_ref(v_x_2296_);
v_res_2299_ = l_List_foldl___at___00Lean_Expr_const___override_spec__4(v_x_1721__boxed_2298_, v_x_2297_);
lean_dec(v_x_2297_);
v_r_2300_ = lean_box_uint64(v_res_2299_);
return v_r_2300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_const___override(lean_object* v_declName_2301_, lean_object* v_us_2302_){
_start:
{
uint64_t v___x_2303_; uint64_t v___y_2305_; 
v___x_2303_ = 5ULL;
if (lean_obj_tag(v_declName_2301_) == 0)
{
uint64_t v___x_2318_; 
v___x_2318_ = 1723ULL;
v___y_2305_ = v___x_2318_;
goto v___jp_2304_;
}
else
{
uint64_t v_hash_2319_; 
v_hash_2319_ = lean_ctor_get_uint64(v_declName_2301_, sizeof(void*)*2);
v___y_2305_ = v_hash_2319_;
goto v___jp_2304_;
}
v___jp_2304_:
{
uint64_t v___x_2306_; uint64_t v___x_2307_; uint64_t v___x_2308_; uint64_t v___x_2309_; uint32_t v___x_2310_; lean_object* v___x_2311_; uint32_t v___x_2312_; uint8_t v___x_2313_; uint8_t v___x_2314_; uint8_t v___x_2315_; uint64_t v___x_2316_; lean_object* v___x_2317_; 
v___x_2306_ = 7ULL;
v___x_2307_ = l_List_foldl___at___00Lean_Expr_const___override_spec__4(v___x_2306_, v_us_2302_);
v___x_2308_ = lean_uint64_mix_hash(v___y_2305_, v___x_2307_);
v___x_2309_ = lean_uint64_mix_hash(v___x_2303_, v___x_2308_);
v___x_2310_ = lean_uint64_to_uint32(v___x_2309_);
v___x_2311_ = lean_unsigned_to_nat(0u);
v___x_2312_ = 0;
v___x_2313_ = 0;
v___x_2314_ = l_List_any___at___00Lean_Expr_const___override_spec__5(v_us_2302_);
v___x_2315_ = l_List_any___at___00Lean_Expr_const___override_spec__6(v_us_2302_);
v___x_2316_ = lean_expr_mk_data(v___x_2310_, v___x_2311_, v___x_2312_, v___x_2313_, v___x_2313_, v___x_2314_, v___x_2315_);
v___x_2317_ = lean_alloc_ctor(4, 2, 8);
lean_ctor_set(v___x_2317_, 0, v_declName_2301_);
lean_ctor_set(v___x_2317_, 1, v_us_2302_);
lean_ctor_set_uint64(v___x_2317_, sizeof(void*)*2, v___x_2316_);
return v___x_2317_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(lean_object* v___y_2320_){
_start:
{
lean_object* v___x_2321_; lean_object* v___x_2322_; 
v___x_2321_ = lean_unsigned_to_nat(0u);
v___x_2322_ = l_Lean_instReprLevel_repr(v___y_2320_, v___x_2321_);
return v___x_2322_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_2323_, lean_object* v_x_2324_, lean_object* v_x_2325_){
_start:
{
if (lean_obj_tag(v_x_2325_) == 0)
{
lean_dec(v_x_2323_);
return v_x_2324_;
}
else
{
lean_object* v_head_2326_; lean_object* v_tail_2327_; lean_object* v___x_2329_; uint8_t v_isShared_2330_; uint8_t v_isSharedCheck_2338_; 
v_head_2326_ = lean_ctor_get(v_x_2325_, 0);
v_tail_2327_ = lean_ctor_get(v_x_2325_, 1);
v_isSharedCheck_2338_ = !lean_is_exclusive(v_x_2325_);
if (v_isSharedCheck_2338_ == 0)
{
v___x_2329_ = v_x_2325_;
v_isShared_2330_ = v_isSharedCheck_2338_;
goto v_resetjp_2328_;
}
else
{
lean_inc(v_tail_2327_);
lean_inc(v_head_2326_);
lean_dec(v_x_2325_);
v___x_2329_ = lean_box(0);
v_isShared_2330_ = v_isSharedCheck_2338_;
goto v_resetjp_2328_;
}
v_resetjp_2328_:
{
lean_object* v___x_2332_; 
lean_inc(v_x_2323_);
if (v_isShared_2330_ == 0)
{
lean_ctor_set_tag(v___x_2329_, 5);
lean_ctor_set(v___x_2329_, 1, v_x_2323_);
lean_ctor_set(v___x_2329_, 0, v_x_2324_);
v___x_2332_ = v___x_2329_;
goto v_reusejp_2331_;
}
else
{
lean_object* v_reuseFailAlloc_2337_; 
v_reuseFailAlloc_2337_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2337_, 0, v_x_2324_);
lean_ctor_set(v_reuseFailAlloc_2337_, 1, v_x_2323_);
v___x_2332_ = v_reuseFailAlloc_2337_;
goto v_reusejp_2331_;
}
v_reusejp_2331_:
{
lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; 
v___x_2333_ = lean_unsigned_to_nat(0u);
v___x_2334_ = l_Lean_instReprLevel_repr(v_head_2326_, v___x_2333_);
v___x_2335_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2335_, 0, v___x_2332_);
lean_ctor_set(v___x_2335_, 1, v___x_2334_);
v_x_2324_ = v___x_2335_;
v_x_2325_ = v_tail_2327_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1(lean_object* v_x_2339_, lean_object* v_x_2340_, lean_object* v_x_2341_){
_start:
{
if (lean_obj_tag(v_x_2341_) == 0)
{
lean_dec(v_x_2339_);
return v_x_2340_;
}
else
{
lean_object* v_head_2342_; lean_object* v_tail_2343_; lean_object* v___x_2345_; uint8_t v_isShared_2346_; uint8_t v_isSharedCheck_2354_; 
v_head_2342_ = lean_ctor_get(v_x_2341_, 0);
v_tail_2343_ = lean_ctor_get(v_x_2341_, 1);
v_isSharedCheck_2354_ = !lean_is_exclusive(v_x_2341_);
if (v_isSharedCheck_2354_ == 0)
{
v___x_2345_ = v_x_2341_;
v_isShared_2346_ = v_isSharedCheck_2354_;
goto v_resetjp_2344_;
}
else
{
lean_inc(v_tail_2343_);
lean_inc(v_head_2342_);
lean_dec(v_x_2341_);
v___x_2345_ = lean_box(0);
v_isShared_2346_ = v_isSharedCheck_2354_;
goto v_resetjp_2344_;
}
v_resetjp_2344_:
{
lean_object* v___x_2348_; 
lean_inc(v_x_2339_);
if (v_isShared_2346_ == 0)
{
lean_ctor_set_tag(v___x_2345_, 5);
lean_ctor_set(v___x_2345_, 1, v_x_2339_);
lean_ctor_set(v___x_2345_, 0, v_x_2340_);
v___x_2348_ = v___x_2345_;
goto v_reusejp_2347_;
}
else
{
lean_object* v_reuseFailAlloc_2353_; 
v_reuseFailAlloc_2353_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2353_, 0, v_x_2340_);
lean_ctor_set(v_reuseFailAlloc_2353_, 1, v_x_2339_);
v___x_2348_ = v_reuseFailAlloc_2353_;
goto v_reusejp_2347_;
}
v_reusejp_2347_:
{
lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; 
v___x_2349_ = lean_unsigned_to_nat(0u);
v___x_2350_ = l_Lean_instReprLevel_repr(v_head_2342_, v___x_2349_);
v___x_2351_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2351_, 0, v___x_2348_);
lean_ctor_set(v___x_2351_, 1, v___x_2350_);
v___x_2352_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1_spec__3(v_x_2339_, v___x_2351_, v_tail_2343_);
return v___x_2352_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0(lean_object* v_x_2355_, lean_object* v_x_2356_){
_start:
{
if (lean_obj_tag(v_x_2355_) == 0)
{
lean_object* v___x_2357_; 
lean_dec(v_x_2356_);
v___x_2357_ = lean_box(0);
return v___x_2357_;
}
else
{
lean_object* v_tail_2358_; 
v_tail_2358_ = lean_ctor_get(v_x_2355_, 1);
if (lean_obj_tag(v_tail_2358_) == 0)
{
lean_object* v_head_2359_; lean_object* v___x_2360_; 
lean_dec(v_x_2356_);
v_head_2359_ = lean_ctor_get(v_x_2355_, 0);
lean_inc(v_head_2359_);
lean_dec_ref_known(v_x_2355_, 2);
v___x_2360_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(v_head_2359_);
return v___x_2360_;
}
else
{
lean_object* v_head_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; 
lean_inc_ref(v_tail_2358_);
v_head_2361_ = lean_ctor_get(v_x_2355_, 0);
lean_inc(v_head_2361_);
lean_dec_ref_known(v_x_2355_, 2);
v___x_2362_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(v_head_2361_);
v___x_2363_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1(v_x_2356_, v___x_2362_, v_tail_2358_);
return v___x_2363_;
}
}
}
}
static lean_object* _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_2375_; lean_object* v___x_2376_; 
v___x_2375_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__2));
v___x_2376_ = lean_string_length(v___x_2375_);
return v___x_2376_;
}
}
static lean_object* _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_2377_; lean_object* v___x_2378_; 
v___x_2377_ = lean_obj_once(&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7, &l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7_once, _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7);
v___x_2378_ = lean_nat_to_int(v___x_2377_);
return v___x_2378_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(lean_object* v_a_2383_){
_start:
{
if (lean_obj_tag(v_a_2383_) == 0)
{
lean_object* v___x_2384_; 
v___x_2384_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__1));
return v___x_2384_;
}
else
{
lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; uint8_t v___x_2393_; lean_object* v___x_2394_; 
v___x_2385_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__5));
v___x_2386_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0(v_a_2383_, v___x_2385_);
v___x_2387_ = lean_obj_once(&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8, &l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8_once, _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8);
v___x_2388_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__9));
v___x_2389_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2389_, 0, v___x_2388_);
lean_ctor_set(v___x_2389_, 1, v___x_2386_);
v___x_2390_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__10));
v___x_2391_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2391_, 0, v___x_2389_);
lean_ctor_set(v___x_2391_, 1, v___x_2390_);
v___x_2392_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2392_, 0, v___x_2387_);
lean_ctor_set(v___x_2392_, 1, v___x_2391_);
v___x_2393_ = 0;
v___x_2394_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2394_, 0, v___x_2392_);
lean_ctor_set_uint8(v___x_2394_, sizeof(void*)*1, v___x_2393_);
return v___x_2394_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprExpr_repr(lean_object* v_x_2467_, lean_object* v_prec_2468_){
_start:
{
switch(lean_obj_tag(v_x_2467_))
{
case 0:
{
lean_object* v_deBruijnIndex_2469_; lean_object* v___y_2471_; lean_object* v___x_2480_; uint8_t v___x_2481_; 
v_deBruijnIndex_2469_ = lean_ctor_get(v_x_2467_, 0);
lean_inc(v_deBruijnIndex_2469_);
lean_dec_ref_known(v_x_2467_, 1);
v___x_2480_ = lean_unsigned_to_nat(1024u);
v___x_2481_ = lean_nat_dec_le(v___x_2480_, v_prec_2468_);
if (v___x_2481_ == 0)
{
lean_object* v___x_2482_; 
v___x_2482_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2471_ = v___x_2482_;
goto v___jp_2470_;
}
else
{
lean_object* v___x_2483_; 
v___x_2483_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2471_ = v___x_2483_;
goto v___jp_2470_;
}
v___jp_2470_:
{
lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; uint8_t v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; 
v___x_2472_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__2));
v___x_2473_ = l_Nat_reprFast(v_deBruijnIndex_2469_);
lean_dec(v_deBruijnIndex_2469_);
v___x_2474_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2474_, 0, v___x_2473_);
v___x_2475_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2472_);
lean_ctor_set(v___x_2475_, 1, v___x_2474_);
lean_inc(v___y_2471_);
v___x_2476_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2476_, 0, v___y_2471_);
lean_ctor_set(v___x_2476_, 1, v___x_2475_);
v___x_2477_ = 0;
v___x_2478_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2478_, 0, v___x_2476_);
lean_ctor_set_uint8(v___x_2478_, sizeof(void*)*1, v___x_2477_);
v___x_2479_ = l_Repr_addAppParen(v___x_2478_, v_prec_2468_);
return v___x_2479_;
}
}
case 1:
{
lean_object* v_fvarId_2484_; lean_object* v___y_2486_; lean_object* v___x_2495_; uint8_t v___x_2496_; 
v_fvarId_2484_ = lean_ctor_get(v_x_2467_, 0);
lean_inc(v_fvarId_2484_);
lean_dec_ref_known(v_x_2467_, 1);
v___x_2495_ = lean_unsigned_to_nat(1024u);
v___x_2496_ = lean_nat_dec_le(v___x_2495_, v_prec_2468_);
if (v___x_2496_ == 0)
{
lean_object* v___x_2497_; 
v___x_2497_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2486_ = v___x_2497_;
goto v___jp_2485_;
}
else
{
lean_object* v___x_2498_; 
v___x_2498_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2486_ = v___x_2498_;
goto v___jp_2485_;
}
v___jp_2485_:
{
lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; uint8_t v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; 
v___x_2487_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__5));
v___x_2488_ = lean_unsigned_to_nat(1024u);
v___x_2489_ = l_Lean_Name_reprPrec(v_fvarId_2484_, v___x_2488_);
v___x_2490_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2490_, 0, v___x_2487_);
lean_ctor_set(v___x_2490_, 1, v___x_2489_);
lean_inc(v___y_2486_);
v___x_2491_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2491_, 0, v___y_2486_);
lean_ctor_set(v___x_2491_, 1, v___x_2490_);
v___x_2492_ = 0;
v___x_2493_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2493_, 0, v___x_2491_);
lean_ctor_set_uint8(v___x_2493_, sizeof(void*)*1, v___x_2492_);
v___x_2494_ = l_Repr_addAppParen(v___x_2493_, v_prec_2468_);
return v___x_2494_;
}
}
case 2:
{
lean_object* v_mvarId_2499_; lean_object* v___y_2501_; lean_object* v___x_2510_; uint8_t v___x_2511_; 
v_mvarId_2499_ = lean_ctor_get(v_x_2467_, 0);
lean_inc(v_mvarId_2499_);
lean_dec_ref_known(v_x_2467_, 1);
v___x_2510_ = lean_unsigned_to_nat(1024u);
v___x_2511_ = lean_nat_dec_le(v___x_2510_, v_prec_2468_);
if (v___x_2511_ == 0)
{
lean_object* v___x_2512_; 
v___x_2512_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2501_ = v___x_2512_;
goto v___jp_2500_;
}
else
{
lean_object* v___x_2513_; 
v___x_2513_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2501_ = v___x_2513_;
goto v___jp_2500_;
}
v___jp_2500_:
{
lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; uint8_t v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; 
v___x_2502_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__8));
v___x_2503_ = lean_unsigned_to_nat(1024u);
v___x_2504_ = l_Lean_Name_reprPrec(v_mvarId_2499_, v___x_2503_);
v___x_2505_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2505_, 0, v___x_2502_);
lean_ctor_set(v___x_2505_, 1, v___x_2504_);
lean_inc(v___y_2501_);
v___x_2506_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2506_, 0, v___y_2501_);
lean_ctor_set(v___x_2506_, 1, v___x_2505_);
v___x_2507_ = 0;
v___x_2508_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2508_, 0, v___x_2506_);
lean_ctor_set_uint8(v___x_2508_, sizeof(void*)*1, v___x_2507_);
v___x_2509_ = l_Repr_addAppParen(v___x_2508_, v_prec_2468_);
return v___x_2509_;
}
}
case 3:
{
lean_object* v_u_2514_; lean_object* v___y_2516_; lean_object* v___x_2525_; uint8_t v___x_2526_; 
v_u_2514_ = lean_ctor_get(v_x_2467_, 0);
lean_inc(v_u_2514_);
lean_dec_ref_known(v_x_2467_, 1);
v___x_2525_ = lean_unsigned_to_nat(1024u);
v___x_2526_ = lean_nat_dec_le(v___x_2525_, v_prec_2468_);
if (v___x_2526_ == 0)
{
lean_object* v___x_2527_; 
v___x_2527_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2516_ = v___x_2527_;
goto v___jp_2515_;
}
else
{
lean_object* v___x_2528_; 
v___x_2528_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2516_ = v___x_2528_;
goto v___jp_2515_;
}
v___jp_2515_:
{
lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; uint8_t v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; 
v___x_2517_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__11));
v___x_2518_ = lean_unsigned_to_nat(1024u);
v___x_2519_ = l_Lean_instReprLevel_repr(v_u_2514_, v___x_2518_);
v___x_2520_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2520_, 0, v___x_2517_);
lean_ctor_set(v___x_2520_, 1, v___x_2519_);
lean_inc(v___y_2516_);
v___x_2521_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2521_, 0, v___y_2516_);
lean_ctor_set(v___x_2521_, 1, v___x_2520_);
v___x_2522_ = 0;
v___x_2523_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2523_, 0, v___x_2521_);
lean_ctor_set_uint8(v___x_2523_, sizeof(void*)*1, v___x_2522_);
v___x_2524_ = l_Repr_addAppParen(v___x_2523_, v_prec_2468_);
return v___x_2524_;
}
}
case 4:
{
lean_object* v_declName_2529_; lean_object* v_us_2530_; lean_object* v___y_2532_; lean_object* v___x_2545_; uint8_t v___x_2546_; 
v_declName_2529_ = lean_ctor_get(v_x_2467_, 0);
lean_inc(v_declName_2529_);
v_us_2530_ = lean_ctor_get(v_x_2467_, 1);
lean_inc(v_us_2530_);
lean_dec_ref_known(v_x_2467_, 2);
v___x_2545_ = lean_unsigned_to_nat(1024u);
v___x_2546_ = lean_nat_dec_le(v___x_2545_, v_prec_2468_);
if (v___x_2546_ == 0)
{
lean_object* v___x_2547_; 
v___x_2547_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2532_ = v___x_2547_;
goto v___jp_2531_;
}
else
{
lean_object* v___x_2548_; 
v___x_2548_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2532_ = v___x_2548_;
goto v___jp_2531_;
}
v___jp_2531_:
{
lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; uint8_t v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; 
v___x_2533_ = lean_box(1);
v___x_2534_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__14));
v___x_2535_ = lean_unsigned_to_nat(1024u);
v___x_2536_ = l_Lean_Name_reprPrec(v_declName_2529_, v___x_2535_);
v___x_2537_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2537_, 0, v___x_2534_);
lean_ctor_set(v___x_2537_, 1, v___x_2536_);
v___x_2538_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2538_, 0, v___x_2537_);
lean_ctor_set(v___x_2538_, 1, v___x_2533_);
v___x_2539_ = l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(v_us_2530_);
v___x_2540_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2540_, 0, v___x_2538_);
lean_ctor_set(v___x_2540_, 1, v___x_2539_);
lean_inc(v___y_2532_);
v___x_2541_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2541_, 0, v___y_2532_);
lean_ctor_set(v___x_2541_, 1, v___x_2540_);
v___x_2542_ = 0;
v___x_2543_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2543_, 0, v___x_2541_);
lean_ctor_set_uint8(v___x_2543_, sizeof(void*)*1, v___x_2542_);
v___x_2544_ = l_Repr_addAppParen(v___x_2543_, v_prec_2468_);
return v___x_2544_;
}
}
case 5:
{
lean_object* v_fn_2549_; lean_object* v_arg_2550_; lean_object* v___x_2551_; lean_object* v___y_2553_; uint8_t v___x_2565_; 
v_fn_2549_ = lean_ctor_get(v_x_2467_, 0);
lean_inc_ref(v_fn_2549_);
v_arg_2550_ = lean_ctor_get(v_x_2467_, 1);
lean_inc_ref(v_arg_2550_);
lean_dec_ref_known(v_x_2467_, 2);
v___x_2551_ = lean_unsigned_to_nat(1024u);
v___x_2565_ = lean_nat_dec_le(v___x_2551_, v_prec_2468_);
if (v___x_2565_ == 0)
{
lean_object* v___x_2566_; 
v___x_2566_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2553_ = v___x_2566_;
goto v___jp_2552_;
}
else
{
lean_object* v___x_2567_; 
v___x_2567_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2553_ = v___x_2567_;
goto v___jp_2552_;
}
v___jp_2552_:
{
lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; uint8_t v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; 
v___x_2554_ = lean_box(1);
v___x_2555_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__17));
v___x_2556_ = l_Lean_instReprExpr_repr(v_fn_2549_, v___x_2551_);
v___x_2557_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2557_, 0, v___x_2555_);
lean_ctor_set(v___x_2557_, 1, v___x_2556_);
v___x_2558_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2558_, 0, v___x_2557_);
lean_ctor_set(v___x_2558_, 1, v___x_2554_);
v___x_2559_ = l_Lean_instReprExpr_repr(v_arg_2550_, v___x_2551_);
v___x_2560_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2560_, 0, v___x_2558_);
lean_ctor_set(v___x_2560_, 1, v___x_2559_);
lean_inc(v___y_2553_);
v___x_2561_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2561_, 0, v___y_2553_);
lean_ctor_set(v___x_2561_, 1, v___x_2560_);
v___x_2562_ = 0;
v___x_2563_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2563_, 0, v___x_2561_);
lean_ctor_set_uint8(v___x_2563_, sizeof(void*)*1, v___x_2562_);
v___x_2564_ = l_Repr_addAppParen(v___x_2563_, v_prec_2468_);
return v___x_2564_;
}
}
case 6:
{
lean_object* v_binderName_2568_; lean_object* v_binderType_2569_; lean_object* v_body_2570_; uint8_t v_binderInfo_2571_; lean_object* v___x_2572_; lean_object* v___y_2574_; uint8_t v___x_2592_; 
v_binderName_2568_ = lean_ctor_get(v_x_2467_, 0);
lean_inc(v_binderName_2568_);
v_binderType_2569_ = lean_ctor_get(v_x_2467_, 1);
lean_inc_ref(v_binderType_2569_);
v_body_2570_ = lean_ctor_get(v_x_2467_, 2);
lean_inc_ref(v_body_2570_);
v_binderInfo_2571_ = lean_ctor_get_uint8(v_x_2467_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_2467_, 3);
v___x_2572_ = lean_unsigned_to_nat(1024u);
v___x_2592_ = lean_nat_dec_le(v___x_2572_, v_prec_2468_);
if (v___x_2592_ == 0)
{
lean_object* v___x_2593_; 
v___x_2593_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2574_ = v___x_2593_;
goto v___jp_2573_;
}
else
{
lean_object* v___x_2594_; 
v___x_2594_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2574_ = v___x_2594_;
goto v___jp_2573_;
}
v___jp_2573_:
{
lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; uint8_t v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; 
v___x_2575_ = lean_box(1);
v___x_2576_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__20));
v___x_2577_ = l_Lean_Name_reprPrec(v_binderName_2568_, v___x_2572_);
v___x_2578_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2578_, 0, v___x_2576_);
lean_ctor_set(v___x_2578_, 1, v___x_2577_);
v___x_2579_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2579_, 0, v___x_2578_);
lean_ctor_set(v___x_2579_, 1, v___x_2575_);
v___x_2580_ = l_Lean_instReprExpr_repr(v_binderType_2569_, v___x_2572_);
v___x_2581_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2581_, 0, v___x_2579_);
lean_ctor_set(v___x_2581_, 1, v___x_2580_);
v___x_2582_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2582_, 0, v___x_2581_);
lean_ctor_set(v___x_2582_, 1, v___x_2575_);
v___x_2583_ = l_Lean_instReprExpr_repr(v_body_2570_, v___x_2572_);
v___x_2584_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2584_, 0, v___x_2582_);
lean_ctor_set(v___x_2584_, 1, v___x_2583_);
v___x_2585_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2585_, 0, v___x_2584_);
lean_ctor_set(v___x_2585_, 1, v___x_2575_);
v___x_2586_ = l_Lean_instReprBinderInfo_repr(v_binderInfo_2571_, v___x_2572_);
v___x_2587_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2587_, 0, v___x_2585_);
lean_ctor_set(v___x_2587_, 1, v___x_2586_);
lean_inc(v___y_2574_);
v___x_2588_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2588_, 0, v___y_2574_);
lean_ctor_set(v___x_2588_, 1, v___x_2587_);
v___x_2589_ = 0;
v___x_2590_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2590_, 0, v___x_2588_);
lean_ctor_set_uint8(v___x_2590_, sizeof(void*)*1, v___x_2589_);
v___x_2591_ = l_Repr_addAppParen(v___x_2590_, v_prec_2468_);
return v___x_2591_;
}
}
case 7:
{
lean_object* v_binderName_2595_; lean_object* v_binderType_2596_; lean_object* v_body_2597_; uint8_t v_binderInfo_2598_; lean_object* v___x_2599_; lean_object* v___y_2601_; uint8_t v___x_2619_; 
v_binderName_2595_ = lean_ctor_get(v_x_2467_, 0);
lean_inc(v_binderName_2595_);
v_binderType_2596_ = lean_ctor_get(v_x_2467_, 1);
lean_inc_ref(v_binderType_2596_);
v_body_2597_ = lean_ctor_get(v_x_2467_, 2);
lean_inc_ref(v_body_2597_);
v_binderInfo_2598_ = lean_ctor_get_uint8(v_x_2467_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_2467_, 3);
v___x_2599_ = lean_unsigned_to_nat(1024u);
v___x_2619_ = lean_nat_dec_le(v___x_2599_, v_prec_2468_);
if (v___x_2619_ == 0)
{
lean_object* v___x_2620_; 
v___x_2620_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2601_ = v___x_2620_;
goto v___jp_2600_;
}
else
{
lean_object* v___x_2621_; 
v___x_2621_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2601_ = v___x_2621_;
goto v___jp_2600_;
}
v___jp_2600_:
{
lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; uint8_t v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; 
v___x_2602_ = lean_box(1);
v___x_2603_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__23));
v___x_2604_ = l_Lean_Name_reprPrec(v_binderName_2595_, v___x_2599_);
v___x_2605_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2605_, 0, v___x_2603_);
lean_ctor_set(v___x_2605_, 1, v___x_2604_);
v___x_2606_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2606_, 0, v___x_2605_);
lean_ctor_set(v___x_2606_, 1, v___x_2602_);
v___x_2607_ = l_Lean_instReprExpr_repr(v_binderType_2596_, v___x_2599_);
v___x_2608_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2608_, 0, v___x_2606_);
lean_ctor_set(v___x_2608_, 1, v___x_2607_);
v___x_2609_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2609_, 0, v___x_2608_);
lean_ctor_set(v___x_2609_, 1, v___x_2602_);
v___x_2610_ = l_Lean_instReprExpr_repr(v_body_2597_, v___x_2599_);
v___x_2611_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2611_, 0, v___x_2609_);
lean_ctor_set(v___x_2611_, 1, v___x_2610_);
v___x_2612_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2612_, 0, v___x_2611_);
lean_ctor_set(v___x_2612_, 1, v___x_2602_);
v___x_2613_ = l_Lean_instReprBinderInfo_repr(v_binderInfo_2598_, v___x_2599_);
v___x_2614_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2614_, 0, v___x_2612_);
lean_ctor_set(v___x_2614_, 1, v___x_2613_);
lean_inc(v___y_2601_);
v___x_2615_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2615_, 0, v___y_2601_);
lean_ctor_set(v___x_2615_, 1, v___x_2614_);
v___x_2616_ = 0;
v___x_2617_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2617_, 0, v___x_2615_);
lean_ctor_set_uint8(v___x_2617_, sizeof(void*)*1, v___x_2616_);
v___x_2618_ = l_Repr_addAppParen(v___x_2617_, v_prec_2468_);
return v___x_2618_;
}
}
case 8:
{
lean_object* v_declName_2622_; lean_object* v_type_2623_; lean_object* v_value_2624_; lean_object* v_body_2625_; uint8_t v_nondep_2626_; lean_object* v___x_2627_; lean_object* v___y_2629_; uint8_t v___x_2650_; 
v_declName_2622_ = lean_ctor_get(v_x_2467_, 0);
lean_inc(v_declName_2622_);
v_type_2623_ = lean_ctor_get(v_x_2467_, 1);
lean_inc_ref(v_type_2623_);
v_value_2624_ = lean_ctor_get(v_x_2467_, 2);
lean_inc_ref(v_value_2624_);
v_body_2625_ = lean_ctor_get(v_x_2467_, 3);
lean_inc_ref(v_body_2625_);
v_nondep_2626_ = lean_ctor_get_uint8(v_x_2467_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_x_2467_, 4);
v___x_2627_ = lean_unsigned_to_nat(1024u);
v___x_2650_ = lean_nat_dec_le(v___x_2627_, v_prec_2468_);
if (v___x_2650_ == 0)
{
lean_object* v___x_2651_; 
v___x_2651_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2629_ = v___x_2651_;
goto v___jp_2628_;
}
else
{
lean_object* v___x_2652_; 
v___x_2652_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2629_ = v___x_2652_;
goto v___jp_2628_;
}
v___jp_2628_:
{
lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; uint8_t v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; 
v___x_2630_ = lean_box(1);
v___x_2631_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__26));
v___x_2632_ = l_Lean_Name_reprPrec(v_declName_2622_, v___x_2627_);
v___x_2633_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2633_, 0, v___x_2631_);
lean_ctor_set(v___x_2633_, 1, v___x_2632_);
v___x_2634_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2634_, 0, v___x_2633_);
lean_ctor_set(v___x_2634_, 1, v___x_2630_);
v___x_2635_ = l_Lean_instReprExpr_repr(v_type_2623_, v___x_2627_);
v___x_2636_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2636_, 0, v___x_2634_);
lean_ctor_set(v___x_2636_, 1, v___x_2635_);
v___x_2637_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2637_, 0, v___x_2636_);
lean_ctor_set(v___x_2637_, 1, v___x_2630_);
v___x_2638_ = l_Lean_instReprExpr_repr(v_value_2624_, v___x_2627_);
v___x_2639_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2637_);
lean_ctor_set(v___x_2639_, 1, v___x_2638_);
v___x_2640_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2640_, 0, v___x_2639_);
lean_ctor_set(v___x_2640_, 1, v___x_2630_);
v___x_2641_ = l_Lean_instReprExpr_repr(v_body_2625_, v___x_2627_);
v___x_2642_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2640_);
lean_ctor_set(v___x_2642_, 1, v___x_2641_);
v___x_2643_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2643_, 0, v___x_2642_);
lean_ctor_set(v___x_2643_, 1, v___x_2630_);
v___x_2644_ = l_Bool_repr___redArg(v_nondep_2626_);
v___x_2645_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2645_, 0, v___x_2643_);
lean_ctor_set(v___x_2645_, 1, v___x_2644_);
lean_inc(v___y_2629_);
v___x_2646_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2646_, 0, v___y_2629_);
lean_ctor_set(v___x_2646_, 1, v___x_2645_);
v___x_2647_ = 0;
v___x_2648_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2648_, 0, v___x_2646_);
lean_ctor_set_uint8(v___x_2648_, sizeof(void*)*1, v___x_2647_);
v___x_2649_ = l_Repr_addAppParen(v___x_2648_, v_prec_2468_);
return v___x_2649_;
}
}
case 9:
{
lean_object* v_a_2653_; lean_object* v___y_2655_; lean_object* v___x_2664_; uint8_t v___x_2665_; 
v_a_2653_ = lean_ctor_get(v_x_2467_, 0);
lean_inc_ref(v_a_2653_);
lean_dec_ref_known(v_x_2467_, 1);
v___x_2664_ = lean_unsigned_to_nat(1024u);
v___x_2665_ = lean_nat_dec_le(v___x_2664_, v_prec_2468_);
if (v___x_2665_ == 0)
{
lean_object* v___x_2666_; 
v___x_2666_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2655_ = v___x_2666_;
goto v___jp_2654_;
}
else
{
lean_object* v___x_2667_; 
v___x_2667_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2655_ = v___x_2667_;
goto v___jp_2654_;
}
v___jp_2654_:
{
lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; uint8_t v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; 
v___x_2656_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__29));
v___x_2657_ = lean_unsigned_to_nat(1024u);
v___x_2658_ = l_Lean_instReprLiteral_repr(v_a_2653_, v___x_2657_);
v___x_2659_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2659_, 0, v___x_2656_);
lean_ctor_set(v___x_2659_, 1, v___x_2658_);
lean_inc(v___y_2655_);
v___x_2660_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2660_, 0, v___y_2655_);
lean_ctor_set(v___x_2660_, 1, v___x_2659_);
v___x_2661_ = 0;
v___x_2662_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2662_, 0, v___x_2660_);
lean_ctor_set_uint8(v___x_2662_, sizeof(void*)*1, v___x_2661_);
v___x_2663_ = l_Repr_addAppParen(v___x_2662_, v_prec_2468_);
return v___x_2663_;
}
}
case 10:
{
lean_object* v_data_2668_; lean_object* v_expr_2669_; lean_object* v___x_2670_; lean_object* v___y_2672_; uint8_t v___x_2684_; 
v_data_2668_ = lean_ctor_get(v_x_2467_, 0);
lean_inc(v_data_2668_);
v_expr_2669_ = lean_ctor_get(v_x_2467_, 1);
lean_inc_ref(v_expr_2669_);
lean_dec_ref_known(v_x_2467_, 2);
v___x_2670_ = lean_unsigned_to_nat(1024u);
v___x_2684_ = lean_nat_dec_le(v___x_2670_, v_prec_2468_);
if (v___x_2684_ == 0)
{
lean_object* v___x_2685_; 
v___x_2685_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2672_ = v___x_2685_;
goto v___jp_2671_;
}
else
{
lean_object* v___x_2686_; 
v___x_2686_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2672_ = v___x_2686_;
goto v___jp_2671_;
}
v___jp_2671_:
{
lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; uint8_t v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; 
v___x_2673_ = lean_box(1);
v___x_2674_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__32));
v___x_2675_ = l_Lean_instReprKVMap_repr___redArg(v_data_2668_);
v___x_2676_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2676_, 0, v___x_2674_);
lean_ctor_set(v___x_2676_, 1, v___x_2675_);
v___x_2677_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2677_, 0, v___x_2676_);
lean_ctor_set(v___x_2677_, 1, v___x_2673_);
v___x_2678_ = l_Lean_instReprExpr_repr(v_expr_2669_, v___x_2670_);
v___x_2679_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2679_, 0, v___x_2677_);
lean_ctor_set(v___x_2679_, 1, v___x_2678_);
lean_inc(v___y_2672_);
v___x_2680_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2680_, 0, v___y_2672_);
lean_ctor_set(v___x_2680_, 1, v___x_2679_);
v___x_2681_ = 0;
v___x_2682_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2682_, 0, v___x_2680_);
lean_ctor_set_uint8(v___x_2682_, sizeof(void*)*1, v___x_2681_);
v___x_2683_ = l_Repr_addAppParen(v___x_2682_, v_prec_2468_);
return v___x_2683_;
}
}
default: 
{
lean_object* v_typeName_2687_; lean_object* v_idx_2688_; lean_object* v_struct_2689_; lean_object* v___x_2690_; lean_object* v___y_2692_; uint8_t v___x_2708_; 
v_typeName_2687_ = lean_ctor_get(v_x_2467_, 0);
lean_inc(v_typeName_2687_);
v_idx_2688_ = lean_ctor_get(v_x_2467_, 1);
lean_inc(v_idx_2688_);
v_struct_2689_ = lean_ctor_get(v_x_2467_, 2);
lean_inc_ref(v_struct_2689_);
lean_dec_ref_known(v_x_2467_, 3);
v___x_2690_ = lean_unsigned_to_nat(1024u);
v___x_2708_ = lean_nat_dec_le(v___x_2690_, v_prec_2468_);
if (v___x_2708_ == 0)
{
lean_object* v___x_2709_; 
v___x_2709_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2692_ = v___x_2709_;
goto v___jp_2691_;
}
else
{
lean_object* v___x_2710_; 
v___x_2710_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2692_ = v___x_2710_;
goto v___jp_2691_;
}
v___jp_2691_:
{
lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; uint8_t v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; 
v___x_2693_ = lean_box(1);
v___x_2694_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__35));
v___x_2695_ = l_Lean_Name_reprPrec(v_typeName_2687_, v___x_2690_);
v___x_2696_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2696_, 0, v___x_2694_);
lean_ctor_set(v___x_2696_, 1, v___x_2695_);
v___x_2697_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2697_, 0, v___x_2696_);
lean_ctor_set(v___x_2697_, 1, v___x_2693_);
v___x_2698_ = l_Nat_reprFast(v_idx_2688_);
lean_dec(v_idx_2688_);
v___x_2699_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2699_, 0, v___x_2698_);
v___x_2700_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2700_, 0, v___x_2697_);
lean_ctor_set(v___x_2700_, 1, v___x_2699_);
v___x_2701_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2701_, 0, v___x_2700_);
lean_ctor_set(v___x_2701_, 1, v___x_2693_);
v___x_2702_ = l_Lean_instReprExpr_repr(v_struct_2689_, v___x_2690_);
v___x_2703_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2703_, 0, v___x_2701_);
lean_ctor_set(v___x_2703_, 1, v___x_2702_);
lean_inc(v___y_2692_);
v___x_2704_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2704_, 0, v___y_2692_);
lean_ctor_set(v___x_2704_, 1, v___x_2703_);
v___x_2705_ = 0;
v___x_2706_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2706_, 0, v___x_2704_);
lean_ctor_set_uint8(v___x_2706_, sizeof(void*)*1, v___x_2705_);
v___x_2707_ = l_Repr_addAppParen(v___x_2706_, v_prec_2468_);
return v___x_2707_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprExpr_repr___boxed(lean_object* v_x_2711_, lean_object* v_prec_2712_){
_start:
{
lean_object* v_res_2713_; 
v_res_2713_ = l_Lean_instReprExpr_repr(v_x_2711_, v_prec_2712_);
lean_dec(v_prec_2712_);
return v_res_2713_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__1(lean_object* v_a_2714_){
_start:
{
lean_object* v___x_2715_; 
v___x_2715_ = lean_nat_to_int(v_a_2714_);
return v___x_2715_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0(lean_object* v_a_2716_, lean_object* v_n_2717_){
_start:
{
lean_object* v___x_2718_; 
v___x_2718_ = l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(v_a_2716_);
return v___x_2718_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___boxed(lean_object* v_a_2719_, lean_object* v_n_2720_){
_start:
{
lean_object* v_res_2721_; 
v_res_2721_ = l_List_repr___at___00Lean_instReprExpr_repr_spec__0(v_a_2719_, v_n_2720_);
lean_dec(v_n_2720_);
return v_res_2721_;
}
}
static lean_object* _init_l_Lean_instInhabitedExpr___closed__2(void){
_start:
{
lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; 
v___x_2727_ = lean_box(0);
v___x_2728_ = ((lean_object*)(l_Lean_instInhabitedExpr___closed__1));
v___x_2729_ = l_Lean_Expr_const___override(v___x_2728_, v___x_2727_);
return v___x_2729_;
}
}
static lean_object* _init_l_Lean_instInhabitedExpr(void){
_start:
{
lean_object* v___x_2730_; 
v___x_2730_ = lean_obj_once(&l_Lean_instInhabitedExpr___closed__2, &l_Lean_instInhabitedExpr___closed__2_once, _init_l_Lean_instInhabitedExpr___closed__2);
return v___x_2730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorName(lean_object* v_x_2743_){
_start:
{
switch(lean_obj_tag(v_x_2743_))
{
case 0:
{
lean_object* v___x_2744_; 
v___x_2744_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__0));
return v___x_2744_;
}
case 1:
{
lean_object* v___x_2745_; 
v___x_2745_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__1));
return v___x_2745_;
}
case 2:
{
lean_object* v___x_2746_; 
v___x_2746_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__2));
return v___x_2746_;
}
case 3:
{
lean_object* v___x_2747_; 
v___x_2747_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__3));
return v___x_2747_;
}
case 4:
{
lean_object* v___x_2748_; 
v___x_2748_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__4));
return v___x_2748_;
}
case 5:
{
lean_object* v___x_2749_; 
v___x_2749_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__5));
return v___x_2749_;
}
case 6:
{
lean_object* v___x_2750_; 
v___x_2750_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__6));
return v___x_2750_;
}
case 7:
{
lean_object* v___x_2751_; 
v___x_2751_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__7));
return v___x_2751_;
}
case 8:
{
lean_object* v___x_2752_; 
v___x_2752_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__8));
return v___x_2752_;
}
case 9:
{
lean_object* v___x_2753_; 
v___x_2753_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__9));
return v___x_2753_;
}
case 10:
{
lean_object* v___x_2754_; 
v___x_2754_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__10));
return v___x_2754_;
}
default: 
{
lean_object* v___x_2755_; 
v___x_2755_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__11));
return v___x_2755_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorName___boxed(lean_object* v_x_2756_){
_start:
{
lean_object* v_res_2757_; 
v_res_2757_ = l_Lean_Expr_ctorName(v_x_2756_);
lean_dec_ref(v_x_2756_);
return v_res_2757_;
}
}
LEAN_EXPORT uint64_t l_Lean_Expr_hash(lean_object* v_e_2758_){
_start:
{
uint64_t v___x_2759_; uint32_t v___x_2760_; uint64_t v___x_2761_; 
v___x_2759_ = lean_expr_data(v_e_2758_);
v___x_2760_ = lean_uint64_to_uint32(v___x_2759_);
v___x_2761_ = lean_uint32_to_uint64(v___x_2760_);
return v___x_2761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hash___boxed(lean_object* v_e_2762_){
_start:
{
uint64_t v_res_2763_; lean_object* v_r_2764_; 
v_res_2763_ = l_Lean_Expr_hash(v_e_2762_);
lean_dec_ref(v_e_2762_);
v_r_2764_ = lean_box_uint64(v_res_2763_);
return v_r_2764_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasFVar(lean_object* v_e_2767_){
_start:
{
uint64_t v___x_2768_; uint8_t v___x_2769_; 
v___x_2768_ = lean_expr_data(v_e_2767_);
v___x_2769_ = l_Lean_Expr_Data_hasFVar(v___x_2768_);
return v___x_2769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasFVar___boxed(lean_object* v_e_2770_){
_start:
{
uint8_t v_res_2771_; lean_object* v_r_2772_; 
v_res_2771_ = l_Lean_Expr_hasFVar(v_e_2770_);
lean_dec_ref(v_e_2770_);
v_r_2772_ = lean_box(v_res_2771_);
return v_r_2772_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasExprMVar(lean_object* v_e_2773_){
_start:
{
uint64_t v___x_2774_; uint8_t v___x_2775_; 
v___x_2774_ = lean_expr_data(v_e_2773_);
v___x_2775_ = l_Lean_Expr_Data_hasExprMVar(v___x_2774_);
return v___x_2775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasExprMVar___boxed(lean_object* v_e_2776_){
_start:
{
uint8_t v_res_2777_; lean_object* v_r_2778_; 
v_res_2777_ = l_Lean_Expr_hasExprMVar(v_e_2776_);
lean_dec_ref(v_e_2776_);
v_r_2778_ = lean_box(v_res_2777_);
return v_r_2778_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLevelMVar(lean_object* v_e_2779_){
_start:
{
uint64_t v___x_2780_; uint8_t v___x_2781_; 
v___x_2780_ = lean_expr_data(v_e_2779_);
v___x_2781_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2780_);
return v___x_2781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelMVar___boxed(lean_object* v_e_2782_){
_start:
{
uint8_t v_res_2783_; lean_object* v_r_2784_; 
v_res_2783_ = l_Lean_Expr_hasLevelMVar(v_e_2782_);
lean_dec_ref(v_e_2782_);
v_r_2784_ = lean_box(v_res_2783_);
return v_r_2784_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasMVar(lean_object* v_e_2785_){
_start:
{
uint64_t v_d_2786_; uint8_t v___x_2787_; 
v_d_2786_ = lean_expr_data(v_e_2785_);
v___x_2787_ = l_Lean_Expr_Data_hasExprMVar(v_d_2786_);
if (v___x_2787_ == 0)
{
uint8_t v___x_2788_; 
v___x_2788_ = l_Lean_Expr_Data_hasLevelMVar(v_d_2786_);
return v___x_2788_;
}
else
{
return v___x_2787_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasMVar___boxed(lean_object* v_e_2789_){
_start:
{
uint8_t v_res_2790_; lean_object* v_r_2791_; 
v_res_2790_ = l_Lean_Expr_hasMVar(v_e_2789_);
lean_dec_ref(v_e_2789_);
v_r_2791_ = lean_box(v_res_2790_);
return v_r_2791_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLevelParam(lean_object* v_e_2792_){
_start:
{
uint64_t v___x_2793_; uint8_t v___x_2794_; 
v___x_2793_ = lean_expr_data(v_e_2792_);
v___x_2794_ = l_Lean_Expr_Data_hasLevelParam(v___x_2793_);
return v___x_2794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelParam___boxed(lean_object* v_e_2795_){
_start:
{
uint8_t v_res_2796_; lean_object* v_r_2797_; 
v_res_2796_ = l_Lean_Expr_hasLevelParam(v_e_2795_);
lean_dec_ref(v_e_2795_);
v_r_2797_ = lean_box(v_res_2796_);
return v_r_2797_;
}
}
LEAN_EXPORT uint32_t l_Lean_Expr_approxDepth(lean_object* v_e_2798_){
_start:
{
uint64_t v___x_2799_; uint8_t v___x_2800_; uint32_t v___x_2801_; 
v___x_2799_ = lean_expr_data(v_e_2798_);
v___x_2800_ = l_Lean_Expr_Data_approxDepth(v___x_2799_);
v___x_2801_ = lean_uint8_to_uint32(v___x_2800_);
return v___x_2801_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_approxDepth___boxed(lean_object* v_e_2802_){
_start:
{
uint32_t v_res_2803_; lean_object* v_r_2804_; 
v_res_2803_ = l_Lean_Expr_approxDepth(v_e_2802_);
lean_dec_ref(v_e_2802_);
v_r_2804_ = lean_box_uint32(v_res_2803_);
return v_r_2804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRange(lean_object* v_e_2805_){
_start:
{
uint64_t v___x_2806_; uint32_t v___x_2807_; lean_object* v___x_2808_; 
v___x_2806_ = lean_expr_data(v_e_2805_);
v___x_2807_ = l_Lean_Expr_Data_looseBVarRange(v___x_2806_);
v___x_2808_ = lean_uint32_to_nat(v___x_2807_);
return v___x_2808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRange___boxed(lean_object* v_e_2809_){
_start:
{
lean_object* v_res_2810_; 
v_res_2810_ = l_Lean_Expr_looseBVarRange(v_e_2809_);
lean_dec_ref(v_e_2809_);
return v_res_2810_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_binderInfo(lean_object* v_e_2811_){
_start:
{
switch(lean_obj_tag(v_e_2811_))
{
case 7:
{
uint8_t v_binderInfo_2812_; 
v_binderInfo_2812_ = lean_ctor_get_uint8(v_e_2811_, sizeof(void*)*3 + 8);
return v_binderInfo_2812_;
}
case 6:
{
uint8_t v_binderInfo_2813_; 
v_binderInfo_2813_ = lean_ctor_get_uint8(v_e_2811_, sizeof(void*)*3 + 8);
return v_binderInfo_2813_;
}
default: 
{
uint8_t v___x_2814_; 
v___x_2814_ = 0;
return v___x_2814_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_binderInfo___boxed(lean_object* v_e_2815_){
_start:
{
uint8_t v_res_2816_; lean_object* v_r_2817_; 
v_res_2816_ = l_Lean_Expr_binderInfo(v_e_2815_);
lean_dec_ref(v_e_2815_);
v_r_2817_ = lean_box(v_res_2816_);
return v_r_2817_;
}
}
LEAN_EXPORT uint64_t lean_expr_hash(lean_object* v_a_2818_){
_start:
{
uint64_t v___x_2819_; 
v___x_2819_ = l_Lean_Expr_hash(v_a_2818_);
lean_dec_ref(v_a_2818_);
return v___x_2819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hashEx___boxed(lean_object* v_a_2820_){
_start:
{
uint64_t v_res_2821_; lean_object* v_r_2822_; 
v_res_2821_ = lean_expr_hash(v_a_2820_);
v_r_2822_ = lean_box_uint64(v_res_2821_);
return v_r_2822_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_fvar(lean_object* v_e_2823_){
_start:
{
uint8_t v___x_2824_; 
v___x_2824_ = l_Lean_Expr_hasFVar(v_e_2823_);
lean_dec_ref(v_e_2823_);
return v___x_2824_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasFVarEx___boxed(lean_object* v_e_2825_){
_start:
{
uint8_t v_res_2826_; lean_object* v_r_2827_; 
v_res_2826_ = lean_expr_has_fvar(v_e_2825_);
v_r_2827_ = lean_box(v_res_2826_);
return v_r_2827_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_expr_mvar(lean_object* v_e_2828_){
_start:
{
uint8_t v___x_2829_; 
v___x_2829_ = l_Lean_Expr_hasExprMVar(v_e_2828_);
lean_dec_ref(v_e_2828_);
return v___x_2829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasExprMVarEx___boxed(lean_object* v_e_2830_){
_start:
{
uint8_t v_res_2831_; lean_object* v_r_2832_; 
v_res_2831_ = lean_expr_has_expr_mvar(v_e_2830_);
v_r_2832_ = lean_box(v_res_2831_);
return v_r_2832_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_level_mvar(lean_object* v_e_2833_){
_start:
{
uint8_t v___x_2834_; 
v___x_2834_ = l_Lean_Expr_hasLevelMVar(v_e_2833_);
lean_dec_ref(v_e_2833_);
return v___x_2834_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelMVarEx___boxed(lean_object* v_e_2835_){
_start:
{
uint8_t v_res_2836_; lean_object* v_r_2837_; 
v_res_2836_ = lean_expr_has_level_mvar(v_e_2835_);
v_r_2837_ = lean_box(v_res_2836_);
return v_r_2837_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_level_param(lean_object* v_e_2838_){
_start:
{
uint8_t v___x_2839_; 
v___x_2839_ = l_Lean_Expr_hasLevelParam(v_e_2838_);
lean_dec_ref(v_e_2838_);
return v___x_2839_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelParamEx___boxed(lean_object* v_e_2840_){
_start:
{
uint8_t v_res_2841_; lean_object* v_r_2842_; 
v_res_2841_ = lean_expr_has_level_param(v_e_2840_);
v_r_2842_ = lean_box(v_res_2841_);
return v_r_2842_;
}
}
LEAN_EXPORT uint32_t lean_expr_loose_bvar_range(lean_object* v_e_2843_){
_start:
{
uint64_t v___x_2844_; uint32_t v___x_2845_; 
v___x_2844_ = lean_expr_data(v_e_2843_);
lean_dec_ref(v_e_2843_);
v___x_2845_ = l_Lean_Expr_Data_looseBVarRange(v___x_2844_);
return v___x_2845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRangeEx___boxed(lean_object* v_e_2846_){
_start:
{
uint32_t v_res_2847_; lean_object* v_r_2848_; 
v_res_2847_ = lean_expr_loose_bvar_range(v_e_2846_);
v_r_2848_ = lean_box_uint32(v_res_2847_);
return v_r_2848_;
}
}
LEAN_EXPORT uint8_t lean_expr_binder_info(lean_object* v_e_2849_){
_start:
{
uint8_t v___x_2850_; 
v___x_2850_ = l_Lean_Expr_binderInfo(v_e_2849_);
lean_dec_ref(v_e_2849_);
return v___x_2850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_binderInfoEx___boxed(lean_object* v_e_2851_){
_start:
{
uint8_t v_res_2852_; lean_object* v_r_2853_; 
v_res_2852_ = lean_expr_binder_info(v_e_2851_);
v_r_2853_ = lean_box(v_res_2852_);
return v_r_2853_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkConst(lean_object* v_declName_2854_, lean_object* v_us_2855_){
_start:
{
lean_object* v___x_2856_; 
v___x_2856_ = l_Lean_Expr_const___override(v_declName_2854_, v_us_2855_);
return v___x_2856_;
}
}
static lean_object* _init_l_Lean_Literal_type___closed__2(void){
_start:
{
lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; 
v___x_2860_ = lean_box(0);
v___x_2861_ = ((lean_object*)(l_Lean_Literal_type___closed__1));
v___x_2862_ = l_Lean_Expr_const___override(v___x_2861_, v___x_2860_);
return v___x_2862_;
}
}
static lean_object* _init_l_Lean_Literal_type___closed__5(void){
_start:
{
lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; 
v___x_2866_ = lean_box(0);
v___x_2867_ = ((lean_object*)(l_Lean_Literal_type___closed__4));
v___x_2868_ = l_Lean_Expr_const___override(v___x_2867_, v___x_2866_);
return v___x_2868_;
}
}
static lean_object* _init_l_Lean_Literal_type___closed__8(void){
_start:
{
lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; 
v___x_2872_ = lean_box(0);
v___x_2873_ = ((lean_object*)(l_Lean_Literal_type___closed__7));
v___x_2874_ = l_Lean_Expr_const___override(v___x_2873_, v___x_2872_);
return v___x_2874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_type(lean_object* v_x_2875_){
_start:
{
switch(lean_obj_tag(v_x_2875_))
{
case 0:
{
lean_object* v___x_2876_; 
v___x_2876_ = lean_obj_once(&l_Lean_Literal_type___closed__2, &l_Lean_Literal_type___closed__2_once, _init_l_Lean_Literal_type___closed__2);
return v___x_2876_;
}
case 1:
{
lean_object* v___x_2877_; 
v___x_2877_ = lean_obj_once(&l_Lean_Literal_type___closed__5, &l_Lean_Literal_type___closed__5_once, _init_l_Lean_Literal_type___closed__5);
return v___x_2877_;
}
default: 
{
lean_object* v___x_2878_; 
v___x_2878_ = lean_obj_once(&l_Lean_Literal_type___closed__8, &l_Lean_Literal_type___closed__8_once, _init_l_Lean_Literal_type___closed__8);
return v___x_2878_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_type___boxed(lean_object* v_x_2879_){
_start:
{
lean_object* v_res_2880_; 
v_res_2880_ = l_Lean_Literal_type(v_x_2879_);
lean_dec_ref(v_x_2879_);
return v_res_2880_;
}
}
LEAN_EXPORT lean_object* lean_lit_type(lean_object* v_a_2881_){
_start:
{
lean_object* v___x_2882_; 
v___x_2882_ = l_Lean_Literal_type(v_a_2881_);
return v___x_2882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_typeEx___boxed(lean_object* v_a_2883_){
_start:
{
lean_object* v_res_2884_; 
v_res_2884_ = lean_lit_type(v_a_2883_);
lean_dec_ref(v_a_2883_);
return v_res_2884_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkBVar(lean_object* v_idx_2885_){
_start:
{
lean_object* v___x_2886_; 
v___x_2886_ = l_Lean_Expr_bvar___override(v_idx_2885_);
return v___x_2886_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSort(lean_object* v_u_2887_){
_start:
{
lean_object* v___x_2888_; 
v___x_2888_ = l_Lean_Expr_sort___override(v_u_2887_);
return v___x_2888_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFVar(lean_object* v_fvarId_2889_){
_start:
{
lean_object* v___x_2890_; 
v___x_2890_ = l_Lean_Expr_fvar___override(v_fvarId_2889_);
return v___x_2890_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMVar(lean_object* v_mvarId_2891_){
_start:
{
lean_object* v___x_2892_; 
v___x_2892_ = l_Lean_Expr_mvar___override(v_mvarId_2891_);
return v___x_2892_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMData(lean_object* v_m_2893_, lean_object* v_e_2894_){
_start:
{
lean_object* v___x_2895_; 
v___x_2895_ = l_Lean_Expr_mdata___override(v_m_2893_, v_e_2894_);
return v___x_2895_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkProj(lean_object* v_structName_2896_, lean_object* v_idx_2897_, lean_object* v_struct_2898_){
_start:
{
lean_object* v___x_2899_; 
v___x_2899_ = l_Lean_Expr_proj___override(v_structName_2896_, v_idx_2897_, v_struct_2898_);
return v___x_2899_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp(lean_object* v_f_2900_, lean_object* v_a_2901_){
_start:
{
lean_object* v___x_2902_; 
v___x_2902_ = l_Lean_Expr_app___override(v_f_2900_, v_a_2901_);
return v___x_2902_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLambda(lean_object* v_x_2903_, uint8_t v_bi_2904_, lean_object* v_t_2905_, lean_object* v_b_2906_){
_start:
{
lean_object* v___x_2907_; 
v___x_2907_ = l_Lean_Expr_lam___override(v_x_2903_, v_t_2905_, v_b_2906_, v_bi_2904_);
return v___x_2907_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLambda___boxed(lean_object* v_x_2908_, lean_object* v_bi_2909_, lean_object* v_t_2910_, lean_object* v_b_2911_){
_start:
{
uint8_t v_bi_boxed_2912_; lean_object* v_res_2913_; 
v_bi_boxed_2912_ = lean_unbox(v_bi_2909_);
v_res_2913_ = l_Lean_mkLambda(v_x_2908_, v_bi_boxed_2912_, v_t_2910_, v_b_2911_);
return v_res_2913_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkForall(lean_object* v_x_2914_, uint8_t v_bi_2915_, lean_object* v_t_2916_, lean_object* v_b_2917_){
_start:
{
lean_object* v___x_2918_; 
v___x_2918_ = l_Lean_Expr_forallE___override(v_x_2914_, v_t_2916_, v_b_2917_, v_bi_2915_);
return v___x_2918_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkForall___boxed(lean_object* v_x_2919_, lean_object* v_bi_2920_, lean_object* v_t_2921_, lean_object* v_b_2922_){
_start:
{
uint8_t v_bi_boxed_2923_; lean_object* v_res_2924_; 
v_bi_boxed_2923_ = lean_unbox(v_bi_2920_);
v_res_2924_ = l_Lean_mkForall(v_x_2919_, v_bi_boxed_2923_, v_t_2921_, v_b_2922_);
return v_res_2924_;
}
}
static lean_object* _init_l_Lean_mkSimpleThunkType___closed__4(void){
_start:
{
lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; 
v___x_2931_ = lean_box(0);
v___x_2932_ = ((lean_object*)(l_Lean_mkSimpleThunkType___closed__3));
v___x_2933_ = l_Lean_Expr_const___override(v___x_2932_, v___x_2931_);
return v___x_2933_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSimpleThunkType(lean_object* v_type_2934_){
_start:
{
lean_object* v___x_2935_; uint8_t v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; 
v___x_2935_ = ((lean_object*)(l_Lean_mkSimpleThunkType___closed__1));
v___x_2936_ = 0;
v___x_2937_ = lean_obj_once(&l_Lean_mkSimpleThunkType___closed__4, &l_Lean_mkSimpleThunkType___closed__4_once, _init_l_Lean_mkSimpleThunkType___closed__4);
v___x_2938_ = l_Lean_Expr_forallE___override(v___x_2935_, v___x_2937_, v_type_2934_, v___x_2936_);
return v___x_2938_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSimpleThunk(lean_object* v_type_2939_){
_start:
{
lean_object* v___x_2940_; uint8_t v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; 
v___x_2940_ = ((lean_object*)(l_Lean_mkSimpleThunkType___closed__1));
v___x_2941_ = 0;
v___x_2942_ = lean_obj_once(&l_Lean_mkSimpleThunkType___closed__4, &l_Lean_mkSimpleThunkType___closed__4_once, _init_l_Lean_mkSimpleThunkType___closed__4);
v___x_2943_ = l_Lean_Expr_lam___override(v___x_2940_, v___x_2942_, v_type_2939_, v___x_2941_);
return v___x_2943_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLet(lean_object* v_x_2944_, lean_object* v_t_2945_, lean_object* v_v_2946_, lean_object* v_b_2947_, uint8_t v_nondep_2948_){
_start:
{
lean_object* v___x_2949_; 
v___x_2949_ = l_Lean_Expr_letE___override(v_x_2944_, v_t_2945_, v_v_2946_, v_b_2947_, v_nondep_2948_);
return v___x_2949_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLet___boxed(lean_object* v_x_2950_, lean_object* v_t_2951_, lean_object* v_v_2952_, lean_object* v_b_2953_, lean_object* v_nondep_2954_){
_start:
{
uint8_t v_nondep_boxed_2955_; lean_object* v_res_2956_; 
v_nondep_boxed_2955_ = lean_unbox(v_nondep_2954_);
v_res_2956_ = l_Lean_mkLet(v_x_2950_, v_t_2951_, v_v_2952_, v_b_2953_, v_nondep_boxed_2955_);
return v_res_2956_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkHave(lean_object* v_x_2957_, lean_object* v_t_2958_, lean_object* v_v_2959_, lean_object* v_b_2960_){
_start:
{
uint8_t v___x_2961_; lean_object* v___x_2962_; 
v___x_2961_ = 1;
v___x_2962_ = l_Lean_Expr_letE___override(v_x_2957_, v_t_2958_, v_v_2959_, v_b_2960_, v___x_2961_);
return v___x_2962_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppB(lean_object* v_f_2963_, lean_object* v_a_2964_, lean_object* v_b_2965_){
_start:
{
lean_object* v___x_2966_; lean_object* v___x_2967_; 
v___x_2966_ = l_Lean_Expr_app___override(v_f_2963_, v_a_2964_);
v___x_2967_ = l_Lean_Expr_app___override(v___x_2966_, v_b_2965_);
return v___x_2967_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp2(lean_object* v_f_2968_, lean_object* v_a_2969_, lean_object* v_b_2970_){
_start:
{
lean_object* v___x_2971_; 
v___x_2971_ = l_Lean_mkAppB(v_f_2968_, v_a_2969_, v_b_2970_);
return v___x_2971_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp3(lean_object* v_f_2972_, lean_object* v_a_2973_, lean_object* v_b_2974_, lean_object* v_c_2975_){
_start:
{
lean_object* v___x_2976_; lean_object* v___x_2977_; 
v___x_2976_ = l_Lean_mkAppB(v_f_2972_, v_a_2973_, v_b_2974_);
v___x_2977_ = l_Lean_Expr_app___override(v___x_2976_, v_c_2975_);
return v___x_2977_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp4(lean_object* v_f_2978_, lean_object* v_a_2979_, lean_object* v_b_2980_, lean_object* v_c_2981_, lean_object* v_d_2982_){
_start:
{
lean_object* v___x_2983_; lean_object* v___x_2984_; 
v___x_2983_ = l_Lean_mkAppB(v_f_2978_, v_a_2979_, v_b_2980_);
v___x_2984_ = l_Lean_mkAppB(v___x_2983_, v_c_2981_, v_d_2982_);
return v___x_2984_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp5(lean_object* v_f_2985_, lean_object* v_a_2986_, lean_object* v_b_2987_, lean_object* v_c_2988_, lean_object* v_d_2989_, lean_object* v_e_2990_){
_start:
{
lean_object* v___x_2991_; lean_object* v___x_2992_; 
v___x_2991_ = l_Lean_mkApp4(v_f_2985_, v_a_2986_, v_b_2987_, v_c_2988_, v_d_2989_);
v___x_2992_ = l_Lean_Expr_app___override(v___x_2991_, v_e_2990_);
return v___x_2992_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp6(lean_object* v_f_2993_, lean_object* v_a_2994_, lean_object* v_b_2995_, lean_object* v_c_2996_, lean_object* v_d_2997_, lean_object* v_e_u2081_2998_, lean_object* v_e_u2082_2999_){
_start:
{
lean_object* v___x_3000_; lean_object* v___x_3001_; 
v___x_3000_ = l_Lean_mkApp4(v_f_2993_, v_a_2994_, v_b_2995_, v_c_2996_, v_d_2997_);
v___x_3001_ = l_Lean_mkAppB(v___x_3000_, v_e_u2081_2998_, v_e_u2082_2999_);
return v___x_3001_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp7(lean_object* v_f_3002_, lean_object* v_a_3003_, lean_object* v_b_3004_, lean_object* v_c_3005_, lean_object* v_d_3006_, lean_object* v_e_u2081_3007_, lean_object* v_e_u2082_3008_, lean_object* v_e_u2083_3009_){
_start:
{
lean_object* v___x_3010_; lean_object* v___x_3011_; 
v___x_3010_ = l_Lean_mkApp4(v_f_3002_, v_a_3003_, v_b_3004_, v_c_3005_, v_d_3006_);
v___x_3011_ = l_Lean_mkApp3(v___x_3010_, v_e_u2081_3007_, v_e_u2082_3008_, v_e_u2083_3009_);
return v___x_3011_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp8(lean_object* v_f_3012_, lean_object* v_a_3013_, lean_object* v_b_3014_, lean_object* v_c_3015_, lean_object* v_d_3016_, lean_object* v_e_u2081_3017_, lean_object* v_e_u2082_3018_, lean_object* v_e_u2083_3019_, lean_object* v_e_u2084_3020_){
_start:
{
lean_object* v___x_3021_; lean_object* v___x_3022_; 
v___x_3021_ = l_Lean_mkApp4(v_f_3012_, v_a_3013_, v_b_3014_, v_c_3015_, v_d_3016_);
v___x_3022_ = l_Lean_mkApp4(v___x_3021_, v_e_u2081_3017_, v_e_u2082_3018_, v_e_u2083_3019_, v_e_u2084_3020_);
return v___x_3022_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp9(lean_object* v_f_3023_, lean_object* v_a_3024_, lean_object* v_b_3025_, lean_object* v_c_3026_, lean_object* v_d_3027_, lean_object* v_e_u2081_3028_, lean_object* v_e_u2082_3029_, lean_object* v_e_u2083_3030_, lean_object* v_e_u2084_3031_, lean_object* v_e_u2085_3032_){
_start:
{
lean_object* v___x_3033_; lean_object* v___x_3034_; 
v___x_3033_ = l_Lean_mkApp4(v_f_3023_, v_a_3024_, v_b_3025_, v_c_3026_, v_d_3027_);
v___x_3034_ = l_Lean_mkApp5(v___x_3033_, v_e_u2081_3028_, v_e_u2082_3029_, v_e_u2083_3030_, v_e_u2084_3031_, v_e_u2085_3032_);
return v___x_3034_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp10(lean_object* v_f_3035_, lean_object* v_a_3036_, lean_object* v_b_3037_, lean_object* v_c_3038_, lean_object* v_d_3039_, lean_object* v_e_u2081_3040_, lean_object* v_e_u2082_3041_, lean_object* v_e_u2083_3042_, lean_object* v_e_u2084_3043_, lean_object* v_e_u2085_3044_, lean_object* v_e_u2086_3045_){
_start:
{
lean_object* v___x_3046_; lean_object* v___x_3047_; 
v___x_3046_ = l_Lean_mkApp4(v_f_3035_, v_a_3036_, v_b_3037_, v_c_3038_, v_d_3039_);
v___x_3047_ = l_Lean_mkApp6(v___x_3046_, v_e_u2081_3040_, v_e_u2082_3041_, v_e_u2083_3042_, v_e_u2084_3043_, v_e_u2085_3044_, v_e_u2086_3045_);
return v___x_3047_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLit(lean_object* v_l_3048_){
_start:
{
lean_object* v___x_3049_; 
v___x_3049_ = l_Lean_Expr_lit___override(v_l_3048_);
return v___x_3049_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRawNatLit(lean_object* v_n_3050_){
_start:
{
lean_object* v___x_3051_; lean_object* v___x_3052_; 
v___x_3051_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3051_, 0, v_n_3050_);
v___x_3052_ = l_Lean_Expr_lit___override(v___x_3051_);
return v___x_3052_;
}
}
static lean_object* _init_l_Lean_mkInstOfNatNat___closed__2(void){
_start:
{
lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; 
v___x_3056_ = lean_box(0);
v___x_3057_ = ((lean_object*)(l_Lean_mkInstOfNatNat___closed__1));
v___x_3058_ = l_Lean_Expr_const___override(v___x_3057_, v___x_3056_);
return v___x_3058_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkInstOfNatNat(lean_object* v_n_3059_){
_start:
{
lean_object* v___x_3060_; lean_object* v___x_3061_; 
v___x_3060_ = lean_obj_once(&l_Lean_mkInstOfNatNat___closed__2, &l_Lean_mkInstOfNatNat___closed__2_once, _init_l_Lean_mkInstOfNatNat___closed__2);
v___x_3061_ = l_Lean_Expr_app___override(v___x_3060_, v_n_3059_);
return v___x_3061_;
}
}
static lean_object* _init_l_Lean_mkNatLitCore___closed__4(void){
_start:
{
lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; 
v___x_3070_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_3071_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__2));
v___x_3072_ = l_Lean_Expr_const___override(v___x_3071_, v___x_3070_);
return v___x_3072_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatLitCore(lean_object* v_n_3073_){
_start:
{
lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; 
v___x_3074_ = lean_obj_once(&l_Lean_mkNatLitCore___closed__4, &l_Lean_mkNatLitCore___closed__4_once, _init_l_Lean_mkNatLitCore___closed__4);
v___x_3075_ = lean_obj_once(&l_Lean_Literal_type___closed__2, &l_Lean_Literal_type___closed__2_once, _init_l_Lean_Literal_type___closed__2);
lean_inc_ref(v_n_3073_);
v___x_3076_ = l_Lean_mkInstOfNatNat(v_n_3073_);
v___x_3077_ = l_Lean_mkApp3(v___x_3074_, v___x_3075_, v_n_3073_, v___x_3076_);
return v___x_3077_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatLit(lean_object* v_n_3078_){
_start:
{
lean_object* v___x_3079_; lean_object* v___x_3080_; 
v___x_3079_ = l_Lean_mkRawNatLit(v_n_3078_);
v___x_3080_ = l_Lean_mkNatLitCore(v___x_3079_);
return v___x_3080_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkStrLit(lean_object* v_s_3081_){
_start:
{
lean_object* v___x_3082_; lean_object* v___x_3083_; 
v___x_3082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3082_, 0, v_s_3081_);
v___x_3083_ = l_Lean_Expr_lit___override(v___x_3082_);
return v___x_3083_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_bvar(lean_object* v_idx_3084_){
_start:
{
lean_object* v___x_3085_; 
v___x_3085_ = l_Lean_Expr_bvar___override(v_idx_3084_);
return v___x_3085_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_fvar(lean_object* v_fvarId_3086_){
_start:
{
lean_object* v___x_3087_; 
v___x_3087_ = l_Lean_Expr_fvar___override(v_fvarId_3086_);
return v___x_3087_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_sort(lean_object* v_u_3088_){
_start:
{
lean_object* v___x_3089_; 
v___x_3089_ = l_Lean_Expr_sort___override(v_u_3088_);
return v___x_3089_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_const(lean_object* v_c_3090_, lean_object* v_lvls_3091_){
_start:
{
lean_object* v___x_3092_; 
v___x_3092_ = l_Lean_Expr_const___override(v_c_3090_, v_lvls_3091_);
return v___x_3092_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_app(lean_object* v_f_3093_, lean_object* v_a_3094_){
_start:
{
lean_object* v___x_3095_; 
v___x_3095_ = l_Lean_Expr_app___override(v_f_3093_, v_a_3094_);
return v___x_3095_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_lambda(lean_object* v_n_3096_, lean_object* v_d_3097_, lean_object* v_b_3098_, uint8_t v_bi_3099_){
_start:
{
lean_object* v___x_3100_; 
v___x_3100_ = l_Lean_Expr_lam___override(v_n_3096_, v_d_3097_, v_b_3098_, v_bi_3099_);
return v___x_3100_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLambdaEx___boxed(lean_object* v_n_3101_, lean_object* v_d_3102_, lean_object* v_b_3103_, lean_object* v_bi_3104_){
_start:
{
uint8_t v_bi_boxed_3105_; lean_object* v_res_3106_; 
v_bi_boxed_3105_ = lean_unbox(v_bi_3104_);
v_res_3106_ = lean_expr_mk_lambda(v_n_3101_, v_d_3102_, v_b_3103_, v_bi_boxed_3105_);
return v_res_3106_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_forall(lean_object* v_n_3107_, lean_object* v_d_3108_, lean_object* v_b_3109_, uint8_t v_bi_3110_){
_start:
{
lean_object* v___x_3111_; 
v___x_3111_ = l_Lean_Expr_forallE___override(v_n_3107_, v_d_3108_, v_b_3109_, v_bi_3110_);
return v___x_3111_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkForallEx___boxed(lean_object* v_n_3112_, lean_object* v_d_3113_, lean_object* v_b_3114_, lean_object* v_bi_3115_){
_start:
{
uint8_t v_bi_boxed_3116_; lean_object* v_res_3117_; 
v_bi_boxed_3116_ = lean_unbox(v_bi_3115_);
v_res_3117_ = lean_expr_mk_forall(v_n_3112_, v_d_3113_, v_b_3114_, v_bi_boxed_3116_);
return v_res_3117_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_let(lean_object* v_n_3118_, lean_object* v_t_3119_, lean_object* v_v_3120_, lean_object* v_b_3121_, uint8_t v_nondep_3122_){
_start:
{
lean_object* v___x_3123_; 
v___x_3123_ = l_Lean_Expr_letE___override(v_n_3118_, v_t_3119_, v_v_3120_, v_b_3121_, v_nondep_3122_);
return v___x_3123_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLetEx___boxed(lean_object* v_n_3124_, lean_object* v_t_3125_, lean_object* v_v_3126_, lean_object* v_b_3127_, lean_object* v_nondep_3128_){
_start:
{
uint8_t v_nondep_boxed_3129_; lean_object* v_res_3130_; 
v_nondep_boxed_3129_ = lean_unbox(v_nondep_3128_);
v_res_3130_ = lean_expr_mk_let(v_n_3124_, v_t_3125_, v_v_3126_, v_b_3127_, v_nondep_boxed_3129_);
return v_res_3130_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_lit(lean_object* v_l_3131_){
_start:
{
lean_object* v___x_3132_; 
v___x_3132_ = l_Lean_Expr_lit___override(v_l_3131_);
return v___x_3132_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_mdata(lean_object* v_m_3133_, lean_object* v_e_3134_){
_start:
{
lean_object* v___x_3135_; 
v___x_3135_ = l_Lean_Expr_mdata___override(v_m_3133_, v_e_3134_);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_proj(lean_object* v_structName_3136_, lean_object* v_idx_3137_, lean_object* v_struct_3138_){
_start:
{
lean_object* v___x_3139_; 
v___x_3139_ = l_Lean_Expr_proj___override(v_structName_3136_, v_idx_3137_, v_struct_3138_);
return v___x_3139_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(lean_object* v_as_3140_, size_t v_i_3141_, size_t v_stop_3142_, lean_object* v_b_3143_){
_start:
{
uint8_t v___x_3144_; 
v___x_3144_ = lean_usize_dec_eq(v_i_3141_, v_stop_3142_);
if (v___x_3144_ == 0)
{
lean_object* v___x_3145_; lean_object* v___x_3146_; size_t v___x_3147_; size_t v___x_3148_; 
v___x_3145_ = lean_array_uget_borrowed(v_as_3140_, v_i_3141_);
lean_inc(v___x_3145_);
v___x_3146_ = l_Lean_Expr_app___override(v_b_3143_, v___x_3145_);
v___x_3147_ = ((size_t)1ULL);
v___x_3148_ = lean_usize_add(v_i_3141_, v___x_3147_);
v_i_3141_ = v___x_3148_;
v_b_3143_ = v___x_3146_;
goto _start;
}
else
{
return v_b_3143_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0___boxed(lean_object* v_as_3150_, lean_object* v_i_3151_, lean_object* v_stop_3152_, lean_object* v_b_3153_){
_start:
{
size_t v_i_boxed_3154_; size_t v_stop_boxed_3155_; lean_object* v_res_3156_; 
v_i_boxed_3154_ = lean_unbox_usize(v_i_3151_);
lean_dec(v_i_3151_);
v_stop_boxed_3155_ = lean_unbox_usize(v_stop_3152_);
lean_dec(v_stop_3152_);
v_res_3156_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(v_as_3150_, v_i_boxed_3154_, v_stop_boxed_3155_, v_b_3153_);
lean_dec_ref(v_as_3150_);
return v_res_3156_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppN(lean_object* v_f_3157_, lean_object* v_args_3158_){
_start:
{
lean_object* v___x_3159_; lean_object* v___x_3160_; uint8_t v___x_3161_; 
v___x_3159_ = lean_unsigned_to_nat(0u);
v___x_3160_ = lean_array_get_size(v_args_3158_);
v___x_3161_ = lean_nat_dec_lt(v___x_3159_, v___x_3160_);
if (v___x_3161_ == 0)
{
return v_f_3157_;
}
else
{
size_t v___x_3162_; size_t v___x_3163_; lean_object* v___x_3164_; 
v___x_3162_ = ((size_t)0ULL);
v___x_3163_ = lean_usize_of_nat(v___x_3160_);
v___x_3164_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(v_args_3158_, v___x_3162_, v___x_3163_, v_f_3157_);
return v___x_3164_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppN___boxed(lean_object* v_f_3165_, lean_object* v_args_3166_){
_start:
{
lean_object* v_res_3167_; 
v_res_3167_ = l_Lean_mkAppN(v_f_3165_, v_args_3166_);
lean_dec_ref(v_args_3166_);
return v_res_3167_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_mkAppRangeAux(lean_object* v_n_3168_, lean_object* v_args_3169_, lean_object* v_i_3170_, lean_object* v_e_3171_){
_start:
{
uint8_t v___x_3172_; 
v___x_3172_ = lean_nat_dec_lt(v_i_3170_, v_n_3168_);
if (v___x_3172_ == 0)
{
lean_dec(v_i_3170_);
return v_e_3171_;
}
else
{
lean_object* v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; 
v___x_3173_ = l_Lean_instInhabitedExpr;
v___x_3174_ = lean_unsigned_to_nat(1u);
v___x_3175_ = lean_nat_add(v_i_3170_, v___x_3174_);
v___x_3176_ = lean_array_get_borrowed(v___x_3173_, v_args_3169_, v_i_3170_);
lean_dec(v_i_3170_);
lean_inc(v___x_3176_);
v___x_3177_ = l_Lean_Expr_app___override(v_e_3171_, v___x_3176_);
v_i_3170_ = v___x_3175_;
v_e_3171_ = v___x_3177_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_mkAppRangeAux___boxed(lean_object* v_n_3179_, lean_object* v_args_3180_, lean_object* v_i_3181_, lean_object* v_e_3182_){
_start:
{
lean_object* v_res_3183_; 
v_res_3183_ = l___private_Lean_Expr_0__Lean_mkAppRangeAux(v_n_3179_, v_args_3180_, v_i_3181_, v_e_3182_);
lean_dec_ref(v_args_3180_);
lean_dec(v_n_3179_);
return v_res_3183_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRange(lean_object* v_f_3184_, lean_object* v_i_3185_, lean_object* v_j_3186_, lean_object* v_args_3187_){
_start:
{
lean_object* v___x_3188_; 
v___x_3188_ = l___private_Lean_Expr_0__Lean_mkAppRangeAux(v_j_3186_, v_args_3187_, v_i_3185_, v_f_3184_);
return v___x_3188_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRange___boxed(lean_object* v_f_3189_, lean_object* v_i_3190_, lean_object* v_j_3191_, lean_object* v_args_3192_){
_start:
{
lean_object* v_res_3193_; 
v_res_3193_ = l_Lean_mkAppRange(v_f_3189_, v_i_3190_, v_j_3191_, v_args_3192_);
lean_dec_ref(v_args_3192_);
lean_dec(v_j_3191_);
return v_res_3193_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(lean_object* v_as_3194_, size_t v_i_3195_, size_t v_stop_3196_, lean_object* v_b_3197_){
_start:
{
uint8_t v___x_3198_; 
v___x_3198_ = lean_usize_dec_eq(v_i_3195_, v_stop_3196_);
if (v___x_3198_ == 0)
{
size_t v___x_3199_; size_t v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; 
v___x_3199_ = ((size_t)1ULL);
v___x_3200_ = lean_usize_sub(v_i_3195_, v___x_3199_);
v___x_3201_ = lean_array_uget_borrowed(v_as_3194_, v___x_3200_);
lean_inc(v___x_3201_);
v___x_3202_ = l_Lean_Expr_app___override(v_b_3197_, v___x_3201_);
v_i_3195_ = v___x_3200_;
v_b_3197_ = v___x_3202_;
goto _start;
}
else
{
return v_b_3197_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0___boxed(lean_object* v_as_3204_, lean_object* v_i_3205_, lean_object* v_stop_3206_, lean_object* v_b_3207_){
_start:
{
size_t v_i_boxed_3208_; size_t v_stop_boxed_3209_; lean_object* v_res_3210_; 
v_i_boxed_3208_ = lean_unbox_usize(v_i_3205_);
lean_dec(v_i_3205_);
v_stop_boxed_3209_ = lean_unbox_usize(v_stop_3206_);
lean_dec(v_stop_3206_);
v_res_3210_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(v_as_3204_, v_i_boxed_3208_, v_stop_boxed_3209_, v_b_3207_);
lean_dec_ref(v_as_3204_);
return v_res_3210_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRev(lean_object* v_fn_3211_, lean_object* v_revArgs_3212_){
_start:
{
lean_object* v___x_3213_; lean_object* v___x_3214_; uint8_t v___x_3215_; 
v___x_3213_ = lean_array_get_size(v_revArgs_3212_);
v___x_3214_ = lean_unsigned_to_nat(0u);
v___x_3215_ = lean_nat_dec_lt(v___x_3214_, v___x_3213_);
if (v___x_3215_ == 0)
{
return v_fn_3211_;
}
else
{
size_t v___x_3216_; size_t v___x_3217_; lean_object* v___x_3218_; 
v___x_3216_ = lean_usize_of_nat(v___x_3213_);
v___x_3217_ = ((size_t)0ULL);
v___x_3218_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(v_revArgs_3212_, v___x_3216_, v___x_3217_, v_fn_3211_);
return v___x_3218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRev___boxed(lean_object* v_fn_3219_, lean_object* v_revArgs_3220_){
_start:
{
lean_object* v_res_3221_; 
v_res_3221_ = l_Lean_mkAppRev(v_fn_3219_, v_revArgs_3220_);
lean_dec_ref(v_revArgs_3220_);
return v_res_3221_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_dbgToString___boxed(lean_object* v_e_3223_){
_start:
{
lean_object* v_res_3224_; 
v_res_3224_ = lean_expr_dbg_to_string(v_e_3223_);
lean_dec_ref(v_e_3223_);
return v_res_3224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_quickLt___boxed(lean_object* v_a_3227_, lean_object* v_b_3228_){
_start:
{
uint8_t v_res_3229_; lean_object* v_r_3230_; 
v_res_3229_ = lean_expr_quick_lt(v_a_3227_, v_b_3228_);
lean_dec_ref(v_b_3228_);
lean_dec_ref(v_a_3227_);
v_r_3230_ = lean_box(v_res_3229_);
return v_r_3230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lt___boxed(lean_object* v_a_3233_, lean_object* v_b_3234_){
_start:
{
uint8_t v_res_3235_; lean_object* v_r_3236_; 
v_res_3235_ = lean_expr_lt(v_a_3233_, v_b_3234_);
lean_dec_ref(v_b_3234_);
lean_dec_ref(v_a_3233_);
v_r_3236_ = lean_box(v_res_3235_);
return v_r_3236_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_quickComp(lean_object* v_a_3237_, lean_object* v_b_3238_){
_start:
{
uint8_t v___x_3239_; 
v___x_3239_ = lean_expr_quick_lt(v_a_3237_, v_b_3238_);
if (v___x_3239_ == 0)
{
uint8_t v___x_3240_; 
v___x_3240_ = lean_expr_quick_lt(v_b_3238_, v_a_3237_);
if (v___x_3240_ == 0)
{
uint8_t v___x_3241_; 
v___x_3241_ = 1;
return v___x_3241_;
}
else
{
uint8_t v___x_3242_; 
v___x_3242_ = 2;
return v___x_3242_;
}
}
else
{
uint8_t v___x_3243_; 
v___x_3243_ = 0;
return v___x_3243_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_quickComp___boxed(lean_object* v_a_3244_, lean_object* v_b_3245_){
_start:
{
uint8_t v_res_3246_; lean_object* v_r_3247_; 
v_res_3246_ = l_Lean_Expr_quickComp(v_a_3244_, v_b_3245_);
lean_dec_ref(v_b_3245_);
lean_dec_ref(v_a_3244_);
v_r_3247_ = lean_box(v_res_3246_);
return v_r_3247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eqv___boxed(lean_object* v_a_3250_, lean_object* v_b_3251_){
_start:
{
uint8_t v_res_3252_; lean_object* v_r_3253_; 
v_res_3252_ = lean_expr_eqv(v_a_3250_, v_b_3251_);
lean_dec_ref(v_b_3251_);
lean_dec_ref(v_a_3250_);
v_r_3253_ = lean_box(v_res_3252_);
return v_r_3253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_equal___boxed(lean_object* v_a_3258_, lean_object* v_b_3259_){
_start:
{
uint8_t v_res_3260_; lean_object* v_r_3261_; 
v_res_3260_ = lean_expr_equal(v_a_3258_, v_b_3259_);
lean_dec_ref(v_b_3259_);
lean_dec_ref(v_a_3258_);
v_r_3261_ = lean_box(v_res_3260_);
return v_r_3261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eqvBudgeted___boxed(lean_object* v_a_3266_, lean_object* v_b_3267_, lean_object* v_budget_3268_, lean_object* v_a_00___x40___internal___hyg_3269_){
_start:
{
size_t v_budget_boxed_3270_; uint8_t v_res_3271_; lean_object* v_r_3272_; 
v_budget_boxed_3270_ = lean_unbox_usize(v_budget_3268_);
lean_dec(v_budget_3268_);
v_res_3271_ = lean_expr_eqv_budgeted(v_a_3266_, v_b_3267_, v_budget_boxed_3270_);
lean_dec_ref(v_b_3267_);
lean_dec_ref(v_a_3266_);
v_r_3272_ = lean_box(v_res_3271_);
return v_r_3272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_equalBudgeted___boxed(lean_object* v_a_3277_, lean_object* v_b_3278_, lean_object* v_budget_3279_, lean_object* v_a_00___x40___internal___hyg_3280_){
_start:
{
size_t v_budget_boxed_3281_; uint8_t v_res_3282_; lean_object* v_r_3283_; 
v_budget_boxed_3281_ = lean_unbox_usize(v_budget_3279_);
lean_dec(v_budget_3279_);
v_res_3282_ = lean_expr_equal_budgeted(v_a_3277_, v_b_3278_, v_budget_boxed_3281_);
lean_dec_ref(v_b_3278_);
lean_dec_ref(v_a_3277_);
v_r_3283_ = lean_box(v_res_3282_);
return v_r_3283_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isSort(lean_object* v_x_3284_){
_start:
{
if (lean_obj_tag(v_x_3284_) == 3)
{
uint8_t v___x_3285_; 
v___x_3285_ = 1;
return v___x_3285_;
}
else
{
uint8_t v___x_3286_; 
v___x_3286_ = 0;
return v___x_3286_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isSort___boxed(lean_object* v_x_3287_){
_start:
{
uint8_t v_res_3288_; lean_object* v_r_3289_; 
v_res_3288_ = l_Lean_Expr_isSort(v_x_3287_);
lean_dec_ref(v_x_3287_);
v_r_3289_ = lean_box(v_res_3288_);
return v_r_3289_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isType(lean_object* v_x_3290_){
_start:
{
if (lean_obj_tag(v_x_3290_) == 3)
{
lean_object* v_u_3291_; 
v_u_3291_ = lean_ctor_get(v_x_3290_, 0);
if (lean_obj_tag(v_u_3291_) == 1)
{
uint8_t v___x_3292_; 
v___x_3292_ = 1;
return v___x_3292_;
}
else
{
uint8_t v___x_3293_; 
v___x_3293_ = 0;
return v___x_3293_;
}
}
else
{
uint8_t v___x_3294_; 
v___x_3294_ = 0;
return v___x_3294_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isType___boxed(lean_object* v_x_3295_){
_start:
{
uint8_t v_res_3296_; lean_object* v_r_3297_; 
v_res_3296_ = l_Lean_Expr_isType(v_x_3295_);
lean_dec_ref(v_x_3295_);
v_r_3297_ = lean_box(v_res_3296_);
return v_r_3297_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isType0(lean_object* v_x_3298_){
_start:
{
if (lean_obj_tag(v_x_3298_) == 3)
{
lean_object* v_u_3299_; 
v_u_3299_ = lean_ctor_get(v_x_3298_, 0);
if (lean_obj_tag(v_u_3299_) == 1)
{
lean_object* v_a_3300_; 
v_a_3300_ = lean_ctor_get(v_u_3299_, 0);
if (lean_obj_tag(v_a_3300_) == 0)
{
uint8_t v___x_3301_; 
v___x_3301_ = 1;
return v___x_3301_;
}
else
{
uint8_t v___x_3302_; 
v___x_3302_ = 0;
return v___x_3302_;
}
}
else
{
uint8_t v___x_3303_; 
v___x_3303_ = 0;
return v___x_3303_;
}
}
else
{
uint8_t v___x_3304_; 
v___x_3304_ = 0;
return v___x_3304_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isType0___boxed(lean_object* v_x_3305_){
_start:
{
uint8_t v_res_3306_; lean_object* v_r_3307_; 
v_res_3306_ = l_Lean_Expr_isType0(v_x_3305_);
lean_dec_ref(v_x_3305_);
v_r_3307_ = lean_box(v_res_3306_);
return v_r_3307_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isProp(lean_object* v_x_3308_){
_start:
{
if (lean_obj_tag(v_x_3308_) == 3)
{
lean_object* v_u_3309_; 
v_u_3309_ = lean_ctor_get(v_x_3308_, 0);
if (lean_obj_tag(v_u_3309_) == 0)
{
uint8_t v___x_3310_; 
v___x_3310_ = 1;
return v___x_3310_;
}
else
{
uint8_t v___x_3311_; 
v___x_3311_ = 0;
return v___x_3311_;
}
}
else
{
uint8_t v___x_3312_; 
v___x_3312_ = 0;
return v___x_3312_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isProp___boxed(lean_object* v_x_3313_){
_start:
{
uint8_t v_res_3314_; lean_object* v_r_3315_; 
v_res_3314_ = l_Lean_Expr_isProp(v_x_3313_);
lean_dec_ref(v_x_3313_);
v_r_3315_ = lean_box(v_res_3314_);
return v_r_3315_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBVar(lean_object* v_x_3316_){
_start:
{
if (lean_obj_tag(v_x_3316_) == 0)
{
uint8_t v___x_3317_; 
v___x_3317_ = 1;
return v___x_3317_;
}
else
{
uint8_t v___x_3318_; 
v___x_3318_ = 0;
return v___x_3318_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBVar___boxed(lean_object* v_x_3319_){
_start:
{
uint8_t v_res_3320_; lean_object* v_r_3321_; 
v_res_3320_ = l_Lean_Expr_isBVar(v_x_3319_);
lean_dec_ref(v_x_3319_);
v_r_3321_ = lean_box(v_res_3320_);
return v_r_3321_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isMVar(lean_object* v_x_3322_){
_start:
{
if (lean_obj_tag(v_x_3322_) == 2)
{
uint8_t v___x_3323_; 
v___x_3323_ = 1;
return v___x_3323_;
}
else
{
uint8_t v___x_3324_; 
v___x_3324_ = 0;
return v___x_3324_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isMVar___boxed(lean_object* v_x_3325_){
_start:
{
uint8_t v_res_3326_; lean_object* v_r_3327_; 
v_res_3326_ = l_Lean_Expr_isMVar(v_x_3325_);
lean_dec_ref(v_x_3325_);
v_r_3327_ = lean_box(v_res_3326_);
return v_r_3327_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isFVar(lean_object* v_x_3328_){
_start:
{
if (lean_obj_tag(v_x_3328_) == 1)
{
uint8_t v___x_3329_; 
v___x_3329_ = 1;
return v___x_3329_;
}
else
{
uint8_t v___x_3330_; 
v___x_3330_ = 0;
return v___x_3330_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isFVar___boxed(lean_object* v_x_3331_){
_start:
{
uint8_t v_res_3332_; lean_object* v_r_3333_; 
v_res_3332_ = l_Lean_Expr_isFVar(v_x_3331_);
lean_dec_ref(v_x_3331_);
v_r_3333_ = lean_box(v_res_3332_);
return v_r_3333_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isApp(lean_object* v_x_3334_){
_start:
{
if (lean_obj_tag(v_x_3334_) == 5)
{
uint8_t v___x_3335_; 
v___x_3335_ = 1;
return v___x_3335_;
}
else
{
uint8_t v___x_3336_; 
v___x_3336_ = 0;
return v___x_3336_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isApp___boxed(lean_object* v_x_3337_){
_start:
{
uint8_t v_res_3338_; lean_object* v_r_3339_; 
v_res_3338_ = l_Lean_Expr_isApp(v_x_3337_);
lean_dec_ref(v_x_3337_);
v_r_3339_ = lean_box(v_res_3338_);
return v_r_3339_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isProj(lean_object* v_x_3340_){
_start:
{
if (lean_obj_tag(v_x_3340_) == 11)
{
uint8_t v___x_3341_; 
v___x_3341_ = 1;
return v___x_3341_;
}
else
{
uint8_t v___x_3342_; 
v___x_3342_ = 0;
return v___x_3342_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isProj___boxed(lean_object* v_x_3343_){
_start:
{
uint8_t v_res_3344_; lean_object* v_r_3345_; 
v_res_3344_ = l_Lean_Expr_isProj(v_x_3343_);
lean_dec_ref(v_x_3343_);
v_r_3345_ = lean_box(v_res_3344_);
return v_r_3345_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isConst(lean_object* v_x_3346_){
_start:
{
if (lean_obj_tag(v_x_3346_) == 4)
{
uint8_t v___x_3347_; 
v___x_3347_ = 1;
return v___x_3347_;
}
else
{
uint8_t v___x_3348_; 
v___x_3348_ = 0;
return v___x_3348_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isConst___boxed(lean_object* v_x_3349_){
_start:
{
uint8_t v_res_3350_; lean_object* v_r_3351_; 
v_res_3350_ = l_Lean_Expr_isConst(v_x_3349_);
lean_dec_ref(v_x_3349_);
v_r_3351_ = lean_box(v_res_3350_);
return v_r_3351_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isConstOf(lean_object* v_x_3352_, lean_object* v_x_3353_){
_start:
{
if (lean_obj_tag(v_x_3352_) == 4)
{
lean_object* v_declName_3354_; uint8_t v___x_3355_; 
v_declName_3354_ = lean_ctor_get(v_x_3352_, 0);
v___x_3355_ = lean_name_eq(v_declName_3354_, v_x_3353_);
return v___x_3355_;
}
else
{
uint8_t v___x_3356_; 
v___x_3356_ = 0;
return v___x_3356_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isConstOf___boxed(lean_object* v_x_3357_, lean_object* v_x_3358_){
_start:
{
uint8_t v_res_3359_; lean_object* v_r_3360_; 
v_res_3359_ = l_Lean_Expr_isConstOf(v_x_3357_, v_x_3358_);
lean_dec(v_x_3358_);
lean_dec_ref(v_x_3357_);
v_r_3360_ = lean_box(v_res_3359_);
return v_r_3360_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isFVarOf(lean_object* v_x_3361_, lean_object* v_x_3362_){
_start:
{
if (lean_obj_tag(v_x_3361_) == 1)
{
lean_object* v_fvarId_3363_; uint8_t v___x_3364_; 
v_fvarId_3363_ = lean_ctor_get(v_x_3361_, 0);
v___x_3364_ = lean_name_eq(v_fvarId_3363_, v_x_3362_);
return v___x_3364_;
}
else
{
uint8_t v___x_3365_; 
v___x_3365_ = 0;
return v___x_3365_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isFVarOf___boxed(lean_object* v_x_3366_, lean_object* v_x_3367_){
_start:
{
uint8_t v_res_3368_; lean_object* v_r_3369_; 
v_res_3368_ = l_Lean_Expr_isFVarOf(v_x_3366_, v_x_3367_);
lean_dec(v_x_3367_);
lean_dec_ref(v_x_3366_);
v_r_3369_ = lean_box(v_res_3368_);
return v_r_3369_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isForall(lean_object* v_x_3370_){
_start:
{
if (lean_obj_tag(v_x_3370_) == 7)
{
uint8_t v___x_3371_; 
v___x_3371_ = 1;
return v___x_3371_;
}
else
{
uint8_t v___x_3372_; 
v___x_3372_ = 0;
return v___x_3372_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isForall___boxed(lean_object* v_x_3373_){
_start:
{
uint8_t v_res_3374_; lean_object* v_r_3375_; 
v_res_3374_ = l_Lean_Expr_isForall(v_x_3373_);
lean_dec_ref(v_x_3373_);
v_r_3375_ = lean_box(v_res_3374_);
return v_r_3375_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isLambda(lean_object* v_x_3376_){
_start:
{
if (lean_obj_tag(v_x_3376_) == 6)
{
uint8_t v___x_3377_; 
v___x_3377_ = 1;
return v___x_3377_;
}
else
{
uint8_t v___x_3378_; 
v___x_3378_ = 0;
return v___x_3378_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isLambda___boxed(lean_object* v_x_3379_){
_start:
{
uint8_t v_res_3380_; lean_object* v_r_3381_; 
v_res_3380_ = l_Lean_Expr_isLambda(v_x_3379_);
lean_dec_ref(v_x_3379_);
v_r_3381_ = lean_box(v_res_3380_);
return v_r_3381_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBinding(lean_object* v_x_3382_){
_start:
{
switch(lean_obj_tag(v_x_3382_))
{
case 6:
{
uint8_t v___x_3383_; 
v___x_3383_ = 1;
return v___x_3383_;
}
case 7:
{
uint8_t v___x_3384_; 
v___x_3384_ = 1;
return v___x_3384_;
}
default: 
{
uint8_t v___x_3385_; 
v___x_3385_ = 0;
return v___x_3385_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBinding___boxed(lean_object* v_x_3386_){
_start:
{
uint8_t v_res_3387_; lean_object* v_r_3388_; 
v_res_3387_ = l_Lean_Expr_isBinding(v_x_3386_);
lean_dec_ref(v_x_3386_);
v_r_3388_ = lean_box(v_res_3387_);
return v_r_3388_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isLet(lean_object* v_x_3389_){
_start:
{
if (lean_obj_tag(v_x_3389_) == 8)
{
uint8_t v___x_3390_; 
v___x_3390_ = 1;
return v___x_3390_;
}
else
{
uint8_t v___x_3391_; 
v___x_3391_ = 0;
return v___x_3391_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isLet___boxed(lean_object* v_x_3392_){
_start:
{
uint8_t v_res_3393_; lean_object* v_r_3394_; 
v_res_3393_ = l_Lean_Expr_isLet(v_x_3392_);
lean_dec_ref(v_x_3392_);
v_r_3394_ = lean_box(v_res_3393_);
return v_r_3394_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isHave(lean_object* v_x_3395_){
_start:
{
if (lean_obj_tag(v_x_3395_) == 8)
{
uint8_t v_nondep_3396_; 
v_nondep_3396_ = lean_ctor_get_uint8(v_x_3395_, sizeof(void*)*4 + 8);
return v_nondep_3396_;
}
else
{
uint8_t v___x_3397_; 
v___x_3397_ = 0;
return v___x_3397_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHave___boxed(lean_object* v_x_3398_){
_start:
{
uint8_t v_res_3399_; lean_object* v_r_3400_; 
v_res_3399_ = l_Lean_Expr_isHave(v_x_3398_);
lean_dec_ref(v_x_3398_);
v_r_3400_ = lean_box(v_res_3399_);
return v_r_3400_;
}
}
LEAN_EXPORT uint8_t lean_expr_is_have(lean_object* v_a_3401_){
_start:
{
uint8_t v___x_3402_; 
v___x_3402_ = l_Lean_Expr_isHave(v_a_3401_);
lean_dec_ref(v_a_3401_);
return v___x_3402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHaveEx___boxed(lean_object* v_a_3403_){
_start:
{
uint8_t v_res_3404_; lean_object* v_r_3405_; 
v_res_3404_ = lean_expr_is_have(v_a_3403_);
v_r_3405_ = lean_box(v_res_3404_);
return v_r_3405_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isMData(lean_object* v_x_3406_){
_start:
{
if (lean_obj_tag(v_x_3406_) == 10)
{
uint8_t v___x_3407_; 
v___x_3407_ = 1;
return v___x_3407_;
}
else
{
uint8_t v___x_3408_; 
v___x_3408_ = 0;
return v___x_3408_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isMData___boxed(lean_object* v_x_3409_){
_start:
{
uint8_t v_res_3410_; lean_object* v_r_3411_; 
v_res_3410_ = l_Lean_Expr_isMData(v_x_3409_);
lean_dec_ref(v_x_3409_);
v_r_3411_ = lean_box(v_res_3410_);
return v_r_3411_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isLit(lean_object* v_x_3412_){
_start:
{
if (lean_obj_tag(v_x_3412_) == 9)
{
uint8_t v___x_3413_; 
v___x_3413_ = 1;
return v___x_3413_;
}
else
{
uint8_t v___x_3414_; 
v___x_3414_ = 0;
return v___x_3414_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isLit___boxed(lean_object* v_x_3415_){
_start:
{
uint8_t v_res_3416_; lean_object* v_r_3417_; 
v_res_3416_ = l_Lean_Expr_isLit(v_x_3415_);
lean_dec_ref(v_x_3415_);
v_r_3417_ = lean_box(v_res_3416_);
return v_r_3417_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_appFn_x21_spec__0(lean_object* v_msg_3418_){
_start:
{
lean_object* v___x_3419_; lean_object* v___x_3420_; 
v___x_3419_ = l_Lean_instInhabitedExpr;
v___x_3420_ = lean_panic_fn_borrowed(v___x_3419_, v_msg_3418_);
return v___x_3420_;
}
}
static lean_object* _init_l_Lean_Expr_appFn_x21___closed__3(void){
_start:
{
lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; 
v___x_3424_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3425_ = lean_unsigned_to_nat(15u);
v___x_3426_ = lean_unsigned_to_nat(1002u);
v___x_3427_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__1));
v___x_3428_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3429_ = l_mkPanicMessageWithDecl(v___x_3428_, v___x_3427_, v___x_3426_, v___x_3425_, v___x_3424_);
return v___x_3429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21(lean_object* v_x_3430_){
_start:
{
if (lean_obj_tag(v_x_3430_) == 5)
{
lean_object* v_fn_3431_; 
v_fn_3431_ = lean_ctor_get(v_x_3430_, 0);
lean_inc_ref(v_fn_3431_);
return v_fn_3431_;
}
else
{
lean_object* v___x_3432_; lean_object* v___x_3433_; 
v___x_3432_ = lean_obj_once(&l_Lean_Expr_appFn_x21___closed__3, &l_Lean_Expr_appFn_x21___closed__3_once, _init_l_Lean_Expr_appFn_x21___closed__3);
v___x_3433_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3432_);
return v___x_3433_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21___boxed(lean_object* v_x_3434_){
_start:
{
lean_object* v_res_3435_; 
v_res_3435_ = l_Lean_Expr_appFn_x21(v_x_3434_);
lean_dec_ref(v_x_3434_);
return v_res_3435_;
}
}
static lean_object* _init_l_Lean_Expr_appArg_x21___closed__1(void){
_start:
{
lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; 
v___x_3437_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3438_ = lean_unsigned_to_nat(15u);
v___x_3439_ = lean_unsigned_to_nat(1006u);
v___x_3440_ = ((lean_object*)(l_Lean_Expr_appArg_x21___closed__0));
v___x_3441_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3442_ = l_mkPanicMessageWithDecl(v___x_3441_, v___x_3440_, v___x_3439_, v___x_3438_, v___x_3437_);
return v___x_3442_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21(lean_object* v_x_3443_){
_start:
{
if (lean_obj_tag(v_x_3443_) == 5)
{
lean_object* v_arg_3444_; 
v_arg_3444_ = lean_ctor_get(v_x_3443_, 1);
lean_inc_ref(v_arg_3444_);
return v_arg_3444_;
}
else
{
lean_object* v___x_3445_; lean_object* v___x_3446_; 
v___x_3445_ = lean_obj_once(&l_Lean_Expr_appArg_x21___closed__1, &l_Lean_Expr_appArg_x21___closed__1_once, _init_l_Lean_Expr_appArg_x21___closed__1);
v___x_3446_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3445_);
return v___x_3446_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21___boxed(lean_object* v_x_3447_){
_start:
{
lean_object* v_res_3448_; 
v_res_3448_ = l_Lean_Expr_appArg_x21(v_x_3447_);
lean_dec_ref(v_x_3447_);
return v_res_3448_;
}
}
static lean_object* _init_l_Lean_Expr_appFn_x21_x27___closed__1(void){
_start:
{
lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; 
v___x_3450_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3451_ = lean_unsigned_to_nat(17u);
v___x_3452_ = lean_unsigned_to_nat(1011u);
v___x_3453_ = ((lean_object*)(l_Lean_Expr_appFn_x21_x27___closed__0));
v___x_3454_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3455_ = l_mkPanicMessageWithDecl(v___x_3454_, v___x_3453_, v___x_3452_, v___x_3451_, v___x_3450_);
return v___x_3455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21_x27(lean_object* v_x_3456_){
_start:
{
switch(lean_obj_tag(v_x_3456_))
{
case 10:
{
lean_object* v_expr_3457_; 
v_expr_3457_ = lean_ctor_get(v_x_3456_, 1);
v_x_3456_ = v_expr_3457_;
goto _start;
}
case 5:
{
lean_object* v_fn_3459_; 
v_fn_3459_ = lean_ctor_get(v_x_3456_, 0);
lean_inc_ref(v_fn_3459_);
return v_fn_3459_;
}
default: 
{
lean_object* v___x_3460_; lean_object* v___x_3461_; 
v___x_3460_ = lean_obj_once(&l_Lean_Expr_appFn_x21_x27___closed__1, &l_Lean_Expr_appFn_x21_x27___closed__1_once, _init_l_Lean_Expr_appFn_x21_x27___closed__1);
v___x_3461_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3460_);
return v___x_3461_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21_x27___boxed(lean_object* v_x_3462_){
_start:
{
lean_object* v_res_3463_; 
v_res_3463_ = l_Lean_Expr_appFn_x21_x27(v_x_3462_);
lean_dec_ref(v_x_3462_);
return v_res_3463_;
}
}
static lean_object* _init_l_Lean_Expr_appArg_x21_x27___closed__1(void){
_start:
{
lean_object* v___x_3465_; lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; 
v___x_3465_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3466_ = lean_unsigned_to_nat(17u);
v___x_3467_ = lean_unsigned_to_nat(1016u);
v___x_3468_ = ((lean_object*)(l_Lean_Expr_appArg_x21_x27___closed__0));
v___x_3469_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3470_ = l_mkPanicMessageWithDecl(v___x_3469_, v___x_3468_, v___x_3467_, v___x_3466_, v___x_3465_);
return v___x_3470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21_x27(lean_object* v_x_3471_){
_start:
{
switch(lean_obj_tag(v_x_3471_))
{
case 10:
{
lean_object* v_expr_3472_; 
v_expr_3472_ = lean_ctor_get(v_x_3471_, 1);
v_x_3471_ = v_expr_3472_;
goto _start;
}
case 5:
{
lean_object* v_arg_3474_; 
v_arg_3474_ = lean_ctor_get(v_x_3471_, 1);
lean_inc_ref(v_arg_3474_);
return v_arg_3474_;
}
default: 
{
lean_object* v___x_3475_; lean_object* v___x_3476_; 
v___x_3475_ = lean_obj_once(&l_Lean_Expr_appArg_x21_x27___closed__1, &l_Lean_Expr_appArg_x21_x27___closed__1_once, _init_l_Lean_Expr_appArg_x21_x27___closed__1);
v___x_3476_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3475_);
return v___x_3476_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21_x27___boxed(lean_object* v_x_3477_){
_start:
{
lean_object* v_res_3478_; 
v_res_3478_ = l_Lean_Expr_appArg_x21_x27(v_x_3477_);
lean_dec_ref(v_x_3477_);
return v_res_3478_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___redArg(lean_object* v_e_3479_){
_start:
{
lean_object* v_arg_3480_; 
v_arg_3480_ = lean_ctor_get(v_e_3479_, 1);
lean_inc_ref(v_arg_3480_);
return v_arg_3480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___redArg___boxed(lean_object* v_e_3481_){
_start:
{
lean_object* v_res_3482_; 
v_res_3482_ = l_Lean_Expr_appArg___redArg(v_e_3481_);
lean_dec_ref(v_e_3481_);
return v_res_3482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg(lean_object* v_e_3483_, lean_object* v_h_3484_){
_start:
{
lean_object* v_arg_3485_; 
v_arg_3485_ = lean_ctor_get(v_e_3483_, 1);
lean_inc_ref(v_arg_3485_);
return v_arg_3485_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___boxed(lean_object* v_e_3486_, lean_object* v_h_3487_){
_start:
{
lean_object* v_res_3488_; 
v_res_3488_ = l_Lean_Expr_appArg(v_e_3486_, v_h_3487_);
lean_dec_ref(v_e_3486_);
return v_res_3488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___redArg(lean_object* v_e_3489_){
_start:
{
lean_object* v_fn_3490_; 
v_fn_3490_ = lean_ctor_get(v_e_3489_, 0);
lean_inc_ref(v_fn_3490_);
return v_fn_3490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___redArg___boxed(lean_object* v_e_3491_){
_start:
{
lean_object* v_res_3492_; 
v_res_3492_ = l_Lean_Expr_appFn___redArg(v_e_3491_);
lean_dec_ref(v_e_3491_);
return v_res_3492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn(lean_object* v_e_3493_, lean_object* v_h_3494_){
_start:
{
lean_object* v_fn_3495_; 
v_fn_3495_ = lean_ctor_get(v_e_3493_, 0);
lean_inc_ref(v_fn_3495_);
return v_fn_3495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___boxed(lean_object* v_e_3496_, lean_object* v_h_3497_){
_start:
{
lean_object* v_res_3498_; 
v_res_3498_ = l_Lean_Expr_appFn(v_e_3496_, v_h_3497_);
lean_dec_ref(v_e_3496_);
return v_res_3498_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_sortLevel_x21_spec__0(lean_object* v_msg_3499_){
_start:
{
lean_object* v___x_3500_; lean_object* v___x_3501_; 
v___x_3500_ = lean_box(0);
v___x_3501_ = lean_panic_fn_borrowed(v___x_3500_, v_msg_3499_);
return v___x_3501_;
}
}
static lean_object* _init_l_Lean_Expr_sortLevel_x21___closed__2(void){
_start:
{
lean_object* v___x_3504_; lean_object* v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; lean_object* v___x_3509_; 
v___x_3504_ = ((lean_object*)(l_Lean_Expr_sortLevel_x21___closed__1));
v___x_3505_ = lean_unsigned_to_nat(14u);
v___x_3506_ = lean_unsigned_to_nat(1028u);
v___x_3507_ = ((lean_object*)(l_Lean_Expr_sortLevel_x21___closed__0));
v___x_3508_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3509_ = l_mkPanicMessageWithDecl(v___x_3508_, v___x_3507_, v___x_3506_, v___x_3505_, v___x_3504_);
return v___x_3509_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sortLevel_x21(lean_object* v_x_3510_){
_start:
{
if (lean_obj_tag(v_x_3510_) == 3)
{
lean_object* v_u_3511_; 
v_u_3511_ = lean_ctor_get(v_x_3510_, 0);
lean_inc(v_u_3511_);
return v_u_3511_;
}
else
{
lean_object* v___x_3512_; lean_object* v___x_3513_; 
v___x_3512_ = lean_obj_once(&l_Lean_Expr_sortLevel_x21___closed__2, &l_Lean_Expr_sortLevel_x21___closed__2_once, _init_l_Lean_Expr_sortLevel_x21___closed__2);
v___x_3513_ = l_panic___at___00Lean_Expr_sortLevel_x21_spec__0(v___x_3512_);
return v___x_3513_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sortLevel_x21___boxed(lean_object* v_x_3514_){
_start:
{
lean_object* v_res_3515_; 
v_res_3515_ = l_Lean_Expr_sortLevel_x21(v_x_3514_);
lean_dec_ref(v_x_3514_);
return v_res_3515_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_litValue_x21_spec__0(lean_object* v_msg_3516_){
_start:
{
lean_object* v___x_3517_; lean_object* v___x_3518_; 
v___x_3517_ = ((lean_object*)(l_Lean_instInhabitedLiteral_default));
v___x_3518_ = lean_panic_fn_borrowed(v___x_3517_, v_msg_3516_);
return v___x_3518_;
}
}
static lean_object* _init_l_Lean_Expr_litValue_x21___closed__2(void){
_start:
{
lean_object* v___x_3521_; lean_object* v___x_3522_; lean_object* v___x_3523_; lean_object* v___x_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; 
v___x_3521_ = ((lean_object*)(l_Lean_Expr_litValue_x21___closed__1));
v___x_3522_ = lean_unsigned_to_nat(13u);
v___x_3523_ = lean_unsigned_to_nat(1032u);
v___x_3524_ = ((lean_object*)(l_Lean_Expr_litValue_x21___closed__0));
v___x_3525_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3526_ = l_mkPanicMessageWithDecl(v___x_3525_, v___x_3524_, v___x_3523_, v___x_3522_, v___x_3521_);
return v___x_3526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_litValue_x21(lean_object* v_x_3527_){
_start:
{
if (lean_obj_tag(v_x_3527_) == 9)
{
lean_object* v_a_3528_; 
v_a_3528_ = lean_ctor_get(v_x_3527_, 0);
lean_inc_ref(v_a_3528_);
return v_a_3528_;
}
else
{
lean_object* v___x_3529_; lean_object* v___x_3530_; 
v___x_3529_ = lean_obj_once(&l_Lean_Expr_litValue_x21___closed__2, &l_Lean_Expr_litValue_x21___closed__2_once, _init_l_Lean_Expr_litValue_x21___closed__2);
v___x_3530_ = l_panic___at___00Lean_Expr_litValue_x21_spec__0(v___x_3529_);
return v___x_3530_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_litValue_x21___boxed(lean_object* v_x_3531_){
_start:
{
lean_object* v_res_3532_; 
v_res_3532_ = l_Lean_Expr_litValue_x21(v_x_3531_);
lean_dec_ref(v_x_3531_);
return v_res_3532_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isRawNatLit(lean_object* v_x_3533_){
_start:
{
if (lean_obj_tag(v_x_3533_) == 9)
{
lean_object* v_a_3534_; 
v_a_3534_ = lean_ctor_get(v_x_3533_, 0);
if (lean_obj_tag(v_a_3534_) == 0)
{
uint8_t v___x_3535_; 
v___x_3535_ = 1;
return v___x_3535_;
}
else
{
uint8_t v___x_3536_; 
v___x_3536_ = 0;
return v___x_3536_;
}
}
else
{
uint8_t v___x_3537_; 
v___x_3537_ = 0;
return v___x_3537_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isRawNatLit___boxed(lean_object* v_x_3538_){
_start:
{
uint8_t v_res_3539_; lean_object* v_r_3540_; 
v_res_3539_ = l_Lean_Expr_isRawNatLit(v_x_3538_);
lean_dec_ref(v_x_3538_);
v_r_3540_ = lean_box(v_res_3539_);
return v_r_3540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_rawNatLit_x3f(lean_object* v_x_3541_){
_start:
{
if (lean_obj_tag(v_x_3541_) == 9)
{
lean_object* v_a_3542_; 
v_a_3542_ = lean_ctor_get(v_x_3541_, 0);
lean_inc_ref(v_a_3542_);
lean_dec_ref_known(v_x_3541_, 1);
if (lean_obj_tag(v_a_3542_) == 0)
{
lean_object* v_val_3543_; lean_object* v___x_3545_; uint8_t v_isShared_3546_; uint8_t v_isSharedCheck_3550_; 
v_val_3543_ = lean_ctor_get(v_a_3542_, 0);
v_isSharedCheck_3550_ = !lean_is_exclusive(v_a_3542_);
if (v_isSharedCheck_3550_ == 0)
{
v___x_3545_ = v_a_3542_;
v_isShared_3546_ = v_isSharedCheck_3550_;
goto v_resetjp_3544_;
}
else
{
lean_inc(v_val_3543_);
lean_dec(v_a_3542_);
v___x_3545_ = lean_box(0);
v_isShared_3546_ = v_isSharedCheck_3550_;
goto v_resetjp_3544_;
}
v_resetjp_3544_:
{
lean_object* v___x_3548_; 
if (v_isShared_3546_ == 0)
{
lean_ctor_set_tag(v___x_3545_, 1);
v___x_3548_ = v___x_3545_;
goto v_reusejp_3547_;
}
else
{
lean_object* v_reuseFailAlloc_3549_; 
v_reuseFailAlloc_3549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3549_, 0, v_val_3543_);
v___x_3548_ = v_reuseFailAlloc_3549_;
goto v_reusejp_3547_;
}
v_reusejp_3547_:
{
return v___x_3548_;
}
}
}
else
{
lean_object* v___x_3551_; 
lean_dec_ref(v_a_3542_);
v___x_3551_ = lean_box(0);
return v___x_3551_;
}
}
else
{
lean_object* v___x_3552_; 
lean_dec_ref(v_x_3541_);
v___x_3552_ = lean_box(0);
return v___x_3552_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isStringLit(lean_object* v_x_3553_){
_start:
{
if (lean_obj_tag(v_x_3553_) == 9)
{
lean_object* v_a_3554_; 
v_a_3554_ = lean_ctor_get(v_x_3553_, 0);
if (lean_obj_tag(v_a_3554_) == 1)
{
uint8_t v___x_3555_; 
v___x_3555_ = 1;
return v___x_3555_;
}
else
{
uint8_t v___x_3556_; 
v___x_3556_ = 0;
return v___x_3556_;
}
}
else
{
uint8_t v___x_3557_; 
v___x_3557_ = 0;
return v___x_3557_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isStringLit___boxed(lean_object* v_x_3558_){
_start:
{
uint8_t v_res_3559_; lean_object* v_r_3560_; 
v_res_3559_ = l_Lean_Expr_isStringLit(v_x_3558_);
lean_dec_ref(v_x_3558_);
v_r_3560_ = lean_box(v_res_3559_);
return v_r_3560_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isByteArrayLit(lean_object* v_x_3561_){
_start:
{
if (lean_obj_tag(v_x_3561_) == 9)
{
lean_object* v_a_3562_; 
v_a_3562_ = lean_ctor_get(v_x_3561_, 0);
if (lean_obj_tag(v_a_3562_) == 2)
{
uint8_t v___x_3563_; 
v___x_3563_ = 1;
return v___x_3563_;
}
else
{
uint8_t v___x_3564_; 
v___x_3564_ = 0;
return v___x_3564_;
}
}
else
{
uint8_t v___x_3565_; 
v___x_3565_ = 0;
return v___x_3565_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isByteArrayLit___boxed(lean_object* v_x_3566_){
_start:
{
uint8_t v_res_3567_; lean_object* v_r_3568_; 
v_res_3567_ = l_Lean_Expr_isByteArrayLit(v_x_3566_);
lean_dec_ref(v_x_3566_);
v_r_3568_ = lean_box(v_res_3567_);
return v_r_3568_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isCharLit(lean_object* v_x_3573_){
_start:
{
if (lean_obj_tag(v_x_3573_) == 5)
{
lean_object* v_fn_3574_; 
v_fn_3574_ = lean_ctor_get(v_x_3573_, 0);
if (lean_obj_tag(v_fn_3574_) == 4)
{
lean_object* v_arg_3575_; lean_object* v_declName_3576_; lean_object* v___x_3577_; uint8_t v___x_3578_; 
v_arg_3575_ = lean_ctor_get(v_x_3573_, 1);
v_declName_3576_ = lean_ctor_get(v_fn_3574_, 0);
v___x_3577_ = ((lean_object*)(l_Lean_Expr_isCharLit___closed__1));
v___x_3578_ = lean_name_eq(v_declName_3576_, v___x_3577_);
if (v___x_3578_ == 0)
{
return v___x_3578_;
}
else
{
uint8_t v___x_3579_; 
v___x_3579_ = l_Lean_Expr_isRawNatLit(v_arg_3575_);
return v___x_3579_;
}
}
else
{
uint8_t v___x_3580_; 
v___x_3580_ = 0;
return v___x_3580_;
}
}
else
{
uint8_t v___x_3581_; 
v___x_3581_ = 0;
return v___x_3581_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isCharLit___boxed(lean_object* v_x_3582_){
_start:
{
uint8_t v_res_3583_; lean_object* v_r_3584_; 
v_res_3583_ = l_Lean_Expr_isCharLit(v_x_3582_);
lean_dec_ref(v_x_3582_);
v_r_3584_ = lean_box(v_res_3583_);
return v_r_3584_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_constName_x21_spec__0(lean_object* v_msg_3585_){
_start:
{
lean_object* v___x_3586_; lean_object* v___x_3587_; 
v___x_3586_ = lean_box(0);
v___x_3587_ = lean_panic_fn_borrowed(v___x_3586_, v_msg_3585_);
return v___x_3587_;
}
}
static lean_object* _init_l_Lean_Expr_constName_x21___closed__2(void){
_start:
{
lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; 
v___x_3590_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__1));
v___x_3591_ = lean_unsigned_to_nat(17u);
v___x_3592_ = lean_unsigned_to_nat(1060u);
v___x_3593_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__0));
v___x_3594_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3595_ = l_mkPanicMessageWithDecl(v___x_3594_, v___x_3593_, v___x_3592_, v___x_3591_, v___x_3590_);
return v___x_3595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x21(lean_object* v_x_3596_){
_start:
{
if (lean_obj_tag(v_x_3596_) == 4)
{
lean_object* v_declName_3597_; 
v_declName_3597_ = lean_ctor_get(v_x_3596_, 0);
lean_inc(v_declName_3597_);
return v_declName_3597_;
}
else
{
lean_object* v___x_3598_; lean_object* v___x_3599_; 
v___x_3598_ = lean_obj_once(&l_Lean_Expr_constName_x21___closed__2, &l_Lean_Expr_constName_x21___closed__2_once, _init_l_Lean_Expr_constName_x21___closed__2);
v___x_3599_ = l_panic___at___00Lean_Expr_constName_x21_spec__0(v___x_3598_);
return v___x_3599_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x21___boxed(lean_object* v_x_3600_){
_start:
{
lean_object* v_res_3601_; 
v_res_3601_ = l_Lean_Expr_constName_x21(v_x_3600_);
lean_dec_ref(v_x_3600_);
return v_res_3601_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x3f(lean_object* v_x_3602_){
_start:
{
if (lean_obj_tag(v_x_3602_) == 4)
{
lean_object* v_declName_3603_; lean_object* v___x_3604_; 
v_declName_3603_ = lean_ctor_get(v_x_3602_, 0);
lean_inc(v_declName_3603_);
v___x_3604_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3604_, 0, v_declName_3603_);
return v___x_3604_;
}
else
{
lean_object* v___x_3605_; 
v___x_3605_ = lean_box(0);
return v___x_3605_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x3f___boxed(lean_object* v_x_3606_){
_start:
{
lean_object* v_res_3607_; 
v_res_3607_ = l_Lean_Expr_constName_x3f(v_x_3606_);
lean_dec_ref(v_x_3606_);
return v_res_3607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName(lean_object* v_e_3608_){
_start:
{
lean_object* v___x_3609_; 
v___x_3609_ = l_Lean_Expr_constName_x3f(v_e_3608_);
if (lean_obj_tag(v___x_3609_) == 0)
{
lean_object* v___x_3610_; 
v___x_3610_ = lean_box(0);
return v___x_3610_;
}
else
{
lean_object* v_val_3611_; 
v_val_3611_ = lean_ctor_get(v___x_3609_, 0);
lean_inc(v_val_3611_);
lean_dec_ref_known(v___x_3609_, 1);
return v_val_3611_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName___boxed(lean_object* v_e_3612_){
_start:
{
lean_object* v_res_3613_; 
v_res_3613_ = l_Lean_Expr_constName(v_e_3612_);
lean_dec_ref(v_e_3612_);
return v_res_3613_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_constLevels_x21_spec__0(lean_object* v_msg_3614_){
_start:
{
lean_object* v___x_3615_; lean_object* v___x_3616_; 
v___x_3615_ = lean_box(0);
v___x_3616_ = lean_panic_fn_borrowed(v___x_3615_, v_msg_3614_);
return v___x_3616_;
}
}
static lean_object* _init_l_Lean_Expr_constLevels_x21___closed__1(void){
_start:
{
lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; 
v___x_3618_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__1));
v___x_3619_ = lean_unsigned_to_nat(18u);
v___x_3620_ = lean_unsigned_to_nat(1080u);
v___x_3621_ = ((lean_object*)(l_Lean_Expr_constLevels_x21___closed__0));
v___x_3622_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3623_ = l_mkPanicMessageWithDecl(v___x_3622_, v___x_3621_, v___x_3620_, v___x_3619_, v___x_3618_);
return v___x_3623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constLevels_x21(lean_object* v_x_3624_){
_start:
{
if (lean_obj_tag(v_x_3624_) == 4)
{
lean_object* v_us_3625_; 
v_us_3625_ = lean_ctor_get(v_x_3624_, 1);
lean_inc(v_us_3625_);
return v_us_3625_;
}
else
{
lean_object* v___x_3626_; lean_object* v___x_3627_; 
v___x_3626_ = lean_obj_once(&l_Lean_Expr_constLevels_x21___closed__1, &l_Lean_Expr_constLevels_x21___closed__1_once, _init_l_Lean_Expr_constLevels_x21___closed__1);
v___x_3627_ = l_panic___at___00Lean_Expr_constLevels_x21_spec__0(v___x_3626_);
return v___x_3627_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constLevels_x21___boxed(lean_object* v_x_3628_){
_start:
{
lean_object* v_res_3629_; 
v_res_3629_ = l_Lean_Expr_constLevels_x21(v_x_3628_);
lean_dec_ref(v_x_3628_);
return v_res_3629_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(lean_object* v_msg_3630_){
_start:
{
lean_object* v___x_3631_; lean_object* v___x_3632_; 
v___x_3631_ = lean_unsigned_to_nat(0u);
v___x_3632_ = lean_panic_fn_borrowed(v___x_3631_, v_msg_3630_);
return v___x_3632_;
}
}
static lean_object* _init_l_Lean_Expr_bvarIdx_x21___closed__2(void){
_start:
{
lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; 
v___x_3635_ = ((lean_object*)(l_Lean_Expr_bvarIdx_x21___closed__1));
v___x_3636_ = lean_unsigned_to_nat(16u);
v___x_3637_ = lean_unsigned_to_nat(1084u);
v___x_3638_ = ((lean_object*)(l_Lean_Expr_bvarIdx_x21___closed__0));
v___x_3639_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3640_ = l_mkPanicMessageWithDecl(v___x_3639_, v___x_3638_, v___x_3637_, v___x_3636_, v___x_3635_);
return v___x_3640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvarIdx_x21(lean_object* v_x_3641_){
_start:
{
if (lean_obj_tag(v_x_3641_) == 0)
{
lean_object* v_deBruijnIndex_3642_; 
v_deBruijnIndex_3642_ = lean_ctor_get(v_x_3641_, 0);
lean_inc(v_deBruijnIndex_3642_);
return v_deBruijnIndex_3642_;
}
else
{
lean_object* v___x_3643_; lean_object* v___x_3644_; 
v___x_3643_ = lean_obj_once(&l_Lean_Expr_bvarIdx_x21___closed__2, &l_Lean_Expr_bvarIdx_x21___closed__2_once, _init_l_Lean_Expr_bvarIdx_x21___closed__2);
v___x_3644_ = l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(v___x_3643_);
return v___x_3644_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvarIdx_x21___boxed(lean_object* v_x_3645_){
_start:
{
lean_object* v_res_3646_; 
v_res_3646_ = l_Lean_Expr_bvarIdx_x21(v_x_3645_);
lean_dec_ref(v_x_3645_);
return v_res_3646_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_fvarId_x21_spec__0(lean_object* v_msg_3647_){
_start:
{
lean_object* v___x_3648_; lean_object* v___x_3649_; 
v___x_3648_ = lean_box(0);
v___x_3649_ = lean_panic_fn_borrowed(v___x_3648_, v_msg_3647_);
return v___x_3649_;
}
}
static lean_object* _init_l_Lean_Expr_fvarId_x21___closed__2(void){
_start:
{
lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; 
v___x_3652_ = ((lean_object*)(l_Lean_Expr_fvarId_x21___closed__1));
v___x_3653_ = lean_unsigned_to_nat(14u);
v___x_3654_ = lean_unsigned_to_nat(1088u);
v___x_3655_ = ((lean_object*)(l_Lean_Expr_fvarId_x21___closed__0));
v___x_3656_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3657_ = l_mkPanicMessageWithDecl(v___x_3656_, v___x_3655_, v___x_3654_, v___x_3653_, v___x_3652_);
return v___x_3657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x21(lean_object* v_x_3658_){
_start:
{
if (lean_obj_tag(v_x_3658_) == 1)
{
lean_object* v_fvarId_3659_; 
v_fvarId_3659_ = lean_ctor_get(v_x_3658_, 0);
lean_inc(v_fvarId_3659_);
return v_fvarId_3659_;
}
else
{
lean_object* v___x_3660_; lean_object* v___x_3661_; 
v___x_3660_ = lean_obj_once(&l_Lean_Expr_fvarId_x21___closed__2, &l_Lean_Expr_fvarId_x21___closed__2_once, _init_l_Lean_Expr_fvarId_x21___closed__2);
v___x_3661_ = l_panic___at___00Lean_Expr_fvarId_x21_spec__0(v___x_3660_);
return v___x_3661_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x21___boxed(lean_object* v_x_3662_){
_start:
{
lean_object* v_res_3663_; 
v_res_3663_ = l_Lean_Expr_fvarId_x21(v_x_3662_);
lean_dec_ref(v_x_3662_);
return v_res_3663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x3f(lean_object* v_x_3664_){
_start:
{
if (lean_obj_tag(v_x_3664_) == 1)
{
lean_object* v_fvarId_3665_; lean_object* v___x_3666_; 
v_fvarId_3665_ = lean_ctor_get(v_x_3664_, 0);
lean_inc(v_fvarId_3665_);
v___x_3666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3666_, 0, v_fvarId_3665_);
return v___x_3666_;
}
else
{
lean_object* v___x_3667_; 
v___x_3667_ = lean_box(0);
return v___x_3667_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x3f___boxed(lean_object* v_x_3668_){
_start:
{
lean_object* v_res_3669_; 
v_res_3669_ = l_Lean_Expr_fvarId_x3f(v_x_3668_);
lean_dec_ref(v_x_3668_);
return v_res_3669_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_mvarId_x21_spec__0(lean_object* v_msg_3670_){
_start:
{
lean_object* v___x_3671_; lean_object* v___x_3672_; 
v___x_3671_ = lean_box(0);
v___x_3672_ = lean_panic_fn_borrowed(v___x_3671_, v_msg_3670_);
return v___x_3672_;
}
}
static lean_object* _init_l_Lean_Expr_mvarId_x21___closed__2(void){
_start:
{
lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; 
v___x_3675_ = ((lean_object*)(l_Lean_Expr_mvarId_x21___closed__1));
v___x_3676_ = lean_unsigned_to_nat(14u);
v___x_3677_ = lean_unsigned_to_nat(1096u);
v___x_3678_ = ((lean_object*)(l_Lean_Expr_mvarId_x21___closed__0));
v___x_3679_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3680_ = l_mkPanicMessageWithDecl(v___x_3679_, v___x_3678_, v___x_3677_, v___x_3676_, v___x_3675_);
return v___x_3680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvarId_x21(lean_object* v_x_3681_){
_start:
{
if (lean_obj_tag(v_x_3681_) == 2)
{
lean_object* v_mvarId_3682_; 
v_mvarId_3682_ = lean_ctor_get(v_x_3681_, 0);
lean_inc(v_mvarId_3682_);
return v_mvarId_3682_;
}
else
{
lean_object* v___x_3683_; lean_object* v___x_3684_; 
v___x_3683_ = lean_obj_once(&l_Lean_Expr_mvarId_x21___closed__2, &l_Lean_Expr_mvarId_x21___closed__2_once, _init_l_Lean_Expr_mvarId_x21___closed__2);
v___x_3684_ = l_panic___at___00Lean_Expr_mvarId_x21_spec__0(v___x_3683_);
return v___x_3684_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvarId_x21___boxed(lean_object* v_x_3685_){
_start:
{
lean_object* v_res_3686_; 
v_res_3686_ = l_Lean_Expr_mvarId_x21(v_x_3685_);
lean_dec_ref(v_x_3685_);
return v_res_3686_;
}
}
static lean_object* _init_l_Lean_Expr_bindingName_x21___closed__2(void){
_start:
{
lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; 
v___x_3689_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3690_ = lean_unsigned_to_nat(23u);
v___x_3691_ = lean_unsigned_to_nat(1101u);
v___x_3692_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__0));
v___x_3693_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3694_ = l_mkPanicMessageWithDecl(v___x_3693_, v___x_3692_, v___x_3691_, v___x_3690_, v___x_3689_);
return v___x_3694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingName_x21(lean_object* v_x_3695_){
_start:
{
switch(lean_obj_tag(v_x_3695_))
{
case 7:
{
lean_object* v_binderName_3696_; 
v_binderName_3696_ = lean_ctor_get(v_x_3695_, 0);
lean_inc(v_binderName_3696_);
return v_binderName_3696_;
}
case 6:
{
lean_object* v_binderName_3697_; 
v_binderName_3697_ = lean_ctor_get(v_x_3695_, 0);
lean_inc(v_binderName_3697_);
return v_binderName_3697_;
}
default: 
{
lean_object* v___x_3698_; lean_object* v___x_3699_; 
v___x_3698_ = lean_obj_once(&l_Lean_Expr_bindingName_x21___closed__2, &l_Lean_Expr_bindingName_x21___closed__2_once, _init_l_Lean_Expr_bindingName_x21___closed__2);
v___x_3699_ = l_panic___at___00Lean_Expr_constName_x21_spec__0(v___x_3698_);
return v___x_3699_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingName_x21___boxed(lean_object* v_x_3700_){
_start:
{
lean_object* v_res_3701_; 
v_res_3701_ = l_Lean_Expr_bindingName_x21(v_x_3700_);
lean_dec_ref(v_x_3700_);
return v_res_3701_;
}
}
static lean_object* _init_l_Lean_Expr_bindingDomain_x21___closed__1(void){
_start:
{
lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; 
v___x_3703_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3704_ = lean_unsigned_to_nat(23u);
v___x_3705_ = lean_unsigned_to_nat(1106u);
v___x_3706_ = ((lean_object*)(l_Lean_Expr_bindingDomain_x21___closed__0));
v___x_3707_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3708_ = l_mkPanicMessageWithDecl(v___x_3707_, v___x_3706_, v___x_3705_, v___x_3704_, v___x_3703_);
return v___x_3708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingDomain_x21(lean_object* v_x_3709_){
_start:
{
switch(lean_obj_tag(v_x_3709_))
{
case 7:
{
lean_object* v_binderType_3710_; 
v_binderType_3710_ = lean_ctor_get(v_x_3709_, 1);
lean_inc_ref(v_binderType_3710_);
return v_binderType_3710_;
}
case 6:
{
lean_object* v_binderType_3711_; 
v_binderType_3711_ = lean_ctor_get(v_x_3709_, 1);
lean_inc_ref(v_binderType_3711_);
return v_binderType_3711_;
}
default: 
{
lean_object* v___x_3712_; lean_object* v___x_3713_; 
v___x_3712_ = lean_obj_once(&l_Lean_Expr_bindingDomain_x21___closed__1, &l_Lean_Expr_bindingDomain_x21___closed__1_once, _init_l_Lean_Expr_bindingDomain_x21___closed__1);
v___x_3713_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3712_);
return v___x_3713_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingDomain_x21___boxed(lean_object* v_x_3714_){
_start:
{
lean_object* v_res_3715_; 
v_res_3715_ = l_Lean_Expr_bindingDomain_x21(v_x_3714_);
lean_dec_ref(v_x_3714_);
return v_res_3715_;
}
}
static lean_object* _init_l_Lean_Expr_bindingBody_x21___closed__1(void){
_start:
{
lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; 
v___x_3717_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3718_ = lean_unsigned_to_nat(23u);
v___x_3719_ = lean_unsigned_to_nat(1111u);
v___x_3720_ = ((lean_object*)(l_Lean_Expr_bindingBody_x21___closed__0));
v___x_3721_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3722_ = l_mkPanicMessageWithDecl(v___x_3721_, v___x_3720_, v___x_3719_, v___x_3718_, v___x_3717_);
return v___x_3722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingBody_x21(lean_object* v_x_3723_){
_start:
{
switch(lean_obj_tag(v_x_3723_))
{
case 7:
{
lean_object* v_body_3724_; 
v_body_3724_ = lean_ctor_get(v_x_3723_, 2);
lean_inc_ref(v_body_3724_);
return v_body_3724_;
}
case 6:
{
lean_object* v_body_3725_; 
v_body_3725_ = lean_ctor_get(v_x_3723_, 2);
lean_inc_ref(v_body_3725_);
return v_body_3725_;
}
default: 
{
lean_object* v___x_3726_; lean_object* v___x_3727_; 
v___x_3726_ = lean_obj_once(&l_Lean_Expr_bindingBody_x21___closed__1, &l_Lean_Expr_bindingBody_x21___closed__1_once, _init_l_Lean_Expr_bindingBody_x21___closed__1);
v___x_3727_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3726_);
return v___x_3727_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingBody_x21___boxed(lean_object* v_x_3728_){
_start:
{
lean_object* v_res_3729_; 
v_res_3729_ = l_Lean_Expr_bindingBody_x21(v_x_3728_);
lean_dec_ref(v_x_3728_);
return v_res_3729_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(lean_object* v_msg_3730_){
_start:
{
uint8_t v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; uint8_t v___x_3734_; 
v___x_3731_ = 0;
v___x_3732_ = lean_box(v___x_3731_);
v___x_3733_ = lean_panic_fn_borrowed(v___x_3732_, v_msg_3730_);
lean_dec(v___x_3732_);
v___x_3734_ = lean_unbox(v___x_3733_);
lean_dec(v___x_3733_);
return v___x_3734_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0___boxed(lean_object* v_msg_3735_){
_start:
{
uint8_t v_res_3736_; lean_object* v_r_3737_; 
v_res_3736_ = l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(v_msg_3735_);
v_r_3737_ = lean_box(v_res_3736_);
return v_r_3737_;
}
}
static lean_object* _init_l_Lean_Expr_bindingInfo_x21___closed__1(void){
_start:
{
lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; 
v___x_3739_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3740_ = lean_unsigned_to_nat(24u);
v___x_3741_ = lean_unsigned_to_nat(1116u);
v___x_3742_ = ((lean_object*)(l_Lean_Expr_bindingInfo_x21___closed__0));
v___x_3743_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3744_ = l_mkPanicMessageWithDecl(v___x_3743_, v___x_3742_, v___x_3741_, v___x_3740_, v___x_3739_);
return v___x_3744_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_bindingInfo_x21(lean_object* v_x_3745_){
_start:
{
switch(lean_obj_tag(v_x_3745_))
{
case 7:
{
uint8_t v_binderInfo_3746_; 
v_binderInfo_3746_ = lean_ctor_get_uint8(v_x_3745_, sizeof(void*)*3 + 8);
return v_binderInfo_3746_;
}
case 6:
{
uint8_t v_binderInfo_3747_; 
v_binderInfo_3747_ = lean_ctor_get_uint8(v_x_3745_, sizeof(void*)*3 + 8);
return v_binderInfo_3747_;
}
default: 
{
lean_object* v___x_3748_; uint8_t v___x_3749_; 
v___x_3748_ = lean_obj_once(&l_Lean_Expr_bindingInfo_x21___closed__1, &l_Lean_Expr_bindingInfo_x21___closed__1_once, _init_l_Lean_Expr_bindingInfo_x21___closed__1);
v___x_3749_ = l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(v___x_3748_);
return v___x_3749_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingInfo_x21___boxed(lean_object* v_x_3750_){
_start:
{
uint8_t v_res_3751_; lean_object* v_r_3752_; 
v_res_3751_ = l_Lean_Expr_bindingInfo_x21(v_x_3750_);
lean_dec_ref(v_x_3750_);
v_r_3752_ = lean_box(v_res_3751_);
return v_r_3752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___redArg(lean_object* v_x_3753_){
_start:
{
lean_object* v_binderName_3754_; 
v_binderName_3754_ = lean_ctor_get(v_x_3753_, 0);
lean_inc(v_binderName_3754_);
return v_binderName_3754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___redArg___boxed(lean_object* v_x_3755_){
_start:
{
lean_object* v_res_3756_; 
v_res_3756_ = l_Lean_Expr_forallName___redArg(v_x_3755_);
lean_dec_ref(v_x_3755_);
return v_res_3756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName(lean_object* v_x_3757_, lean_object* v_x_3758_){
_start:
{
lean_object* v_binderName_3759_; 
v_binderName_3759_ = lean_ctor_get(v_x_3757_, 0);
lean_inc(v_binderName_3759_);
return v_binderName_3759_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___boxed(lean_object* v_x_3760_, lean_object* v_x_3761_){
_start:
{
lean_object* v_res_3762_; 
v_res_3762_ = l_Lean_Expr_forallName(v_x_3760_, v_x_3761_);
lean_dec_ref(v_x_3760_);
return v_res_3762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___redArg(lean_object* v_x_3763_){
_start:
{
lean_object* v_binderType_3764_; 
v_binderType_3764_ = lean_ctor_get(v_x_3763_, 1);
lean_inc_ref(v_binderType_3764_);
return v_binderType_3764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___redArg___boxed(lean_object* v_x_3765_){
_start:
{
lean_object* v_res_3766_; 
v_res_3766_ = l_Lean_Expr_forallDomain___redArg(v_x_3765_);
lean_dec_ref(v_x_3765_);
return v_res_3766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain(lean_object* v_x_3767_, lean_object* v_x_3768_){
_start:
{
lean_object* v_binderType_3769_; 
v_binderType_3769_ = lean_ctor_get(v_x_3767_, 1);
lean_inc_ref(v_binderType_3769_);
return v_binderType_3769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___boxed(lean_object* v_x_3770_, lean_object* v_x_3771_){
_start:
{
lean_object* v_res_3772_; 
v_res_3772_ = l_Lean_Expr_forallDomain(v_x_3770_, v_x_3771_);
lean_dec_ref(v_x_3770_);
return v_res_3772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___redArg(lean_object* v_x_3773_){
_start:
{
lean_object* v_body_3774_; 
v_body_3774_ = lean_ctor_get(v_x_3773_, 2);
lean_inc_ref(v_body_3774_);
return v_body_3774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___redArg___boxed(lean_object* v_x_3775_){
_start:
{
lean_object* v_res_3776_; 
v_res_3776_ = l_Lean_Expr_forallBody___redArg(v_x_3775_);
lean_dec_ref(v_x_3775_);
return v_res_3776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody(lean_object* v_x_3777_, lean_object* v_x_3778_){
_start:
{
lean_object* v_body_3779_; 
v_body_3779_ = lean_ctor_get(v_x_3777_, 2);
lean_inc_ref(v_body_3779_);
return v_body_3779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___boxed(lean_object* v_x_3780_, lean_object* v_x_3781_){
_start:
{
lean_object* v_res_3782_; 
v_res_3782_ = l_Lean_Expr_forallBody(v_x_3780_, v_x_3781_);
lean_dec_ref(v_x_3780_);
return v_res_3782_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_forallInfo___redArg(lean_object* v_x_3783_){
_start:
{
uint8_t v_binderInfo_3784_; 
v_binderInfo_3784_ = lean_ctor_get_uint8(v_x_3783_, sizeof(void*)*3 + 8);
return v_binderInfo_3784_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallInfo___redArg___boxed(lean_object* v_x_3785_){
_start:
{
uint8_t v_res_3786_; lean_object* v_r_3787_; 
v_res_3786_ = l_Lean_Expr_forallInfo___redArg(v_x_3785_);
lean_dec_ref(v_x_3785_);
v_r_3787_ = lean_box(v_res_3786_);
return v_r_3787_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_forallInfo(lean_object* v_x_3788_, lean_object* v_x_3789_){
_start:
{
uint8_t v_binderInfo_3790_; 
v_binderInfo_3790_ = lean_ctor_get_uint8(v_x_3788_, sizeof(void*)*3 + 8);
return v_binderInfo_3790_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallInfo___boxed(lean_object* v_x_3791_, lean_object* v_x_3792_){
_start:
{
uint8_t v_res_3793_; lean_object* v_r_3794_; 
v_res_3793_ = l_Lean_Expr_forallInfo(v_x_3791_, v_x_3792_);
lean_dec_ref(v_x_3791_);
v_r_3794_ = lean_box(v_res_3793_);
return v_r_3794_;
}
}
static lean_object* _init_l_Lean_Expr_letName_x21___closed__2(void){
_start:
{
lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; 
v___x_3797_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3798_ = lean_unsigned_to_nat(17u);
v___x_3799_ = lean_unsigned_to_nat(1132u);
v___x_3800_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__0));
v___x_3801_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3802_ = l_mkPanicMessageWithDecl(v___x_3801_, v___x_3800_, v___x_3799_, v___x_3798_, v___x_3797_);
return v___x_3802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letName_x21(lean_object* v_x_3803_){
_start:
{
if (lean_obj_tag(v_x_3803_) == 8)
{
lean_object* v_declName_3804_; 
v_declName_3804_ = lean_ctor_get(v_x_3803_, 0);
lean_inc(v_declName_3804_);
return v_declName_3804_;
}
else
{
lean_object* v___x_3805_; lean_object* v___x_3806_; 
v___x_3805_ = lean_obj_once(&l_Lean_Expr_letName_x21___closed__2, &l_Lean_Expr_letName_x21___closed__2_once, _init_l_Lean_Expr_letName_x21___closed__2);
v___x_3806_ = l_panic___at___00Lean_Expr_constName_x21_spec__0(v___x_3805_);
return v___x_3806_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letName_x21___boxed(lean_object* v_x_3807_){
_start:
{
lean_object* v_res_3808_; 
v_res_3808_ = l_Lean_Expr_letName_x21(v_x_3807_);
lean_dec_ref(v_x_3807_);
return v_res_3808_;
}
}
static lean_object* _init_l_Lean_Expr_letType_x21___closed__1(void){
_start:
{
lean_object* v___x_3810_; lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; 
v___x_3810_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3811_ = lean_unsigned_to_nat(19u);
v___x_3812_ = lean_unsigned_to_nat(1136u);
v___x_3813_ = ((lean_object*)(l_Lean_Expr_letType_x21___closed__0));
v___x_3814_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3815_ = l_mkPanicMessageWithDecl(v___x_3814_, v___x_3813_, v___x_3812_, v___x_3811_, v___x_3810_);
return v___x_3815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letType_x21(lean_object* v_x_3816_){
_start:
{
if (lean_obj_tag(v_x_3816_) == 8)
{
lean_object* v_type_3817_; 
v_type_3817_ = lean_ctor_get(v_x_3816_, 1);
lean_inc_ref(v_type_3817_);
return v_type_3817_;
}
else
{
lean_object* v___x_3818_; lean_object* v___x_3819_; 
v___x_3818_ = lean_obj_once(&l_Lean_Expr_letType_x21___closed__1, &l_Lean_Expr_letType_x21___closed__1_once, _init_l_Lean_Expr_letType_x21___closed__1);
v___x_3819_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3818_);
return v___x_3819_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letType_x21___boxed(lean_object* v_x_3820_){
_start:
{
lean_object* v_res_3821_; 
v_res_3821_ = l_Lean_Expr_letType_x21(v_x_3820_);
lean_dec_ref(v_x_3820_);
return v_res_3821_;
}
}
static lean_object* _init_l_Lean_Expr_letValue_x21___closed__1(void){
_start:
{
lean_object* v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; 
v___x_3823_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3824_ = lean_unsigned_to_nat(21u);
v___x_3825_ = lean_unsigned_to_nat(1140u);
v___x_3826_ = ((lean_object*)(l_Lean_Expr_letValue_x21___closed__0));
v___x_3827_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3828_ = l_mkPanicMessageWithDecl(v___x_3827_, v___x_3826_, v___x_3825_, v___x_3824_, v___x_3823_);
return v___x_3828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letValue_x21(lean_object* v_x_3829_){
_start:
{
if (lean_obj_tag(v_x_3829_) == 8)
{
lean_object* v_value_3830_; 
v_value_3830_ = lean_ctor_get(v_x_3829_, 2);
lean_inc_ref(v_value_3830_);
return v_value_3830_;
}
else
{
lean_object* v___x_3831_; lean_object* v___x_3832_; 
v___x_3831_ = lean_obj_once(&l_Lean_Expr_letValue_x21___closed__1, &l_Lean_Expr_letValue_x21___closed__1_once, _init_l_Lean_Expr_letValue_x21___closed__1);
v___x_3832_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3831_);
return v___x_3832_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letValue_x21___boxed(lean_object* v_x_3833_){
_start:
{
lean_object* v_res_3834_; 
v_res_3834_ = l_Lean_Expr_letValue_x21(v_x_3833_);
lean_dec_ref(v_x_3833_);
return v_res_3834_;
}
}
static lean_object* _init_l_Lean_Expr_letBody_x21___closed__1(void){
_start:
{
lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; 
v___x_3836_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3837_ = lean_unsigned_to_nat(23u);
v___x_3838_ = lean_unsigned_to_nat(1144u);
v___x_3839_ = ((lean_object*)(l_Lean_Expr_letBody_x21___closed__0));
v___x_3840_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3841_ = l_mkPanicMessageWithDecl(v___x_3840_, v___x_3839_, v___x_3838_, v___x_3837_, v___x_3836_);
return v___x_3841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letBody_x21(lean_object* v_x_3842_){
_start:
{
if (lean_obj_tag(v_x_3842_) == 8)
{
lean_object* v_body_3843_; 
v_body_3843_ = lean_ctor_get(v_x_3842_, 3);
lean_inc_ref(v_body_3843_);
return v_body_3843_;
}
else
{
lean_object* v___x_3844_; lean_object* v___x_3845_; 
v___x_3844_ = lean_obj_once(&l_Lean_Expr_letBody_x21___closed__1, &l_Lean_Expr_letBody_x21___closed__1_once, _init_l_Lean_Expr_letBody_x21___closed__1);
v___x_3845_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3844_);
return v___x_3845_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letBody_x21___boxed(lean_object* v_x_3846_){
_start:
{
lean_object* v_res_3847_; 
v_res_3847_ = l_Lean_Expr_letBody_x21(v_x_3846_);
lean_dec_ref(v_x_3846_);
return v_res_3847_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Expr_letNondep_x21_spec__0(lean_object* v_msg_3848_){
_start:
{
uint8_t v___x_3849_; lean_object* v___x_3850_; lean_object* v___x_3851_; uint8_t v___x_3852_; 
v___x_3849_ = 0;
v___x_3850_ = lean_box(v___x_3849_);
v___x_3851_ = lean_panic_fn_borrowed(v___x_3850_, v_msg_3848_);
lean_dec(v___x_3850_);
v___x_3852_ = lean_unbox(v___x_3851_);
lean_dec(v___x_3851_);
return v___x_3852_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_letNondep_x21_spec__0___boxed(lean_object* v_msg_3853_){
_start:
{
uint8_t v_res_3854_; lean_object* v_r_3855_; 
v_res_3854_ = l_panic___at___00Lean_Expr_letNondep_x21_spec__0(v_msg_3853_);
v_r_3855_ = lean_box(v_res_3854_);
return v_r_3855_;
}
}
static lean_object* _init_l_Lean_Expr_letNondep_x21___closed__1(void){
_start:
{
lean_object* v___x_3857_; lean_object* v___x_3858_; lean_object* v___x_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; 
v___x_3857_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3858_ = lean_unsigned_to_nat(27u);
v___x_3859_ = lean_unsigned_to_nat(1148u);
v___x_3860_ = ((lean_object*)(l_Lean_Expr_letNondep_x21___closed__0));
v___x_3861_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3862_ = l_mkPanicMessageWithDecl(v___x_3861_, v___x_3860_, v___x_3859_, v___x_3858_, v___x_3857_);
return v___x_3862_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_letNondep_x21(lean_object* v_x_3863_){
_start:
{
if (lean_obj_tag(v_x_3863_) == 8)
{
uint8_t v_nondep_3864_; 
v_nondep_3864_ = lean_ctor_get_uint8(v_x_3863_, sizeof(void*)*4 + 8);
return v_nondep_3864_;
}
else
{
lean_object* v___x_3865_; uint8_t v___x_3866_; 
v___x_3865_ = lean_obj_once(&l_Lean_Expr_letNondep_x21___closed__1, &l_Lean_Expr_letNondep_x21___closed__1_once, _init_l_Lean_Expr_letNondep_x21___closed__1);
v___x_3866_ = l_panic___at___00Lean_Expr_letNondep_x21_spec__0(v___x_3865_);
return v___x_3866_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letNondep_x21___boxed(lean_object* v_x_3867_){
_start:
{
uint8_t v_res_3868_; lean_object* v_r_3869_; 
v_res_3868_ = l_Lean_Expr_letNondep_x21(v_x_3867_);
lean_dec_ref(v_x_3867_);
v_r_3869_ = lean_box(v_res_3868_);
return v_r_3869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_consumeMData(lean_object* v_x_3870_){
_start:
{
if (lean_obj_tag(v_x_3870_) == 10)
{
lean_object* v_expr_3871_; 
v_expr_3871_ = lean_ctor_get(v_x_3870_, 1);
v_x_3870_ = v_expr_3871_;
goto _start;
}
else
{
lean_inc_ref(v_x_3870_);
return v_x_3870_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_consumeMData___boxed(lean_object* v_x_3873_){
_start:
{
lean_object* v_res_3874_; 
v_res_3874_ = l_Lean_Expr_consumeMData(v_x_3873_);
lean_dec_ref(v_x_3873_);
return v_res_3874_;
}
}
static lean_object* _init_l_Lean_Expr_mdataExpr_x21___closed__2(void){
_start:
{
lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___x_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; 
v___x_3877_ = ((lean_object*)(l_Lean_Expr_mdataExpr_x21___closed__1));
v___x_3878_ = lean_unsigned_to_nat(17u);
v___x_3879_ = lean_unsigned_to_nat(1156u);
v___x_3880_ = ((lean_object*)(l_Lean_Expr_mdataExpr_x21___closed__0));
v___x_3881_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3882_ = l_mkPanicMessageWithDecl(v___x_3881_, v___x_3880_, v___x_3879_, v___x_3878_, v___x_3877_);
return v___x_3882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdataExpr_x21(lean_object* v_x_3883_){
_start:
{
if (lean_obj_tag(v_x_3883_) == 10)
{
lean_object* v_expr_3884_; 
v_expr_3884_ = lean_ctor_get(v_x_3883_, 1);
lean_inc_ref(v_expr_3884_);
return v_expr_3884_;
}
else
{
lean_object* v___x_3885_; lean_object* v___x_3886_; 
v___x_3885_ = lean_obj_once(&l_Lean_Expr_mdataExpr_x21___closed__2, &l_Lean_Expr_mdataExpr_x21___closed__2_once, _init_l_Lean_Expr_mdataExpr_x21___closed__2);
v___x_3886_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3885_);
return v___x_3886_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdataExpr_x21___boxed(lean_object* v_x_3887_){
_start:
{
lean_object* v_res_3888_; 
v_res_3888_ = l_Lean_Expr_mdataExpr_x21(v_x_3887_);
lean_dec_ref(v_x_3887_);
return v_res_3888_;
}
}
static lean_object* _init_l_Lean_Expr_projExpr_x21___closed__2(void){
_start:
{
lean_object* v___x_3891_; lean_object* v___x_3892_; lean_object* v___x_3893_; lean_object* v___x_3894_; lean_object* v___x_3895_; lean_object* v___x_3896_; 
v___x_3891_ = ((lean_object*)(l_Lean_Expr_projExpr_x21___closed__1));
v___x_3892_ = lean_unsigned_to_nat(18u);
v___x_3893_ = lean_unsigned_to_nat(1160u);
v___x_3894_ = ((lean_object*)(l_Lean_Expr_projExpr_x21___closed__0));
v___x_3895_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3896_ = l_mkPanicMessageWithDecl(v___x_3895_, v___x_3894_, v___x_3893_, v___x_3892_, v___x_3891_);
return v___x_3896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projExpr_x21(lean_object* v_x_3897_){
_start:
{
if (lean_obj_tag(v_x_3897_) == 11)
{
lean_object* v_struct_3898_; 
v_struct_3898_ = lean_ctor_get(v_x_3897_, 2);
lean_inc_ref(v_struct_3898_);
return v_struct_3898_;
}
else
{
lean_object* v___x_3899_; lean_object* v___x_3900_; 
v___x_3899_ = lean_obj_once(&l_Lean_Expr_projExpr_x21___closed__2, &l_Lean_Expr_projExpr_x21___closed__2_once, _init_l_Lean_Expr_projExpr_x21___closed__2);
v___x_3900_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3899_);
return v___x_3900_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projExpr_x21___boxed(lean_object* v_x_3901_){
_start:
{
lean_object* v_res_3902_; 
v_res_3902_ = l_Lean_Expr_projExpr_x21(v_x_3901_);
lean_dec_ref(v_x_3901_);
return v_res_3902_;
}
}
static lean_object* _init_l_Lean_Expr_projIdx_x21___closed__1(void){
_start:
{
lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; 
v___x_3904_ = ((lean_object*)(l_Lean_Expr_projExpr_x21___closed__1));
v___x_3905_ = lean_unsigned_to_nat(18u);
v___x_3906_ = lean_unsigned_to_nat(1164u);
v___x_3907_ = ((lean_object*)(l_Lean_Expr_projIdx_x21___closed__0));
v___x_3908_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3909_ = l_mkPanicMessageWithDecl(v___x_3908_, v___x_3907_, v___x_3906_, v___x_3905_, v___x_3904_);
return v___x_3909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projIdx_x21(lean_object* v_x_3910_){
_start:
{
if (lean_obj_tag(v_x_3910_) == 11)
{
lean_object* v_idx_3911_; 
v_idx_3911_ = lean_ctor_get(v_x_3910_, 1);
lean_inc(v_idx_3911_);
return v_idx_3911_;
}
else
{
lean_object* v___x_3912_; lean_object* v___x_3913_; 
v___x_3912_ = lean_obj_once(&l_Lean_Expr_projIdx_x21___closed__1, &l_Lean_Expr_projIdx_x21___closed__1_once, _init_l_Lean_Expr_projIdx_x21___closed__1);
v___x_3913_ = l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(v___x_3912_);
return v___x_3913_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projIdx_x21___boxed(lean_object* v_x_3914_){
_start:
{
lean_object* v_res_3915_; 
v_res_3915_ = l_Lean_Expr_projIdx_x21(v_x_3914_);
lean_dec_ref(v_x_3914_);
return v_res_3915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBody(lean_object* v_x_3916_){
_start:
{
if (lean_obj_tag(v_x_3916_) == 7)
{
lean_object* v_body_3917_; 
v_body_3917_ = lean_ctor_get(v_x_3916_, 2);
v_x_3916_ = v_body_3917_;
goto _start;
}
else
{
lean_inc_ref(v_x_3916_);
return v_x_3916_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBody___boxed(lean_object* v_x_3919_){
_start:
{
lean_object* v_res_3920_; 
v_res_3920_ = l_Lean_Expr_getForallBody(v_x_3919_);
lean_dec_ref(v_x_3919_);
return v_res_3920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBodyMaxDepth(lean_object* v_x_3921_, lean_object* v_x_3922_){
_start:
{
lean_object* v_zero_3923_; uint8_t v_isZero_3924_; 
v_zero_3923_ = lean_unsigned_to_nat(0u);
v_isZero_3924_ = lean_nat_dec_eq(v_x_3921_, v_zero_3923_);
if (v_isZero_3924_ == 1)
{
lean_dec(v_x_3921_);
lean_inc_ref(v_x_3922_);
return v_x_3922_;
}
else
{
if (lean_obj_tag(v_x_3922_) == 7)
{
lean_object* v_body_3925_; lean_object* v_one_3926_; lean_object* v_n_3927_; 
v_body_3925_ = lean_ctor_get(v_x_3922_, 2);
v_one_3926_ = lean_unsigned_to_nat(1u);
v_n_3927_ = lean_nat_sub(v_x_3921_, v_one_3926_);
lean_dec(v_x_3921_);
v_x_3921_ = v_n_3927_;
v_x_3922_ = v_body_3925_;
goto _start;
}
else
{
lean_dec(v_x_3921_);
lean_inc_ref(v_x_3922_);
return v_x_3922_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBodyMaxDepth___boxed(lean_object* v_x_3929_, lean_object* v_x_3930_){
_start:
{
lean_object* v_res_3931_; 
v_res_3931_ = l_Lean_Expr_getForallBodyMaxDepth(v_x_3929_, v_x_3930_);
lean_dec_ref(v_x_3930_);
return v_res_3931_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBinderNames(lean_object* v_x_3932_){
_start:
{
if (lean_obj_tag(v_x_3932_) == 7)
{
lean_object* v_binderName_3933_; lean_object* v_body_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; 
v_binderName_3933_ = lean_ctor_get(v_x_3932_, 0);
v_body_3934_ = lean_ctor_get(v_x_3932_, 2);
v___x_3935_ = l_Lean_Expr_getForallBinderNames(v_body_3934_);
lean_inc(v_binderName_3933_);
v___x_3936_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3936_, 0, v_binderName_3933_);
lean_ctor_set(v___x_3936_, 1, v___x_3935_);
return v___x_3936_;
}
else
{
lean_object* v___x_3937_; 
v___x_3937_ = lean_box(0);
return v___x_3937_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBinderNames___boxed(lean_object* v_x_3938_){
_start:
{
lean_object* v_res_3939_; 
v_res_3939_ = l_Lean_Expr_getForallBinderNames(v_x_3938_);
lean_dec_ref(v_x_3938_);
return v_res_3939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadForalls(lean_object* v_x_3940_){
_start:
{
switch(lean_obj_tag(v_x_3940_))
{
case 10:
{
lean_object* v_expr_3941_; 
v_expr_3941_ = lean_ctor_get(v_x_3940_, 1);
v_x_3940_ = v_expr_3941_;
goto _start;
}
case 7:
{
lean_object* v_body_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; 
v_body_3943_ = lean_ctor_get(v_x_3940_, 2);
v___x_3944_ = l_Lean_Expr_getNumHeadForalls(v_body_3943_);
v___x_3945_ = lean_unsigned_to_nat(1u);
v___x_3946_ = lean_nat_add(v___x_3944_, v___x_3945_);
lean_dec(v___x_3944_);
return v___x_3946_;
}
default: 
{
lean_object* v___x_3947_; 
v___x_3947_ = lean_unsigned_to_nat(0u);
return v___x_3947_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadForalls___boxed(lean_object* v_x_3948_){
_start:
{
lean_object* v_res_3949_; 
v_res_3949_ = l_Lean_Expr_getNumHeadForalls(v_x_3948_);
lean_dec_ref(v_x_3948_);
return v_res_3949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn(lean_object* v_x_3950_){
_start:
{
if (lean_obj_tag(v_x_3950_) == 5)
{
lean_object* v_fn_3951_; 
v_fn_3951_ = lean_ctor_get(v_x_3950_, 0);
v_x_3950_ = v_fn_3951_;
goto _start;
}
else
{
lean_inc_ref(v_x_3950_);
return v_x_3950_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn___boxed(lean_object* v_x_3953_){
_start:
{
lean_object* v_res_3954_; 
v_res_3954_ = l_Lean_Expr_getAppFn(v_x_3953_);
lean_dec_ref(v_x_3953_);
return v_res_3954_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn_x27(lean_object* v_x_3955_){
_start:
{
switch(lean_obj_tag(v_x_3955_))
{
case 5:
{
lean_object* v_fn_3956_; 
v_fn_3956_ = lean_ctor_get(v_x_3955_, 0);
v_x_3955_ = v_fn_3956_;
goto _start;
}
case 10:
{
lean_object* v_expr_3958_; 
v_expr_3958_ = lean_ctor_get(v_x_3955_, 1);
v_x_3955_ = v_expr_3958_;
goto _start;
}
default: 
{
lean_inc_ref(v_x_3955_);
return v_x_3955_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn_x27___boxed(lean_object* v_x_3960_){
_start:
{
lean_object* v_res_3961_; 
v_res_3961_ = l_Lean_Expr_getAppFn_x27(v_x_3960_);
lean_dec_ref(v_x_3960_);
return v_res_3961_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOf(lean_object* v_e_3962_, lean_object* v_n_3963_){
_start:
{
lean_object* v___x_3964_; 
v___x_3964_ = l_Lean_Expr_getAppFn(v_e_3962_);
if (lean_obj_tag(v___x_3964_) == 4)
{
lean_object* v_declName_3965_; uint8_t v___x_3966_; 
v_declName_3965_ = lean_ctor_get(v___x_3964_, 0);
lean_inc(v_declName_3965_);
lean_dec_ref_known(v___x_3964_, 2);
v___x_3966_ = lean_name_eq(v_declName_3965_, v_n_3963_);
lean_dec(v_declName_3965_);
return v___x_3966_;
}
else
{
uint8_t v___x_3967_; 
lean_dec_ref(v___x_3964_);
v___x_3967_ = 0;
return v___x_3967_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOf___boxed(lean_object* v_e_3968_, lean_object* v_n_3969_){
_start:
{
uint8_t v_res_3970_; lean_object* v_r_3971_; 
v_res_3970_ = l_Lean_Expr_isAppOf(v_e_3968_, v_n_3969_);
lean_dec(v_n_3969_);
lean_dec_ref(v_e_3968_);
v_r_3971_ = lean_box(v_res_3970_);
return v_r_3971_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOfArity(lean_object* v_x_3972_, lean_object* v_x_3973_, lean_object* v_x_3974_){
_start:
{
switch(lean_obj_tag(v_x_3972_))
{
case 4:
{
lean_object* v_declName_3975_; lean_object* v___x_3976_; uint8_t v___x_3977_; 
v_declName_3975_ = lean_ctor_get(v_x_3972_, 0);
v___x_3976_ = lean_unsigned_to_nat(0u);
v___x_3977_ = lean_nat_dec_eq(v_x_3974_, v___x_3976_);
lean_dec(v_x_3974_);
if (v___x_3977_ == 0)
{
return v___x_3977_;
}
else
{
uint8_t v___x_3978_; 
v___x_3978_ = lean_name_eq(v_declName_3975_, v_x_3973_);
return v___x_3978_;
}
}
case 5:
{
lean_object* v_fn_3979_; lean_object* v_zero_3980_; uint8_t v_isZero_3981_; 
v_fn_3979_ = lean_ctor_get(v_x_3972_, 0);
v_zero_3980_ = lean_unsigned_to_nat(0u);
v_isZero_3981_ = lean_nat_dec_eq(v_x_3974_, v_zero_3980_);
if (v_isZero_3981_ == 0)
{
lean_object* v_one_3982_; lean_object* v_n_3983_; 
v_one_3982_ = lean_unsigned_to_nat(1u);
v_n_3983_ = lean_nat_sub(v_x_3974_, v_one_3982_);
lean_dec(v_x_3974_);
v_x_3972_ = v_fn_3979_;
v_x_3974_ = v_n_3983_;
goto _start;
}
else
{
uint8_t v___x_3985_; 
lean_dec(v_x_3974_);
v___x_3985_ = 0;
return v___x_3985_;
}
}
default: 
{
uint8_t v___x_3986_; 
lean_dec(v_x_3974_);
v___x_3986_ = 0;
return v___x_3986_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOfArity___boxed(lean_object* v_x_3987_, lean_object* v_x_3988_, lean_object* v_x_3989_){
_start:
{
uint8_t v_res_3990_; lean_object* v_r_3991_; 
v_res_3990_ = l_Lean_Expr_isAppOfArity(v_x_3987_, v_x_3988_, v_x_3989_);
lean_dec(v_x_3988_);
lean_dec_ref(v_x_3987_);
v_r_3991_ = lean_box(v_res_3990_);
return v_r_3991_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOfArity_x27(lean_object* v_x_3992_, lean_object* v_x_3993_, lean_object* v_x_3994_){
_start:
{
switch(lean_obj_tag(v_x_3992_))
{
case 10:
{
lean_object* v_expr_3995_; 
v_expr_3995_ = lean_ctor_get(v_x_3992_, 1);
v_x_3992_ = v_expr_3995_;
goto _start;
}
case 4:
{
lean_object* v_declName_3997_; lean_object* v___x_3998_; uint8_t v___x_3999_; 
v_declName_3997_ = lean_ctor_get(v_x_3992_, 0);
v___x_3998_ = lean_unsigned_to_nat(0u);
v___x_3999_ = lean_nat_dec_eq(v_x_3994_, v___x_3998_);
lean_dec(v_x_3994_);
if (v___x_3999_ == 0)
{
return v___x_3999_;
}
else
{
uint8_t v___x_4000_; 
v___x_4000_ = lean_name_eq(v_declName_3997_, v_x_3993_);
return v___x_4000_;
}
}
case 5:
{
lean_object* v_fn_4001_; lean_object* v_zero_4002_; uint8_t v_isZero_4003_; 
v_fn_4001_ = lean_ctor_get(v_x_3992_, 0);
v_zero_4002_ = lean_unsigned_to_nat(0u);
v_isZero_4003_ = lean_nat_dec_eq(v_x_3994_, v_zero_4002_);
if (v_isZero_4003_ == 0)
{
lean_object* v_one_4004_; lean_object* v_n_4005_; 
v_one_4004_ = lean_unsigned_to_nat(1u);
v_n_4005_ = lean_nat_sub(v_x_3994_, v_one_4004_);
lean_dec(v_x_3994_);
v_x_3992_ = v_fn_4001_;
v_x_3994_ = v_n_4005_;
goto _start;
}
else
{
uint8_t v___x_4007_; 
lean_dec(v_x_3994_);
v___x_4007_ = 0;
return v___x_4007_;
}
}
default: 
{
uint8_t v___x_4008_; 
lean_dec(v_x_3994_);
v___x_4008_ = 0;
return v___x_4008_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOfArity_x27___boxed(lean_object* v_x_4009_, lean_object* v_x_4010_, lean_object* v_x_4011_){
_start:
{
uint8_t v_res_4012_; lean_object* v_r_4013_; 
v_res_4012_ = l_Lean_Expr_isAppOfArity_x27(v_x_4009_, v_x_4010_, v_x_4011_);
lean_dec(v_x_4010_);
lean_dec_ref(v_x_4009_);
v_r_4013_ = lean_box(v_res_4012_);
return v_r_4013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(lean_object* v_x_4014_, lean_object* v_x_4015_){
_start:
{
if (lean_obj_tag(v_x_4014_) == 5)
{
lean_object* v_fn_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; 
v_fn_4016_ = lean_ctor_get(v_x_4014_, 0);
v___x_4017_ = lean_unsigned_to_nat(1u);
v___x_4018_ = lean_nat_add(v_x_4015_, v___x_4017_);
lean_dec(v_x_4015_);
v_x_4014_ = v_fn_4016_;
v_x_4015_ = v___x_4018_;
goto _start;
}
else
{
return v_x_4015_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux___boxed(lean_object* v_x_4020_, lean_object* v_x_4021_){
_start:
{
lean_object* v_res_4022_; 
v_res_4022_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(v_x_4020_, v_x_4021_);
lean_dec_ref(v_x_4020_);
return v_res_4022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs(lean_object* v_e_4023_){
_start:
{
lean_object* v___x_4024_; lean_object* v___x_4025_; 
v___x_4024_ = lean_unsigned_to_nat(0u);
v___x_4025_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(v_e_4023_, v___x_4024_);
return v___x_4025_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs___boxed(lean_object* v_e_4026_){
_start:
{
lean_object* v_res_4027_; 
v_res_4027_ = l_Lean_Expr_getAppNumArgs(v_e_4026_);
lean_dec_ref(v_e_4026_);
return v_res_4027_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(lean_object* v_a_4028_, lean_object* v_a_4029_){
_start:
{
switch(lean_obj_tag(v_a_4028_))
{
case 10:
{
lean_object* v_expr_4030_; 
v_expr_4030_ = lean_ctor_get(v_a_4028_, 1);
v_a_4028_ = v_expr_4030_;
goto _start;
}
case 5:
{
lean_object* v_fn_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; 
v_fn_4032_ = lean_ctor_get(v_a_4028_, 0);
v___x_4033_ = lean_unsigned_to_nat(1u);
v___x_4034_ = lean_nat_add(v_a_4029_, v___x_4033_);
lean_dec(v_a_4029_);
v_a_4028_ = v_fn_4032_;
v_a_4029_ = v___x_4034_;
goto _start;
}
default: 
{
return v_a_4029_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go___boxed(lean_object* v_a_4036_, lean_object* v_a_4037_){
_start:
{
lean_object* v_res_4038_; 
v_res_4038_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(v_a_4036_, v_a_4037_);
lean_dec_ref(v_a_4036_);
return v_res_4038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27(lean_object* v_e_4039_){
_start:
{
lean_object* v___x_4040_; lean_object* v___x_4041_; 
v___x_4040_ = lean_unsigned_to_nat(0u);
v___x_4041_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(v_e_4039_, v___x_4040_);
return v___x_4041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27___boxed(lean_object* v_e_4042_){
_start:
{
lean_object* v_res_4043_; 
v_res_4043_ = l_Lean_Expr_getAppNumArgs_x27(v_e_4042_);
lean_dec_ref(v_e_4042_);
return v_res_4043_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn(lean_object* v_x_4044_, lean_object* v_x_4045_){
_start:
{
lean_object* v_zero_4046_; uint8_t v_isZero_4047_; 
v_zero_4046_ = lean_unsigned_to_nat(0u);
v_isZero_4047_ = lean_nat_dec_eq(v_x_4044_, v_zero_4046_);
if (v_isZero_4047_ == 0)
{
if (lean_obj_tag(v_x_4045_) == 5)
{
lean_object* v_fn_4048_; lean_object* v_one_4049_; lean_object* v_n_4050_; 
v_fn_4048_ = lean_ctor_get(v_x_4045_, 0);
v_one_4049_ = lean_unsigned_to_nat(1u);
v_n_4050_ = lean_nat_sub(v_x_4044_, v_one_4049_);
lean_dec(v_x_4044_);
v_x_4044_ = v_n_4050_;
v_x_4045_ = v_fn_4048_;
goto _start;
}
else
{
lean_dec(v_x_4044_);
lean_inc_ref(v_x_4045_);
return v_x_4045_;
}
}
else
{
lean_dec(v_x_4044_);
lean_inc_ref(v_x_4045_);
return v_x_4045_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn___boxed(lean_object* v_x_4052_, lean_object* v_x_4053_){
_start:
{
lean_object* v_res_4054_; 
v_res_4054_ = l_Lean_Expr_getBoundedAppFn(v_x_4052_, v_x_4053_);
lean_dec_ref(v_x_4053_);
return v_res_4054_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object* v_x_4055_, lean_object* v_x_4056_, lean_object* v_x_4057_){
_start:
{
if (lean_obj_tag(v_x_4055_) == 5)
{
lean_object* v_fn_4058_; lean_object* v_arg_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; 
v_fn_4058_ = lean_ctor_get(v_x_4055_, 0);
lean_inc_ref(v_fn_4058_);
v_arg_4059_ = lean_ctor_get(v_x_4055_, 1);
lean_inc_ref(v_arg_4059_);
lean_dec_ref_known(v_x_4055_, 2);
v___x_4060_ = lean_array_set(v_x_4056_, v_x_4057_, v_arg_4059_);
v___x_4061_ = lean_unsigned_to_nat(1u);
v___x_4062_ = lean_nat_sub(v_x_4057_, v___x_4061_);
lean_dec(v_x_4057_);
v_x_4055_ = v_fn_4058_;
v_x_4056_ = v___x_4060_;
v_x_4057_ = v___x_4062_;
goto _start;
}
else
{
lean_dec(v_x_4057_);
lean_dec_ref(v_x_4055_);
return v_x_4056_;
}
}
}
static lean_object* _init_l_Lean_Expr_getAppArgs___closed__0(void){
_start:
{
lean_object* v___x_4064_; lean_object* v_dummy_4065_; 
v___x_4064_ = lean_box(0);
v_dummy_4065_ = l_Lean_Expr_sort___override(v___x_4064_);
return v_dummy_4065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgs(lean_object* v_e_4066_){
_start:
{
lean_object* v_dummy_4067_; lean_object* v_nargs_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; lean_object* v___x_4071_; lean_object* v___x_4072_; 
v_dummy_4067_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_4068_ = l_Lean_Expr_getAppNumArgs(v_e_4066_);
lean_inc(v_nargs_4068_);
v___x_4069_ = lean_mk_array(v_nargs_4068_, v_dummy_4067_);
v___x_4070_ = lean_unsigned_to_nat(1u);
v___x_4071_ = lean_nat_sub(v_nargs_4068_, v___x_4070_);
lean_dec(v_nargs_4068_);
v___x_4072_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_4066_, v___x_4069_, v___x_4071_);
return v___x_4072_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getBoundedAppArgsAux(lean_object* v_x_4073_, lean_object* v_x_4074_, lean_object* v_x_4075_){
_start:
{
if (lean_obj_tag(v_x_4073_) == 5)
{
lean_object* v_fn_4076_; lean_object* v_arg_4077_; lean_object* v_zero_4078_; uint8_t v_isZero_4079_; 
v_fn_4076_ = lean_ctor_get(v_x_4073_, 0);
lean_inc_ref(v_fn_4076_);
v_arg_4077_ = lean_ctor_get(v_x_4073_, 1);
lean_inc_ref(v_arg_4077_);
lean_dec_ref_known(v_x_4073_, 2);
v_zero_4078_ = lean_unsigned_to_nat(0u);
v_isZero_4079_ = lean_nat_dec_eq(v_x_4075_, v_zero_4078_);
if (v_isZero_4079_ == 0)
{
lean_object* v_one_4080_; lean_object* v_n_4081_; lean_object* v___x_4082_; 
v_one_4080_ = lean_unsigned_to_nat(1u);
v_n_4081_ = lean_nat_sub(v_x_4075_, v_one_4080_);
lean_dec(v_x_4075_);
v___x_4082_ = lean_array_set(v_x_4074_, v_n_4081_, v_arg_4077_);
v_x_4073_ = v_fn_4076_;
v_x_4074_ = v___x_4082_;
v_x_4075_ = v_n_4081_;
goto _start;
}
else
{
lean_dec_ref(v_arg_4077_);
lean_dec_ref(v_fn_4076_);
lean_dec(v_x_4075_);
return v_x_4074_;
}
}
else
{
lean_dec(v_x_4075_);
lean_dec_ref(v_x_4073_);
return v_x_4074_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppArgs(lean_object* v_maxArgs_4084_, lean_object* v_e_4085_){
_start:
{
lean_object* v_dummy_4086_; lean_object* v___y_4088_; lean_object* v___x_4091_; uint8_t v___x_4092_; 
v_dummy_4086_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v___x_4091_ = l_Lean_Expr_getAppNumArgs(v_e_4085_);
v___x_4092_ = lean_nat_dec_le(v_maxArgs_4084_, v___x_4091_);
if (v___x_4092_ == 0)
{
lean_dec(v_maxArgs_4084_);
v___y_4088_ = v___x_4091_;
goto v___jp_4087_;
}
else
{
lean_dec(v___x_4091_);
v___y_4088_ = v_maxArgs_4084_;
goto v___jp_4087_;
}
v___jp_4087_:
{
lean_object* v___x_4089_; lean_object* v___x_4090_; 
lean_inc(v___y_4088_);
v___x_4089_ = lean_mk_array(v___y_4088_, v_dummy_4086_);
v___x_4090_ = l___private_Lean_Expr_0__Lean_Expr_getBoundedAppArgsAux(v_e_4085_, v___x_4089_, v___y_4088_);
return v___x_4090_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object* v_x_4093_, lean_object* v_x_4094_){
_start:
{
if (lean_obj_tag(v_x_4093_) == 5)
{
lean_object* v_fn_4095_; lean_object* v_arg_4096_; lean_object* v___x_4097_; 
v_fn_4095_ = lean_ctor_get(v_x_4093_, 0);
lean_inc_ref(v_fn_4095_);
v_arg_4096_ = lean_ctor_get(v_x_4093_, 1);
lean_inc_ref(v_arg_4096_);
lean_dec_ref_known(v_x_4093_, 2);
v___x_4097_ = lean_array_push(v_x_4094_, v_arg_4096_);
v_x_4093_ = v_fn_4095_;
v_x_4094_ = v___x_4097_;
goto _start;
}
else
{
lean_dec_ref(v_x_4093_);
return v_x_4094_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppRevArgs(lean_object* v_e_4099_){
_start:
{
lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; 
v___x_4100_ = l_Lean_Expr_getAppNumArgs(v_e_4099_);
v___x_4101_ = lean_mk_empty_array_with_capacity(v___x_4100_);
lean_dec(v___x_4100_);
v___x_4102_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_4099_, v___x_4101_);
return v___x_4102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___redArg(lean_object* v_k_4103_, lean_object* v_x_4104_, lean_object* v_x_4105_, lean_object* v_x_4106_){
_start:
{
if (lean_obj_tag(v_x_4104_) == 5)
{
lean_object* v_fn_4107_; lean_object* v_arg_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; 
v_fn_4107_ = lean_ctor_get(v_x_4104_, 0);
lean_inc_ref(v_fn_4107_);
v_arg_4108_ = lean_ctor_get(v_x_4104_, 1);
lean_inc_ref(v_arg_4108_);
lean_dec_ref_known(v_x_4104_, 2);
v___x_4109_ = lean_array_set(v_x_4105_, v_x_4106_, v_arg_4108_);
v___x_4110_ = lean_unsigned_to_nat(1u);
v___x_4111_ = lean_nat_sub(v_x_4106_, v___x_4110_);
lean_dec(v_x_4106_);
v_x_4104_ = v_fn_4107_;
v_x_4105_ = v___x_4109_;
v_x_4106_ = v___x_4111_;
goto _start;
}
else
{
lean_object* v___x_4113_; 
lean_dec(v_x_4106_);
v___x_4113_ = lean_apply_2(v_k_4103_, v_x_4104_, v_x_4105_);
return v___x_4113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux(lean_object* v_00_u03b1_4114_, lean_object* v_k_4115_, lean_object* v_x_4116_, lean_object* v_x_4117_, lean_object* v_x_4118_){
_start:
{
lean_object* v___x_4119_; 
v___x_4119_ = l_Lean_Expr_withAppAux___redArg(v_k_4115_, v_x_4116_, v_x_4117_, v_x_4118_);
return v___x_4119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withApp___redArg(lean_object* v_e_4120_, lean_object* v_k_4121_){
_start:
{
lean_object* v_dummy_4122_; lean_object* v_nargs_4123_; lean_object* v___x_4124_; lean_object* v___x_4125_; lean_object* v___x_4126_; lean_object* v___x_4127_; 
v_dummy_4122_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_4123_ = l_Lean_Expr_getAppNumArgs(v_e_4120_);
lean_inc(v_nargs_4123_);
v___x_4124_ = lean_mk_array(v_nargs_4123_, v_dummy_4122_);
v___x_4125_ = lean_unsigned_to_nat(1u);
v___x_4126_ = lean_nat_sub(v_nargs_4123_, v___x_4125_);
lean_dec(v_nargs_4123_);
v___x_4127_ = l_Lean_Expr_withAppAux___redArg(v_k_4121_, v_e_4120_, v___x_4124_, v___x_4126_);
return v___x_4127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withApp(lean_object* v_00_u03b1_4128_, lean_object* v_e_4129_, lean_object* v_k_4130_){
_start:
{
lean_object* v_dummy_4131_; lean_object* v_nargs_4132_; lean_object* v___x_4133_; lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v___x_4136_; 
v_dummy_4131_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_4132_ = l_Lean_Expr_getAppNumArgs(v_e_4129_);
lean_inc(v_nargs_4132_);
v___x_4133_ = lean_mk_array(v_nargs_4132_, v_dummy_4131_);
v___x_4134_ = lean_unsigned_to_nat(1u);
v___x_4135_ = lean_nat_sub(v_nargs_4132_, v___x_4134_);
lean_dec(v_nargs_4132_);
v___x_4136_ = l_Lean_Expr_withAppAux___redArg(v_k_4130_, v_e_4129_, v___x_4133_, v___x_4135_);
return v___x_4136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_getAppFnArgs_spec__0(lean_object* v_x_4137_, lean_object* v_x_4138_, lean_object* v_x_4139_){
_start:
{
if (lean_obj_tag(v_x_4137_) == 5)
{
lean_object* v_fn_4140_; lean_object* v_arg_4141_; lean_object* v___x_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; 
v_fn_4140_ = lean_ctor_get(v_x_4137_, 0);
lean_inc_ref(v_fn_4140_);
v_arg_4141_ = lean_ctor_get(v_x_4137_, 1);
lean_inc_ref(v_arg_4141_);
lean_dec_ref_known(v_x_4137_, 2);
v___x_4142_ = lean_array_set(v_x_4138_, v_x_4139_, v_arg_4141_);
v___x_4143_ = lean_unsigned_to_nat(1u);
v___x_4144_ = lean_nat_sub(v_x_4139_, v___x_4143_);
lean_dec(v_x_4139_);
v_x_4137_ = v_fn_4140_;
v_x_4138_ = v___x_4142_;
v_x_4139_ = v___x_4144_;
goto _start;
}
else
{
lean_object* v___x_4146_; lean_object* v___x_4147_; 
lean_dec(v_x_4139_);
v___x_4146_ = l_Lean_Expr_constName(v_x_4137_);
lean_dec_ref(v_x_4137_);
v___x_4147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4147_, 0, v___x_4146_);
lean_ctor_set(v___x_4147_, 1, v_x_4138_);
return v___x_4147_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFnArgs(lean_object* v_e_4148_){
_start:
{
lean_object* v_dummy_4149_; lean_object* v_nargs_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; 
v_dummy_4149_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_4150_ = l_Lean_Expr_getAppNumArgs(v_e_4148_);
lean_inc(v_nargs_4150_);
v___x_4151_ = lean_mk_array(v_nargs_4150_, v_dummy_4149_);
v___x_4152_ = lean_unsigned_to_nat(1u);
v___x_4153_ = lean_nat_sub(v_nargs_4150_, v___x_4152_);
lean_dec(v_nargs_4150_);
v___x_4154_ = l_Lean_Expr_withAppAux___at___00Lean_Expr_getAppFnArgs_spec__0(v_e_4148_, v___x_4151_, v___x_4153_);
return v___x_4154_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0(void){
_start:
{
lean_object* v___x_4155_; 
v___x_4155_ = l_Array_instInhabited___redArg();
return v___x_4155_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0(lean_object* v_msg_4156_){
_start:
{
lean_object* v___x_4157_; lean_object* v___x_4158_; 
v___x_4157_ = lean_obj_once(&l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0, &l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0);
v___x_4158_ = lean_panic_fn_borrowed(v___x_4157_, v_msg_4156_);
return v___x_4158_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2(void){
_start:
{
lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; 
v___x_4161_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1));
v___x_4162_ = lean_unsigned_to_nat(27u);
v___x_4163_ = lean_unsigned_to_nat(1321u);
v___x_4164_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__0));
v___x_4165_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4166_ = l_mkPanicMessageWithDecl(v___x_4165_, v___x_4164_, v___x_4163_, v___x_4162_, v___x_4161_);
return v___x_4166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(lean_object* v_a_4167_, lean_object* v_a_4168_, lean_object* v_a_4169_){
_start:
{
lean_object* v_zero_4170_; uint8_t v_isZero_4171_; 
v_zero_4170_ = lean_unsigned_to_nat(0u);
v_isZero_4171_ = lean_nat_dec_eq(v_a_4167_, v_zero_4170_);
if (v_isZero_4171_ == 1)
{
lean_dec_ref(v_a_4168_);
lean_dec(v_a_4167_);
return v_a_4169_;
}
else
{
if (lean_obj_tag(v_a_4168_) == 5)
{
lean_object* v_fn_4172_; lean_object* v_arg_4173_; lean_object* v_one_4174_; lean_object* v_n_4175_; lean_object* v___x_4176_; 
v_fn_4172_ = lean_ctor_get(v_a_4168_, 0);
lean_inc_ref(v_fn_4172_);
v_arg_4173_ = lean_ctor_get(v_a_4168_, 1);
lean_inc_ref(v_arg_4173_);
lean_dec_ref_known(v_a_4168_, 2);
v_one_4174_ = lean_unsigned_to_nat(1u);
v_n_4175_ = lean_nat_sub(v_a_4167_, v_one_4174_);
lean_dec(v_a_4167_);
v___x_4176_ = lean_array_set(v_a_4169_, v_n_4175_, v_arg_4173_);
v_a_4167_ = v_n_4175_;
v_a_4168_ = v_fn_4172_;
v_a_4169_ = v___x_4176_;
goto _start;
}
else
{
lean_object* v___x_4178_; lean_object* v___x_4179_; 
lean_dec_ref(v_a_4169_);
lean_dec_ref(v_a_4168_);
lean_dec(v_a_4167_);
v___x_4178_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2, &l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2);
v___x_4179_ = l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0(v___x_4178_);
return v___x_4179_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgsN(lean_object* v_e_4180_, lean_object* v_n_4181_){
_start:
{
lean_object* v_dummy_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; 
v_dummy_4182_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
lean_inc(v_n_4181_);
v___x_4183_ = lean_mk_array(v_n_4181_, v_dummy_4182_);
v___x_4184_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_n_4181_, v_e_4180_, v___x_4183_);
return v___x_4184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN(lean_object* v_e_4185_, lean_object* v_n_4186_){
_start:
{
lean_object* v_zero_4187_; uint8_t v_isZero_4188_; 
v_zero_4187_ = lean_unsigned_to_nat(0u);
v_isZero_4188_ = lean_nat_dec_eq(v_n_4186_, v_zero_4187_);
if (v_isZero_4188_ == 1)
{
lean_dec(v_n_4186_);
lean_inc_ref(v_e_4185_);
return v_e_4185_;
}
else
{
if (lean_obj_tag(v_e_4185_) == 5)
{
lean_object* v_fn_4189_; lean_object* v_one_4190_; lean_object* v_n_4191_; 
v_fn_4189_ = lean_ctor_get(v_e_4185_, 0);
v_one_4190_ = lean_unsigned_to_nat(1u);
v_n_4191_ = lean_nat_sub(v_n_4186_, v_one_4190_);
lean_dec(v_n_4186_);
v_e_4185_ = v_fn_4189_;
v_n_4186_ = v_n_4191_;
goto _start;
}
else
{
lean_dec(v_n_4186_);
lean_inc_ref(v_e_4185_);
return v_e_4185_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN___boxed(lean_object* v_e_4193_, lean_object* v_n_4194_){
_start:
{
lean_object* v_res_4195_; 
v_res_4195_ = l_Lean_Expr_stripArgsN(v_e_4193_, v_n_4194_);
lean_dec_ref(v_e_4193_);
return v_res_4195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix(lean_object* v_e_4196_, lean_object* v_n_4197_){
_start:
{
lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; 
v___x_4198_ = l_Lean_Expr_getAppNumArgs(v_e_4196_);
v___x_4199_ = lean_nat_sub(v___x_4198_, v_n_4197_);
lean_dec(v___x_4198_);
v___x_4200_ = l_Lean_Expr_stripArgsN(v_e_4196_, v___x_4199_);
return v___x_4200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix___boxed(lean_object* v_e_4201_, lean_object* v_n_4202_){
_start:
{
lean_object* v_res_4203_; 
v_res_4203_ = l_Lean_Expr_getAppPrefix(v_e_4201_, v_n_4202_);
lean_dec(v_n_4202_);
lean_dec_ref(v_e_4201_);
return v_res_4203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___lam__0(lean_object* v_args_4204_, lean_object* v_inst_4205_, lean_object* v_f_4206_, lean_object* v_x_4207_){
_start:
{
size_t v_sz_4208_; size_t v___x_4209_; lean_object* v___x_4210_; 
v_sz_4208_ = lean_array_size(v_args_4204_);
v___x_4209_ = ((size_t)0ULL);
v___x_4210_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_4205_, v_f_4206_, v_sz_4208_, v___x_4209_, v_args_4204_);
return v___x_4210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___lam__1(lean_object* v_toFunctor_4212_, lean_object* v_inst_4213_, lean_object* v_f_4214_, lean_object* v_toSeq_4215_, lean_object* v_fn_4216_, lean_object* v_args_4217_){
_start:
{
lean_object* v_map_4218_; lean_object* v___f_4219_; lean_object* v___x_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; 
v_map_4218_ = lean_ctor_get(v_toFunctor_4212_, 0);
lean_inc(v_map_4218_);
lean_dec_ref(v_toFunctor_4212_);
lean_inc(v_f_4214_);
v___f_4219_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseApp___redArg___lam__0), 4, 3);
lean_closure_set(v___f_4219_, 0, v_args_4217_);
lean_closure_set(v___f_4219_, 1, v_inst_4213_);
lean_closure_set(v___f_4219_, 2, v_f_4214_);
v___x_4220_ = ((lean_object*)(l_Lean_Expr_traverseApp___redArg___lam__1___closed__0));
v___x_4221_ = lean_apply_1(v_f_4214_, v_fn_4216_);
v___x_4222_ = lean_apply_4(v_map_4218_, lean_box(0), lean_box(0), v___x_4220_, v___x_4221_);
v___x_4223_ = lean_apply_4(v_toSeq_4215_, lean_box(0), lean_box(0), v___x_4222_, v___f_4219_);
return v___x_4223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg(lean_object* v_inst_4224_, lean_object* v_f_4225_, lean_object* v_e_4226_){
_start:
{
lean_object* v_toApplicative_4227_; lean_object* v_toFunctor_4228_; lean_object* v_toSeq_4229_; lean_object* v___f_4230_; lean_object* v_dummy_4231_; lean_object* v_nargs_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; 
v_toApplicative_4227_ = lean_ctor_get(v_inst_4224_, 0);
v_toFunctor_4228_ = lean_ctor_get(v_toApplicative_4227_, 0);
lean_inc_ref(v_toFunctor_4228_);
v_toSeq_4229_ = lean_ctor_get(v_toApplicative_4227_, 2);
lean_inc(v_toSeq_4229_);
v___f_4230_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseApp___redArg___lam__1), 6, 4);
lean_closure_set(v___f_4230_, 0, v_toFunctor_4228_);
lean_closure_set(v___f_4230_, 1, v_inst_4224_);
lean_closure_set(v___f_4230_, 2, v_f_4225_);
lean_closure_set(v___f_4230_, 3, v_toSeq_4229_);
v_dummy_4231_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_4232_ = l_Lean_Expr_getAppNumArgs(v_e_4226_);
lean_inc(v_nargs_4232_);
v___x_4233_ = lean_mk_array(v_nargs_4232_, v_dummy_4231_);
v___x_4234_ = lean_unsigned_to_nat(1u);
v___x_4235_ = lean_nat_sub(v_nargs_4232_, v___x_4234_);
lean_dec(v_nargs_4232_);
v___x_4236_ = l_Lean_Expr_withAppAux___redArg(v___f_4230_, v_e_4226_, v___x_4233_, v___x_4235_);
return v___x_4236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp(lean_object* v_M_4237_, lean_object* v_inst_4238_, lean_object* v_f_4239_, lean_object* v_e_4240_){
_start:
{
lean_object* v___x_4241_; 
v___x_4241_ = l_Lean_Expr_traverseApp___redArg(v_inst_4238_, v_f_4239_, v_e_4240_);
return v___x_4241_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(lean_object* v_k_4242_, lean_object* v_x_4243_, lean_object* v_x_4244_){
_start:
{
if (lean_obj_tag(v_x_4243_) == 5)
{
lean_object* v_fn_4245_; lean_object* v_arg_4246_; lean_object* v___x_4247_; 
v_fn_4245_ = lean_ctor_get(v_x_4243_, 0);
lean_inc_ref(v_fn_4245_);
v_arg_4246_ = lean_ctor_get(v_x_4243_, 1);
lean_inc_ref(v_arg_4246_);
lean_dec_ref_known(v_x_4243_, 2);
v___x_4247_ = lean_array_push(v_x_4244_, v_arg_4246_);
v_x_4243_ = v_fn_4245_;
v_x_4244_ = v___x_4247_;
goto _start;
}
else
{
lean_object* v___x_4249_; 
v___x_4249_ = lean_apply_2(v_k_4242_, v_x_4243_, v_x_4244_);
return v___x_4249_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux(lean_object* v_00_u03b1_4250_, lean_object* v_k_4251_, lean_object* v_x_4252_, lean_object* v_x_4253_){
_start:
{
lean_object* v___x_4254_; 
v___x_4254_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4251_, v_x_4252_, v_x_4253_);
return v___x_4254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppRev___redArg(lean_object* v_e_4255_, lean_object* v_k_4256_){
_start:
{
lean_object* v___x_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; 
v___x_4257_ = l_Lean_Expr_getAppNumArgs(v_e_4255_);
v___x_4258_ = lean_mk_empty_array_with_capacity(v___x_4257_);
lean_dec(v___x_4257_);
v___x_4259_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4256_, v_e_4255_, v___x_4258_);
return v___x_4259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppRev(lean_object* v_00_u03b1_4260_, lean_object* v_e_4261_, lean_object* v_k_4262_){
_start:
{
lean_object* v___x_4263_; lean_object* v___x_4264_; lean_object* v___x_4265_; 
v___x_4263_ = l_Lean_Expr_getAppNumArgs(v_e_4261_);
v___x_4264_ = lean_mk_empty_array_with_capacity(v___x_4263_);
lean_dec(v___x_4263_);
v___x_4265_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4262_, v_e_4261_, v___x_4264_);
return v___x_4265_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArgD(lean_object* v_x_4266_, lean_object* v_x_4267_, lean_object* v_x_4268_){
_start:
{
if (lean_obj_tag(v_x_4266_) == 5)
{
lean_object* v_fn_4269_; lean_object* v_arg_4270_; lean_object* v_zero_4271_; uint8_t v_isZero_4272_; 
v_fn_4269_ = lean_ctor_get(v_x_4266_, 0);
v_arg_4270_ = lean_ctor_get(v_x_4266_, 1);
v_zero_4271_ = lean_unsigned_to_nat(0u);
v_isZero_4272_ = lean_nat_dec_eq(v_x_4267_, v_zero_4271_);
if (v_isZero_4272_ == 1)
{
lean_dec(v_x_4267_);
lean_inc_ref(v_arg_4270_);
return v_arg_4270_;
}
else
{
lean_object* v_one_4273_; lean_object* v_n_4274_; 
v_one_4273_ = lean_unsigned_to_nat(1u);
v_n_4274_ = lean_nat_sub(v_x_4267_, v_one_4273_);
lean_dec(v_x_4267_);
v_x_4266_ = v_fn_4269_;
v_x_4267_ = v_n_4274_;
goto _start;
}
}
else
{
lean_dec(v_x_4267_);
lean_inc_ref(v_x_4268_);
return v_x_4268_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArgD___boxed(lean_object* v_x_4276_, lean_object* v_x_4277_, lean_object* v_x_4278_){
_start:
{
lean_object* v_res_4279_; 
v_res_4279_ = l_Lean_Expr_getRevArgD(v_x_4276_, v_x_4277_, v_x_4278_);
lean_dec_ref(v_x_4278_);
lean_dec_ref(v_x_4276_);
return v_res_4279_;
}
}
static lean_object* _init_l_Lean_Expr_getRevArg_x21___closed__2(void){
_start:
{
lean_object* v___x_4282_; lean_object* v___x_4283_; lean_object* v___x_4284_; lean_object* v___x_4285_; lean_object* v___x_4286_; lean_object* v___x_4287_; 
v___x_4282_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21___closed__1));
v___x_4283_ = lean_unsigned_to_nat(20u);
v___x_4284_ = lean_unsigned_to_nat(1362u);
v___x_4285_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21___closed__0));
v___x_4286_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4287_ = l_mkPanicMessageWithDecl(v___x_4286_, v___x_4285_, v___x_4284_, v___x_4283_, v___x_4282_);
return v___x_4287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21(lean_object* v_x_4288_, lean_object* v_x_4289_){
_start:
{
if (lean_obj_tag(v_x_4288_) == 5)
{
lean_object* v_fn_4290_; lean_object* v_arg_4291_; lean_object* v_zero_4292_; uint8_t v_isZero_4293_; 
v_fn_4290_ = lean_ctor_get(v_x_4288_, 0);
v_arg_4291_ = lean_ctor_get(v_x_4288_, 1);
v_zero_4292_ = lean_unsigned_to_nat(0u);
v_isZero_4293_ = lean_nat_dec_eq(v_x_4289_, v_zero_4292_);
if (v_isZero_4293_ == 1)
{
lean_dec(v_x_4289_);
lean_inc_ref(v_arg_4291_);
return v_arg_4291_;
}
else
{
lean_object* v_one_4294_; lean_object* v_n_4295_; 
v_one_4294_ = lean_unsigned_to_nat(1u);
v_n_4295_ = lean_nat_sub(v_x_4289_, v_one_4294_);
lean_dec(v_x_4289_);
v_x_4288_ = v_fn_4290_;
v_x_4289_ = v_n_4295_;
goto _start;
}
}
else
{
lean_object* v___x_4297_; lean_object* v___x_4298_; 
lean_dec(v_x_4289_);
v___x_4297_ = lean_obj_once(&l_Lean_Expr_getRevArg_x21___closed__2, &l_Lean_Expr_getRevArg_x21___closed__2_once, _init_l_Lean_Expr_getRevArg_x21___closed__2);
v___x_4298_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_4297_);
return v___x_4298_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21___boxed(lean_object* v_x_4299_, lean_object* v_x_4300_){
_start:
{
lean_object* v_res_4301_; 
v_res_4301_ = l_Lean_Expr_getRevArg_x21(v_x_4299_, v_x_4300_);
lean_dec_ref(v_x_4299_);
return v_res_4301_;
}
}
static lean_object* _init_l_Lean_Expr_getRevArg_x21_x27___closed__1(void){
_start:
{
lean_object* v___x_4303_; lean_object* v___x_4304_; lean_object* v___x_4305_; lean_object* v___x_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; 
v___x_4303_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21___closed__1));
v___x_4304_ = lean_unsigned_to_nat(20u);
v___x_4305_ = lean_unsigned_to_nat(1369u);
v___x_4306_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21_x27___closed__0));
v___x_4307_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4308_ = l_mkPanicMessageWithDecl(v___x_4307_, v___x_4306_, v___x_4305_, v___x_4304_, v___x_4303_);
return v___x_4308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21_x27(lean_object* v_x_4309_, lean_object* v_x_4310_){
_start:
{
switch(lean_obj_tag(v_x_4309_))
{
case 10:
{
lean_object* v_expr_4311_; 
v_expr_4311_ = lean_ctor_get(v_x_4309_, 1);
v_x_4309_ = v_expr_4311_;
goto _start;
}
case 5:
{
lean_object* v_fn_4313_; lean_object* v_arg_4314_; lean_object* v_zero_4315_; uint8_t v_isZero_4316_; 
v_fn_4313_ = lean_ctor_get(v_x_4309_, 0);
v_arg_4314_ = lean_ctor_get(v_x_4309_, 1);
v_zero_4315_ = lean_unsigned_to_nat(0u);
v_isZero_4316_ = lean_nat_dec_eq(v_x_4310_, v_zero_4315_);
if (v_isZero_4316_ == 1)
{
lean_dec(v_x_4310_);
lean_inc_ref(v_arg_4314_);
return v_arg_4314_;
}
else
{
lean_object* v_one_4317_; lean_object* v_n_4318_; 
v_one_4317_ = lean_unsigned_to_nat(1u);
v_n_4318_ = lean_nat_sub(v_x_4310_, v_one_4317_);
lean_dec(v_x_4310_);
v_x_4309_ = v_fn_4313_;
v_x_4310_ = v_n_4318_;
goto _start;
}
}
default: 
{
lean_object* v___x_4320_; lean_object* v___x_4321_; 
lean_dec(v_x_4310_);
v___x_4320_ = lean_obj_once(&l_Lean_Expr_getRevArg_x21_x27___closed__1, &l_Lean_Expr_getRevArg_x21_x27___closed__1_once, _init_l_Lean_Expr_getRevArg_x21_x27___closed__1);
v___x_4321_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_4320_);
return v___x_4321_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21_x27___boxed(lean_object* v_x_4322_, lean_object* v_x_4323_){
_start:
{
lean_object* v_res_4324_; 
v_res_4324_ = l_Lean_Expr_getRevArg_x21_x27(v_x_4322_, v_x_4323_);
lean_dec_ref(v_x_4322_);
return v_res_4324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21(lean_object* v_e_4325_, lean_object* v_i_4326_, lean_object* v_n_4327_){
_start:
{
lean_object* v___x_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; lean_object* v___x_4331_; 
v___x_4328_ = lean_nat_sub(v_n_4327_, v_i_4326_);
v___x_4329_ = lean_unsigned_to_nat(1u);
v___x_4330_ = lean_nat_sub(v___x_4328_, v___x_4329_);
lean_dec(v___x_4328_);
v___x_4331_ = l_Lean_Expr_getRevArg_x21(v_e_4325_, v___x_4330_);
return v___x_4331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21___boxed(lean_object* v_e_4332_, lean_object* v_i_4333_, lean_object* v_n_4334_){
_start:
{
lean_object* v_res_4335_; 
v_res_4335_ = l_Lean_Expr_getArg_x21(v_e_4332_, v_i_4333_, v_n_4334_);
lean_dec(v_n_4334_);
lean_dec(v_i_4333_);
lean_dec_ref(v_e_4332_);
return v_res_4335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21_x27(lean_object* v_e_4336_, lean_object* v_i_4337_, lean_object* v_n_4338_){
_start:
{
lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; lean_object* v___x_4342_; 
v___x_4339_ = lean_nat_sub(v_n_4338_, v_i_4337_);
v___x_4340_ = lean_unsigned_to_nat(1u);
v___x_4341_ = lean_nat_sub(v___x_4339_, v___x_4340_);
lean_dec(v___x_4339_);
v___x_4342_ = l_Lean_Expr_getRevArg_x21_x27(v_e_4336_, v___x_4341_);
return v___x_4342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21_x27___boxed(lean_object* v_e_4343_, lean_object* v_i_4344_, lean_object* v_n_4345_){
_start:
{
lean_object* v_res_4346_; 
v_res_4346_ = l_Lean_Expr_getArg_x21_x27(v_e_4343_, v_i_4344_, v_n_4345_);
lean_dec(v_n_4345_);
lean_dec(v_i_4344_);
lean_dec_ref(v_e_4343_);
return v_res_4346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArgD(lean_object* v_e_4347_, lean_object* v_i_4348_, lean_object* v_v_u2080_4349_, lean_object* v_n_4350_){
_start:
{
lean_object* v___x_4351_; lean_object* v___x_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; 
v___x_4351_ = lean_nat_sub(v_n_4350_, v_i_4348_);
v___x_4352_ = lean_unsigned_to_nat(1u);
v___x_4353_ = lean_nat_sub(v___x_4351_, v___x_4352_);
lean_dec(v___x_4351_);
v___x_4354_ = l_Lean_Expr_getRevArgD(v_e_4347_, v___x_4353_, v_v_u2080_4349_);
return v___x_4354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArgD___boxed(lean_object* v_e_4355_, lean_object* v_i_4356_, lean_object* v_v_u2080_4357_, lean_object* v_n_4358_){
_start:
{
lean_object* v_res_4359_; 
v_res_4359_ = l_Lean_Expr_getArgD(v_e_4355_, v_i_4356_, v_v_u2080_4357_, v_n_4358_);
lean_dec(v_n_4358_);
lean_dec_ref(v_v_u2080_4357_);
lean_dec(v_i_4356_);
lean_dec_ref(v_e_4355_);
return v_res_4359_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLooseBVars(lean_object* v_e_4360_){
_start:
{
lean_object* v___x_4361_; lean_object* v___x_4362_; uint8_t v___x_4363_; 
v___x_4361_ = lean_unsigned_to_nat(0u);
v___x_4362_ = l_Lean_Expr_looseBVarRange(v_e_4360_);
v___x_4363_ = lean_nat_dec_lt(v___x_4361_, v___x_4362_);
lean_dec(v___x_4362_);
return v___x_4363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVars___boxed(lean_object* v_e_4364_){
_start:
{
uint8_t v_res_4365_; lean_object* v_r_4366_; 
v_res_4365_ = l_Lean_Expr_hasLooseBVars(v_e_4364_);
lean_dec_ref(v_e_4364_);
v_r_4366_ = lean_box(v_res_4365_);
return v_r_4366_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isArrow(lean_object* v_e_4367_){
_start:
{
if (lean_obj_tag(v_e_4367_) == 7)
{
lean_object* v_body_4368_; uint8_t v___x_4369_; 
v_body_4368_ = lean_ctor_get(v_e_4367_, 2);
v___x_4369_ = l_Lean_Expr_hasLooseBVars(v_body_4368_);
if (v___x_4369_ == 0)
{
uint8_t v___x_4370_; 
v___x_4370_ = 1;
return v___x_4370_;
}
else
{
uint8_t v___x_4371_; 
v___x_4371_ = 0;
return v___x_4371_;
}
}
else
{
uint8_t v___x_4372_; 
v___x_4372_ = 0;
return v___x_4372_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isArrow___boxed(lean_object* v_e_4373_){
_start:
{
uint8_t v_res_4374_; lean_object* v_r_4375_; 
v_res_4374_ = l_Lean_Expr_isArrow(v_e_4373_);
lean_dec_ref(v_e_4373_);
v_r_4375_ = lean_box(v_res_4374_);
return v_r_4375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVar___boxed(lean_object* v_e_4378_, lean_object* v_bvarIdx_4379_){
_start:
{
uint8_t v_res_4380_; lean_object* v_r_4381_; 
v_res_4380_ = lean_expr_has_loose_bvar(v_e_4378_, v_bvarIdx_4379_);
lean_dec(v_bvarIdx_4379_);
lean_dec_ref(v_e_4378_);
v_r_4381_ = lean_box(v_res_4380_);
return v_r_4381_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLooseBVarInExplicitDomain(lean_object* v_e_4382_, lean_object* v_bvarIdx_4383_, uint8_t v_considerRange_4384_){
_start:
{
if (lean_obj_tag(v_e_4382_) == 7)
{
lean_object* v_binderType_4385_; lean_object* v_body_4386_; uint8_t v_binderInfo_4387_; uint8_t v___x_4392_; 
v_binderType_4385_ = lean_ctor_get(v_e_4382_, 1);
v_body_4386_ = lean_ctor_get(v_e_4382_, 2);
v_binderInfo_4387_ = lean_ctor_get_uint8(v_e_4382_, sizeof(void*)*3 + 8);
v___x_4392_ = lean_expr_has_loose_bvar(v_binderType_4385_, v_bvarIdx_4383_);
if (v___x_4392_ == 0)
{
goto v___jp_4388_;
}
else
{
uint8_t v___x_4393_; 
v___x_4393_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4387_);
if (v___x_4393_ == 0)
{
lean_object* v___x_4394_; uint8_t v___x_4395_; 
v___x_4394_ = lean_unsigned_to_nat(0u);
v___x_4395_ = l_Lean_Expr_hasLooseBVarInExplicitDomain(v_body_4386_, v___x_4394_, v_considerRange_4384_);
if (v___x_4395_ == 0)
{
goto v___jp_4388_;
}
else
{
lean_dec(v_bvarIdx_4383_);
return v___x_4395_;
}
}
else
{
lean_dec(v_bvarIdx_4383_);
return v___x_4393_;
}
}
v___jp_4388_:
{
lean_object* v___x_4389_; lean_object* v___x_4390_; 
v___x_4389_ = lean_unsigned_to_nat(1u);
v___x_4390_ = lean_nat_add(v_bvarIdx_4383_, v___x_4389_);
lean_dec(v_bvarIdx_4383_);
v_e_4382_ = v_body_4386_;
v_bvarIdx_4383_ = v___x_4390_;
goto _start;
}
}
else
{
if (v_considerRange_4384_ == 0)
{
lean_dec(v_bvarIdx_4383_);
return v_considerRange_4384_;
}
else
{
uint8_t v___x_4396_; 
v___x_4396_ = lean_expr_has_loose_bvar(v_e_4382_, v_bvarIdx_4383_);
lean_dec(v_bvarIdx_4383_);
return v___x_4396_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVarInExplicitDomain___boxed(lean_object* v_e_4397_, lean_object* v_bvarIdx_4398_, lean_object* v_considerRange_4399_){
_start:
{
uint8_t v_considerRange_boxed_4400_; uint8_t v_res_4401_; lean_object* v_r_4402_; 
v_considerRange_boxed_4400_ = lean_unbox(v_considerRange_4399_);
v_res_4401_ = l_Lean_Expr_hasLooseBVarInExplicitDomain(v_e_4397_, v_bvarIdx_4398_, v_considerRange_boxed_4400_);
lean_dec_ref(v_e_4397_);
v_r_4402_ = lean_box(v_res_4401_);
return v_r_4402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lowerLooseBVars___boxed(lean_object* v_e_4406_, lean_object* v_s_4407_, lean_object* v_d_4408_){
_start:
{
lean_object* v_res_4409_; 
v_res_4409_ = lean_expr_lower_loose_bvars(v_e_4406_, v_s_4407_, v_d_4408_);
lean_dec(v_d_4408_);
lean_dec(v_s_4407_);
lean_dec_ref(v_e_4406_);
return v_res_4409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_liftLooseBVars___boxed(lean_object* v_e_4413_, lean_object* v_s_4414_, lean_object* v_d_4415_){
_start:
{
lean_object* v_res_4416_; 
v_res_4416_ = lean_expr_lift_loose_bvars(v_e_4413_, v_s_4414_, v_d_4415_);
lean_dec(v_d_4415_);
lean_dec(v_s_4414_);
lean_dec_ref(v_e_4413_);
return v_res_4416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_inferImplicit(lean_object* v_e_4417_, lean_object* v_numParams_4418_, uint8_t v_considerRange_4419_){
_start:
{
if (lean_obj_tag(v_e_4417_) == 7)
{
lean_object* v_binderName_4420_; lean_object* v_binderType_4421_; lean_object* v_body_4422_; uint8_t v_binderInfo_4423_; lean_object* v_zero_4424_; uint8_t v_isZero_4425_; 
v_binderName_4420_ = lean_ctor_get(v_e_4417_, 0);
v_binderType_4421_ = lean_ctor_get(v_e_4417_, 1);
v_body_4422_ = lean_ctor_get(v_e_4417_, 2);
v_binderInfo_4423_ = lean_ctor_get_uint8(v_e_4417_, sizeof(void*)*3 + 8);
v_zero_4424_ = lean_unsigned_to_nat(0u);
v_isZero_4425_ = lean_nat_dec_eq(v_numParams_4418_, v_zero_4424_);
if (v_isZero_4425_ == 0)
{
lean_object* v_one_4426_; lean_object* v_n_4427_; lean_object* v_b_4428_; uint8_t v___x_4429_; 
lean_inc_ref(v_body_4422_);
lean_inc_ref(v_binderType_4421_);
lean_inc(v_binderName_4420_);
lean_dec_ref_known(v_e_4417_, 3);
v_one_4426_ = lean_unsigned_to_nat(1u);
v_n_4427_ = lean_nat_sub(v_numParams_4418_, v_one_4426_);
v_b_4428_ = l_Lean_Expr_inferImplicit(v_body_4422_, v_n_4427_, v_considerRange_4419_);
lean_dec(v_n_4427_);
v___x_4429_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4423_);
if (v___x_4429_ == 0)
{
lean_object* v___x_4430_; 
v___x_4430_ = l_Lean_Expr_forallE___override(v_binderName_4420_, v_binderType_4421_, v_b_4428_, v_binderInfo_4423_);
return v___x_4430_;
}
else
{
uint8_t v___x_4431_; 
v___x_4431_ = l_Lean_Expr_hasLooseBVarInExplicitDomain(v_b_4428_, v_zero_4424_, v_considerRange_4419_);
if (v___x_4431_ == 0)
{
lean_object* v___x_4432_; 
v___x_4432_ = l_Lean_Expr_forallE___override(v_binderName_4420_, v_binderType_4421_, v_b_4428_, v_binderInfo_4423_);
return v___x_4432_;
}
else
{
uint8_t v___x_4433_; lean_object* v___x_4434_; 
v___x_4433_ = 1;
v___x_4434_ = l_Lean_Expr_forallE___override(v_binderName_4420_, v_binderType_4421_, v_b_4428_, v___x_4433_);
return v___x_4434_;
}
}
}
else
{
return v_e_4417_;
}
}
else
{
return v_e_4417_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_inferImplicit___boxed(lean_object* v_e_4435_, lean_object* v_numParams_4436_, lean_object* v_considerRange_4437_){
_start:
{
uint8_t v_considerRange_boxed_4438_; lean_object* v_res_4439_; 
v_considerRange_boxed_4438_ = lean_unbox(v_considerRange_4437_);
v_res_4439_ = l_Lean_Expr_inferImplicit(v_e_4435_, v_numParams_4436_, v_considerRange_boxed_4438_);
lean_dec(v_numParams_4436_);
return v_res_4439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_explicitToImplicit(lean_object* v_x_4440_){
_start:
{
switch(lean_obj_tag(v_x_4440_))
{
case 7:
{
lean_object* v_binderName_4441_; lean_object* v_binderType_4442_; lean_object* v_body_4443_; uint8_t v_binderInfo_4444_; lean_object* v___x_4445_; uint8_t v___x_4446_; 
v_binderName_4441_ = lean_ctor_get(v_x_4440_, 0);
lean_inc(v_binderName_4441_);
v_binderType_4442_ = lean_ctor_get(v_x_4440_, 1);
lean_inc_ref(v_binderType_4442_);
v_body_4443_ = lean_ctor_get(v_x_4440_, 2);
lean_inc_ref(v_body_4443_);
v_binderInfo_4444_ = lean_ctor_get_uint8(v_x_4440_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_4440_, 3);
v___x_4445_ = l_Lean_Expr_explicitToImplicit(v_body_4443_);
v___x_4446_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4444_);
if (v___x_4446_ == 0)
{
lean_object* v___x_4447_; 
v___x_4447_ = l_Lean_Expr_forallE___override(v_binderName_4441_, v_binderType_4442_, v___x_4445_, v_binderInfo_4444_);
return v___x_4447_;
}
else
{
uint8_t v___x_4448_; lean_object* v___x_4449_; 
v___x_4448_ = 1;
v___x_4449_ = l_Lean_Expr_forallE___override(v_binderName_4441_, v_binderType_4442_, v___x_4445_, v___x_4448_);
return v___x_4449_;
}
}
case 6:
{
lean_object* v_binderName_4450_; lean_object* v_binderType_4451_; lean_object* v_body_4452_; uint8_t v_binderInfo_4453_; lean_object* v___x_4454_; uint8_t v___x_4455_; 
v_binderName_4450_ = lean_ctor_get(v_x_4440_, 0);
lean_inc(v_binderName_4450_);
v_binderType_4451_ = lean_ctor_get(v_x_4440_, 1);
lean_inc_ref(v_binderType_4451_);
v_body_4452_ = lean_ctor_get(v_x_4440_, 2);
lean_inc_ref(v_body_4452_);
v_binderInfo_4453_ = lean_ctor_get_uint8(v_x_4440_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_4440_, 3);
v___x_4454_ = l_Lean_Expr_explicitToImplicit(v_body_4452_);
v___x_4455_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4453_);
if (v___x_4455_ == 0)
{
lean_object* v___x_4456_; 
v___x_4456_ = l_Lean_Expr_lam___override(v_binderName_4450_, v_binderType_4451_, v___x_4454_, v_binderInfo_4453_);
return v___x_4456_;
}
else
{
uint8_t v___x_4457_; lean_object* v___x_4458_; 
v___x_4457_ = 1;
v___x_4458_ = l_Lean_Expr_lam___override(v_binderName_4450_, v_binderType_4451_, v___x_4454_, v___x_4457_);
return v___x_4458_;
}
}
default: 
{
return v_x_4440_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallBinderInfos(lean_object* v_e_4459_, lean_object* v_binderInfos_x3f_4460_){
_start:
{
if (lean_obj_tag(v_e_4459_) == 7)
{
if (lean_obj_tag(v_binderInfos_x3f_4460_) == 1)
{
lean_object* v_binderName_4461_; lean_object* v_binderType_4462_; lean_object* v_body_4463_; uint8_t v_binderInfo_4464_; lean_object* v_head_4465_; lean_object* v_tail_4466_; lean_object* v_b_4467_; 
v_binderName_4461_ = lean_ctor_get(v_e_4459_, 0);
lean_inc(v_binderName_4461_);
v_binderType_4462_ = lean_ctor_get(v_e_4459_, 1);
lean_inc_ref(v_binderType_4462_);
v_body_4463_ = lean_ctor_get(v_e_4459_, 2);
lean_inc_ref(v_body_4463_);
v_binderInfo_4464_ = lean_ctor_get_uint8(v_e_4459_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4459_, 3);
v_head_4465_ = lean_ctor_get(v_binderInfos_x3f_4460_, 0);
v_tail_4466_ = lean_ctor_get(v_binderInfos_x3f_4460_, 1);
v_b_4467_ = l_Lean_Expr_updateForallBinderInfos(v_body_4463_, v_tail_4466_);
if (lean_obj_tag(v_head_4465_) == 0)
{
lean_object* v___x_4468_; 
v___x_4468_ = l_Lean_Expr_forallE___override(v_binderName_4461_, v_binderType_4462_, v_b_4467_, v_binderInfo_4464_);
return v___x_4468_;
}
else
{
lean_object* v_val_4469_; uint8_t v___x_4470_; lean_object* v___x_4471_; 
v_val_4469_ = lean_ctor_get(v_head_4465_, 0);
v___x_4470_ = lean_unbox(v_val_4469_);
v___x_4471_ = l_Lean_Expr_forallE___override(v_binderName_4461_, v_binderType_4462_, v_b_4467_, v___x_4470_);
return v___x_4471_;
}
}
else
{
return v_e_4459_;
}
}
else
{
return v_e_4459_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallBinderInfos___boxed(lean_object* v_e_4472_, lean_object* v_binderInfos_x3f_4473_){
_start:
{
lean_object* v_res_4474_; 
v_res_4474_ = l_Lean_Expr_updateForallBinderInfos(v_e_4472_, v_binderInfos_x3f_4473_);
lean_dec(v_binderInfos_x3f_4473_);
return v_res_4474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateBinderNames(lean_object* v_e_4475_, lean_object* v_binderNames_x3f_4476_){
_start:
{
switch(lean_obj_tag(v_e_4475_))
{
case 7:
{
if (lean_obj_tag(v_binderNames_x3f_4476_) == 1)
{
lean_object* v_binderName_4477_; lean_object* v_binderType_4478_; lean_object* v_body_4479_; uint8_t v_binderInfo_4480_; lean_object* v_head_4481_; lean_object* v_tail_4482_; lean_object* v_b_4483_; 
v_binderName_4477_ = lean_ctor_get(v_e_4475_, 0);
lean_inc(v_binderName_4477_);
v_binderType_4478_ = lean_ctor_get(v_e_4475_, 1);
lean_inc_ref(v_binderType_4478_);
v_body_4479_ = lean_ctor_get(v_e_4475_, 2);
lean_inc_ref(v_body_4479_);
v_binderInfo_4480_ = lean_ctor_get_uint8(v_e_4475_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4475_, 3);
v_head_4481_ = lean_ctor_get(v_binderNames_x3f_4476_, 0);
lean_inc(v_head_4481_);
v_tail_4482_ = lean_ctor_get(v_binderNames_x3f_4476_, 1);
lean_inc(v_tail_4482_);
lean_dec_ref_known(v_binderNames_x3f_4476_, 2);
v_b_4483_ = l_Lean_Expr_updateBinderNames(v_body_4479_, v_tail_4482_);
if (lean_obj_tag(v_head_4481_) == 0)
{
lean_object* v___x_4484_; 
v___x_4484_ = l_Lean_Expr_forallE___override(v_binderName_4477_, v_binderType_4478_, v_b_4483_, v_binderInfo_4480_);
return v___x_4484_;
}
else
{
lean_object* v_val_4485_; lean_object* v___x_4486_; 
lean_dec(v_binderName_4477_);
v_val_4485_ = lean_ctor_get(v_head_4481_, 0);
lean_inc(v_val_4485_);
lean_dec_ref_known(v_head_4481_, 1);
v___x_4486_ = l_Lean_Expr_forallE___override(v_val_4485_, v_binderType_4478_, v_b_4483_, v_binderInfo_4480_);
return v___x_4486_;
}
}
else
{
lean_dec(v_binderNames_x3f_4476_);
return v_e_4475_;
}
}
case 6:
{
if (lean_obj_tag(v_binderNames_x3f_4476_) == 1)
{
lean_object* v_binderName_4487_; lean_object* v_binderType_4488_; lean_object* v_body_4489_; uint8_t v_binderInfo_4490_; lean_object* v_head_4491_; lean_object* v_tail_4492_; lean_object* v_b_4493_; 
v_binderName_4487_ = lean_ctor_get(v_e_4475_, 0);
lean_inc(v_binderName_4487_);
v_binderType_4488_ = lean_ctor_get(v_e_4475_, 1);
lean_inc_ref(v_binderType_4488_);
v_body_4489_ = lean_ctor_get(v_e_4475_, 2);
lean_inc_ref(v_body_4489_);
v_binderInfo_4490_ = lean_ctor_get_uint8(v_e_4475_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4475_, 3);
v_head_4491_ = lean_ctor_get(v_binderNames_x3f_4476_, 0);
lean_inc(v_head_4491_);
v_tail_4492_ = lean_ctor_get(v_binderNames_x3f_4476_, 1);
lean_inc(v_tail_4492_);
lean_dec_ref_known(v_binderNames_x3f_4476_, 2);
v_b_4493_ = l_Lean_Expr_updateBinderNames(v_body_4489_, v_tail_4492_);
if (lean_obj_tag(v_head_4491_) == 0)
{
lean_object* v___x_4494_; 
v___x_4494_ = l_Lean_Expr_lam___override(v_binderName_4487_, v_binderType_4488_, v_b_4493_, v_binderInfo_4490_);
return v___x_4494_;
}
else
{
lean_object* v_val_4495_; lean_object* v___x_4496_; 
lean_dec(v_binderName_4487_);
v_val_4495_ = lean_ctor_get(v_head_4491_, 0);
lean_inc(v_val_4495_);
lean_dec_ref_known(v_head_4491_, 1);
v___x_4496_ = l_Lean_Expr_lam___override(v_val_4495_, v_binderType_4488_, v_b_4493_, v_binderInfo_4490_);
return v___x_4496_;
}
}
else
{
lean_dec(v_binderNames_x3f_4476_);
return v_e_4475_;
}
}
default: 
{
lean_dec(v_binderNames_x3f_4476_);
return v_e_4475_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiate___boxed(lean_object* v_e_4499_, lean_object* v_subst_4500_){
_start:
{
lean_object* v_res_4501_; 
v_res_4501_ = lean_expr_instantiate(v_e_4499_, v_subst_4500_);
lean_dec_ref(v_subst_4500_);
lean_dec_ref(v_e_4499_);
return v_res_4501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiate1___boxed(lean_object* v_e_4504_, lean_object* v_subst_4505_){
_start:
{
lean_object* v_res_4506_; 
v_res_4506_ = lean_expr_instantiate1(v_e_4504_, v_subst_4505_);
lean_dec_ref(v_subst_4505_);
lean_dec_ref(v_e_4504_);
return v_res_4506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRev___boxed(lean_object* v_e_4509_, lean_object* v_subst_4510_){
_start:
{
lean_object* v_res_4511_; 
v_res_4511_ = lean_expr_instantiate_rev(v_e_4509_, v_subst_4510_);
lean_dec_ref(v_subst_4510_);
lean_dec_ref(v_e_4509_);
return v_res_4511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRange___boxed(lean_object* v_e_4516_, lean_object* v_beginIdx_4517_, lean_object* v_endIdx_4518_, lean_object* v_subst_4519_){
_start:
{
lean_object* v_res_4520_; 
v_res_4520_ = lean_expr_instantiate_range(v_e_4516_, v_beginIdx_4517_, v_endIdx_4518_, v_subst_4519_);
lean_dec_ref(v_subst_4519_);
lean_dec(v_endIdx_4518_);
lean_dec(v_beginIdx_4517_);
lean_dec_ref(v_e_4516_);
return v_res_4520_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRevRange___boxed(lean_object* v_e_4525_, lean_object* v_beginIdx_4526_, lean_object* v_endIdx_4527_, lean_object* v_subst_4528_){
_start:
{
lean_object* v_res_4529_; 
v_res_4529_ = lean_expr_instantiate_rev_range(v_e_4525_, v_beginIdx_4526_, v_endIdx_4527_, v_subst_4528_);
lean_dec_ref(v_subst_4528_);
lean_dec(v_endIdx_4527_);
lean_dec(v_beginIdx_4526_);
lean_dec_ref(v_e_4525_);
return v_res_4529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_abstract___boxed(lean_object* v_e_4532_, lean_object* v_xs_4533_){
_start:
{
lean_object* v_res_4534_; 
v_res_4534_ = lean_expr_abstract(v_e_4532_, v_xs_4533_);
lean_dec_ref(v_xs_4533_);
lean_dec_ref(v_e_4532_);
return v_res_4534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_abstractRange___boxed(lean_object* v_e_4538_, lean_object* v_n_4539_, lean_object* v_xs_4540_){
_start:
{
lean_object* v_res_4541_; 
v_res_4541_ = lean_expr_abstract_range(v_e_4538_, v_n_4539_, v_xs_4540_);
lean_dec_ref(v_xs_4540_);
lean_dec(v_n_4539_);
lean_dec_ref(v_e_4538_);
return v_res_4541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVar(lean_object* v_e_4542_, lean_object* v_fvar_4543_, lean_object* v_v_4544_){
_start:
{
lean_object* v___x_4545_; lean_object* v___x_4546_; lean_object* v___x_4547_; lean_object* v___x_4548_; lean_object* v___x_4549_; 
v___x_4545_ = lean_unsigned_to_nat(1u);
v___x_4546_ = lean_mk_empty_array_with_capacity(v___x_4545_);
v___x_4547_ = lean_array_push(v___x_4546_, v_fvar_4543_);
v___x_4548_ = lean_expr_abstract(v_e_4542_, v___x_4547_);
lean_dec_ref(v___x_4547_);
v___x_4549_ = lean_expr_instantiate1(v___x_4548_, v_v_4544_);
lean_dec_ref(v___x_4548_);
return v___x_4549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVar___boxed(lean_object* v_e_4550_, lean_object* v_fvar_4551_, lean_object* v_v_4552_){
_start:
{
lean_object* v_res_4553_; 
v_res_4553_ = l_Lean_Expr_replaceFVar(v_e_4550_, v_fvar_4551_, v_v_4552_);
lean_dec_ref(v_v_4552_);
lean_dec_ref(v_e_4550_);
return v_res_4553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVarId(lean_object* v_e_4554_, lean_object* v_fvarId_4555_, lean_object* v_v_4556_){
_start:
{
lean_object* v___x_4557_; lean_object* v___x_4558_; 
v___x_4557_ = l_Lean_Expr_fvar___override(v_fvarId_4555_);
v___x_4558_ = l_Lean_Expr_replaceFVar(v_e_4554_, v___x_4557_, v_v_4556_);
return v___x_4558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVarId___boxed(lean_object* v_e_4559_, lean_object* v_fvarId_4560_, lean_object* v_v_4561_){
_start:
{
lean_object* v_res_4562_; 
v_res_4562_ = l_Lean_Expr_replaceFVarId(v_e_4559_, v_fvarId_4560_, v_v_4561_);
lean_dec_ref(v_v_4561_);
lean_dec_ref(v_e_4559_);
return v_res_4562_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVars(lean_object* v_e_4563_, lean_object* v_fvars_4564_, lean_object* v_vs_4565_){
_start:
{
lean_object* v___x_4566_; lean_object* v___x_4567_; 
v___x_4566_ = lean_expr_abstract(v_e_4563_, v_fvars_4564_);
v___x_4567_ = lean_expr_instantiate_rev(v___x_4566_, v_vs_4565_);
lean_dec_ref(v___x_4566_);
return v___x_4567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVars___boxed(lean_object* v_e_4568_, lean_object* v_fvars_4569_, lean_object* v_vs_4570_){
_start:
{
lean_object* v_res_4571_; 
v_res_4571_ = l_Lean_Expr_replaceFVars(v_e_4568_, v_fvars_4569_, v_vs_4570_);
lean_dec_ref(v_vs_4570_);
lean_dec_ref(v_fvars_4569_);
lean_dec_ref(v_e_4568_);
return v_res_4571_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAtomic(lean_object* v_x_4574_){
_start:
{
switch(lean_obj_tag(v_x_4574_))
{
case 4:
{
uint8_t v___x_4575_; 
v___x_4575_ = 1;
return v___x_4575_;
}
case 3:
{
uint8_t v___x_4576_; 
v___x_4576_ = 1;
return v___x_4576_;
}
case 0:
{
uint8_t v___x_4577_; 
v___x_4577_ = 1;
return v___x_4577_;
}
case 9:
{
uint8_t v___x_4578_; 
v___x_4578_ = 1;
return v___x_4578_;
}
case 2:
{
uint8_t v___x_4579_; 
v___x_4579_ = 1;
return v___x_4579_;
}
case 1:
{
uint8_t v___x_4580_; 
v___x_4580_ = 1;
return v___x_4580_;
}
default: 
{
uint8_t v___x_4581_; 
v___x_4581_ = 0;
return v___x_4581_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAtomic___boxed(lean_object* v_x_4582_){
_start:
{
uint8_t v_res_4583_; lean_object* v_r_4584_; 
v_res_4583_ = l_Lean_Expr_isAtomic(v_x_4582_);
lean_dec_ref(v_x_4582_);
v_r_4584_ = lean_box(v_res_4583_);
return v_r_4584_;
}
}
static lean_object* _init_l_Lean_mkDecIsTrue___closed__3(void){
_start:
{
lean_object* v___x_4590_; lean_object* v___x_4591_; lean_object* v___x_4592_; 
v___x_4590_ = lean_box(0);
v___x_4591_ = ((lean_object*)(l_Lean_mkDecIsTrue___closed__2));
v___x_4592_ = l_Lean_Expr_const___override(v___x_4591_, v___x_4590_);
return v___x_4592_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDecIsTrue(lean_object* v_pred_4593_, lean_object* v_proof_4594_){
_start:
{
lean_object* v___x_4595_; lean_object* v___x_4596_; 
v___x_4595_ = lean_obj_once(&l_Lean_mkDecIsTrue___closed__3, &l_Lean_mkDecIsTrue___closed__3_once, _init_l_Lean_mkDecIsTrue___closed__3);
v___x_4596_ = l_Lean_mkAppB(v___x_4595_, v_pred_4593_, v_proof_4594_);
return v___x_4596_;
}
}
static lean_object* _init_l_Lean_mkDecIsFalse___closed__2(void){
_start:
{
lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; 
v___x_4601_ = lean_box(0);
v___x_4602_ = ((lean_object*)(l_Lean_mkDecIsFalse___closed__1));
v___x_4603_ = l_Lean_Expr_const___override(v___x_4602_, v___x_4601_);
return v___x_4603_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDecIsFalse(lean_object* v_pred_4604_, lean_object* v_proof_4605_){
_start:
{
lean_object* v___x_4606_; lean_object* v___x_4607_; 
v___x_4606_ = lean_obj_once(&l_Lean_mkDecIsFalse___closed__2, &l_Lean_mkDecIsFalse___closed__2_once, _init_l_Lean_mkDecIsFalse___closed__2);
v___x_4607_ = l_Lean_mkAppB(v___x_4606_, v_pred_4604_, v_proof_4605_);
return v___x_4607_;
}
}
static lean_object* _init_l_Lean_instInhabitedExprStructEq_default(void){
_start:
{
lean_object* v___x_4608_; 
v___x_4608_ = lean_obj_once(&l_Lean_instInhabitedExpr___closed__2, &l_Lean_instInhabitedExpr___closed__2_once, _init_l_Lean_instInhabitedExpr___closed__2);
return v___x_4608_;
}
}
static lean_object* _init_l_Lean_instInhabitedExprStructEq(void){
_start:
{
lean_object* v___x_4609_; 
v___x_4609_ = l_Lean_instInhabitedExprStructEq_default;
return v___x_4609_;
}
}
LEAN_EXPORT lean_object* l_Lean_instCoeExprExprStructEq___lam__0(lean_object* v_val_4610_){
_start:
{
lean_inc_ref(v_val_4610_);
return v_val_4610_;
}
}
LEAN_EXPORT lean_object* l_Lean_instCoeExprExprStructEq___lam__0___boxed(lean_object* v_val_4611_){
_start:
{
lean_object* v_res_4612_; 
v_res_4612_ = l_Lean_instCoeExprExprStructEq___lam__0(v_val_4611_);
lean_dec_ref(v_val_4611_);
return v_res_4612_;
}
}
LEAN_EXPORT uint8_t l_Lean_ExprStructEq_beq(lean_object* v_x_4615_, lean_object* v_x_4616_){
_start:
{
uint8_t v___x_4617_; 
v___x_4617_ = lean_expr_equal(v_x_4615_, v_x_4616_);
return v___x_4617_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExprStructEq_beq___boxed(lean_object* v_x_4618_, lean_object* v_x_4619_){
_start:
{
uint8_t v_res_4620_; lean_object* v_r_4621_; 
v_res_4620_ = l_Lean_ExprStructEq_beq(v_x_4618_, v_x_4619_);
lean_dec_ref(v_x_4619_);
lean_dec_ref(v_x_4618_);
v_r_4621_ = lean_box(v_res_4620_);
return v_r_4621_;
}
}
LEAN_EXPORT uint64_t l_Lean_ExprStructEq_hash(lean_object* v_x_4622_){
_start:
{
uint64_t v___x_4623_; 
v___x_4623_ = l_Lean_Expr_hash(v_x_4622_);
return v___x_4623_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExprStructEq_hash___boxed(lean_object* v_x_4624_){
_start:
{
uint64_t v_res_4625_; lean_object* v_r_4626_; 
v_res_4625_ = l_Lean_ExprStructEq_hash(v_x_4624_);
lean_dec_ref(v_x_4624_);
v_r_4626_ = lean_box_uint64(v_res_4625_);
return v_r_4626_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(lean_object* v_revArgs_4633_, lean_object* v_start_4634_, lean_object* v_b_4635_, lean_object* v_i_4636_){
_start:
{
uint8_t v___x_4637_; 
v___x_4637_ = lean_nat_dec_le(v_i_4636_, v_start_4634_);
if (v___x_4637_ == 0)
{
lean_object* v___x_4638_; lean_object* v___x_4639_; lean_object* v_i_4640_; lean_object* v___x_4641_; lean_object* v___x_4642_; 
v___x_4638_ = l_Lean_instInhabitedExpr;
v___x_4639_ = lean_unsigned_to_nat(1u);
v_i_4640_ = lean_nat_sub(v_i_4636_, v___x_4639_);
lean_dec(v_i_4636_);
v___x_4641_ = lean_array_get_borrowed(v___x_4638_, v_revArgs_4633_, v_i_4640_);
lean_inc(v___x_4641_);
v___x_4642_ = l_Lean_Expr_app___override(v_b_4635_, v___x_4641_);
v_b_4635_ = v___x_4642_;
v_i_4636_ = v_i_4640_;
goto _start;
}
else
{
lean_dec(v_i_4636_);
return v_b_4635_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux___boxed(lean_object* v_revArgs_4644_, lean_object* v_start_4645_, lean_object* v_b_4646_, lean_object* v_i_4647_){
_start:
{
lean_object* v_res_4648_; 
v_res_4648_ = l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(v_revArgs_4644_, v_start_4645_, v_b_4646_, v_i_4647_);
lean_dec(v_start_4645_);
lean_dec_ref(v_revArgs_4644_);
return v_res_4648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppRevRange(lean_object* v_f_4649_, lean_object* v_beginIdx_4650_, lean_object* v_endIdx_4651_, lean_object* v_revArgs_4652_){
_start:
{
lean_object* v___x_4653_; 
v___x_4653_ = l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(v_revArgs_4652_, v_beginIdx_4650_, v_f_4649_, v_endIdx_4651_);
return v___x_4653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppRevRange___boxed(lean_object* v_f_4654_, lean_object* v_beginIdx_4655_, lean_object* v_endIdx_4656_, lean_object* v_revArgs_4657_){
_start:
{
lean_object* v_res_4658_; 
v_res_4658_ = l_Lean_Expr_mkAppRevRange(v_f_4654_, v_beginIdx_4655_, v_endIdx_4656_, v_revArgs_4657_);
lean_dec_ref(v_revArgs_4657_);
lean_dec(v_beginIdx_4655_);
return v_res_4658_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_betaRev_go(lean_object* v_revArgs_4659_, uint8_t v_useZeta_4660_, uint8_t v_preserveMData_4661_, lean_object* v_sz_4662_, lean_object* v_e_4663_, lean_object* v_i_4664_){
_start:
{
switch(lean_obj_tag(v_e_4663_))
{
case 6:
{
lean_object* v_body_4670_; lean_object* v___x_4671_; lean_object* v___x_4672_; uint8_t v___x_4673_; 
v_body_4670_ = lean_ctor_get(v_e_4663_, 2);
lean_inc_ref(v_body_4670_);
lean_dec_ref_known(v_e_4663_, 3);
v___x_4671_ = lean_unsigned_to_nat(1u);
v___x_4672_ = lean_nat_add(v_i_4664_, v___x_4671_);
lean_dec(v_i_4664_);
v___x_4673_ = lean_nat_dec_lt(v___x_4672_, v_sz_4662_);
if (v___x_4673_ == 0)
{
lean_object* v___x_4674_; 
lean_dec(v___x_4672_);
v___x_4674_ = lean_expr_instantiate(v_body_4670_, v_revArgs_4659_);
lean_dec_ref(v_body_4670_);
return v___x_4674_;
}
else
{
v_e_4663_ = v_body_4670_;
v_i_4664_ = v___x_4672_;
goto _start;
}
}
case 8:
{
if (v_useZeta_4660_ == 0)
{
goto v___jp_4665_;
}
else
{
lean_object* v_value_4676_; lean_object* v_body_4677_; uint8_t v___x_4678_; 
v_value_4676_ = lean_ctor_get(v_e_4663_, 2);
v_body_4677_ = lean_ctor_get(v_e_4663_, 3);
v___x_4678_ = lean_nat_dec_lt(v_i_4664_, v_sz_4662_);
if (v___x_4678_ == 0)
{
goto v___jp_4665_;
}
else
{
lean_object* v___x_4679_; 
lean_inc_ref(v_body_4677_);
lean_inc_ref(v_value_4676_);
lean_dec_ref_known(v_e_4663_, 4);
v___x_4679_ = lean_expr_instantiate1(v_body_4677_, v_value_4676_);
lean_dec_ref(v_value_4676_);
lean_dec_ref(v_body_4677_);
v_e_4663_ = v___x_4679_;
goto _start;
}
}
}
case 10:
{
if (v_preserveMData_4661_ == 0)
{
lean_object* v_expr_4681_; 
v_expr_4681_ = lean_ctor_get(v_e_4663_, 1);
lean_inc_ref(v_expr_4681_);
lean_dec_ref_known(v_e_4663_, 2);
v_e_4663_ = v_expr_4681_;
goto _start;
}
else
{
goto v___jp_4665_;
}
}
default: 
{
goto v___jp_4665_;
}
}
v___jp_4665_:
{
lean_object* v_n_4666_; lean_object* v___x_4667_; lean_object* v___x_4668_; lean_object* v___x_4669_; 
v_n_4666_ = lean_nat_sub(v_sz_4662_, v_i_4664_);
lean_dec(v_i_4664_);
v___x_4667_ = lean_expr_instantiate_range(v_e_4663_, v_n_4666_, v_sz_4662_, v_revArgs_4659_);
lean_dec_ref(v_e_4663_);
v___x_4668_ = lean_unsigned_to_nat(0u);
v___x_4669_ = l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(v_revArgs_4659_, v___x_4668_, v___x_4667_, v_n_4666_);
return v___x_4669_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_betaRev_go___boxed(lean_object* v_revArgs_4683_, lean_object* v_useZeta_4684_, lean_object* v_preserveMData_4685_, lean_object* v_sz_4686_, lean_object* v_e_4687_, lean_object* v_i_4688_){
_start:
{
uint8_t v_useZeta_boxed_4689_; uint8_t v_preserveMData_boxed_4690_; lean_object* v_res_4691_; 
v_useZeta_boxed_4689_ = lean_unbox(v_useZeta_4684_);
v_preserveMData_boxed_4690_ = lean_unbox(v_preserveMData_4685_);
v_res_4691_ = l___private_Lean_Expr_0__Lean_Expr_betaRev_go(v_revArgs_4683_, v_useZeta_boxed_4689_, v_preserveMData_boxed_4690_, v_sz_4686_, v_e_4687_, v_i_4688_);
lean_dec(v_sz_4686_);
lean_dec_ref(v_revArgs_4683_);
return v_res_4691_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_betaRev(lean_object* v_f_4692_, lean_object* v_revArgs_4693_, uint8_t v_useZeta_4694_, uint8_t v_preserveMData_4695_){
_start:
{
lean_object* v_sz_4696_; lean_object* v___x_4697_; uint8_t v___x_4698_; 
v_sz_4696_ = lean_array_get_size(v_revArgs_4693_);
v___x_4697_ = lean_unsigned_to_nat(0u);
v___x_4698_ = lean_nat_dec_eq(v_sz_4696_, v___x_4697_);
if (v___x_4698_ == 0)
{
lean_object* v___x_4699_; 
v___x_4699_ = l___private_Lean_Expr_0__Lean_Expr_betaRev_go(v_revArgs_4693_, v_useZeta_4694_, v_preserveMData_4695_, v_sz_4696_, v_f_4692_, v___x_4697_);
return v___x_4699_;
}
else
{
return v_f_4692_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_betaRev___boxed(lean_object* v_f_4700_, lean_object* v_revArgs_4701_, lean_object* v_useZeta_4702_, lean_object* v_preserveMData_4703_){
_start:
{
uint8_t v_useZeta_boxed_4704_; uint8_t v_preserveMData_boxed_4705_; lean_object* v_res_4706_; 
v_useZeta_boxed_4704_ = lean_unbox(v_useZeta_4702_);
v_preserveMData_boxed_4705_ = lean_unbox(v_preserveMData_4703_);
v_res_4706_ = l_Lean_Expr_betaRev(v_f_4700_, v_revArgs_4701_, v_useZeta_boxed_4704_, v_preserveMData_boxed_4705_);
lean_dec_ref(v_revArgs_4701_);
return v_res_4706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_beta(lean_object* v_f_4707_, lean_object* v_args_4708_){
_start:
{
lean_object* v___x_4709_; uint8_t v___x_4710_; lean_object* v___x_4711_; 
v___x_4709_ = l_Array_reverse___redArg(v_args_4708_);
v___x_4710_ = 0;
v___x_4711_ = l_Lean_Expr_betaRev(v_f_4707_, v___x_4709_, v___x_4710_, v___x_4710_);
lean_dec_ref(v___x_4709_);
return v___x_4711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadLambdas(lean_object* v_x_4712_){
_start:
{
switch(lean_obj_tag(v_x_4712_))
{
case 6:
{
lean_object* v_body_4713_; lean_object* v___x_4714_; lean_object* v___x_4715_; lean_object* v___x_4716_; 
v_body_4713_ = lean_ctor_get(v_x_4712_, 2);
v___x_4714_ = l_Lean_Expr_getNumHeadLambdas(v_body_4713_);
v___x_4715_ = lean_unsigned_to_nat(1u);
v___x_4716_ = lean_nat_add(v___x_4714_, v___x_4715_);
lean_dec(v___x_4714_);
return v___x_4716_;
}
case 10:
{
lean_object* v_expr_4717_; 
v_expr_4717_ = lean_ctor_get(v_x_4712_, 1);
v_x_4712_ = v_expr_4717_;
goto _start;
}
default: 
{
lean_object* v___x_4719_; 
v___x_4719_ = lean_unsigned_to_nat(0u);
return v___x_4719_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadLambdas___boxed(lean_object* v_x_4720_){
_start:
{
lean_object* v_res_4721_; 
v_res_4721_ = l_Lean_Expr_getNumHeadLambdas(v_x_4720_);
lean_dec_ref(v_x_4720_);
return v_res_4721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getLambdaBody(lean_object* v_x_4722_){
_start:
{
switch(lean_obj_tag(v_x_4722_))
{
case 6:
{
lean_object* v_body_4723_; 
v_body_4723_ = lean_ctor_get(v_x_4722_, 2);
v_x_4722_ = v_body_4723_;
goto _start;
}
case 10:
{
lean_object* v_expr_4725_; 
v_expr_4725_ = lean_ctor_get(v_x_4722_, 1);
v_x_4722_ = v_expr_4725_;
goto _start;
}
default: 
{
lean_inc_ref(v_x_4722_);
return v_x_4722_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getLambdaBody___boxed(lean_object* v_x_4727_){
_start:
{
lean_object* v_res_4728_; 
v_res_4728_ = l_Lean_Expr_getLambdaBody(v_x_4727_);
lean_dec_ref(v_x_4727_);
return v_res_4728_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isHeadBetaTargetFn(uint8_t v_useZeta_4729_, lean_object* v_x_4730_){
_start:
{
switch(lean_obj_tag(v_x_4730_))
{
case 6:
{
uint8_t v___x_4731_; 
v___x_4731_ = 1;
return v___x_4731_;
}
case 8:
{
if (v_useZeta_4729_ == 0)
{
return v_useZeta_4729_;
}
else
{
lean_object* v_body_4732_; 
v_body_4732_ = lean_ctor_get(v_x_4730_, 3);
v_x_4730_ = v_body_4732_;
goto _start;
}
}
case 10:
{
lean_object* v_expr_4734_; 
v_expr_4734_ = lean_ctor_get(v_x_4730_, 1);
v_x_4730_ = v_expr_4734_;
goto _start;
}
default: 
{
uint8_t v___x_4736_; 
v___x_4736_ = 0;
return v___x_4736_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHeadBetaTargetFn___boxed(lean_object* v_useZeta_4737_, lean_object* v_x_4738_){
_start:
{
uint8_t v_useZeta_boxed_4739_; uint8_t v_res_4740_; lean_object* v_r_4741_; 
v_useZeta_boxed_4739_ = lean_unbox(v_useZeta_4737_);
v_res_4740_ = l_Lean_Expr_isHeadBetaTargetFn(v_useZeta_boxed_4739_, v_x_4738_);
lean_dec_ref(v_x_4738_);
v_r_4741_ = lean_box(v_res_4740_);
return v_r_4741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_headBeta(lean_object* v_e_4742_){
_start:
{
lean_object* v_f_4743_; uint8_t v___x_4744_; uint8_t v___x_4745_; 
v_f_4743_ = l_Lean_Expr_getAppFn(v_e_4742_);
v___x_4744_ = 0;
v___x_4745_ = l_Lean_Expr_isHeadBetaTargetFn(v___x_4744_, v_f_4743_);
if (v___x_4745_ == 0)
{
lean_dec_ref(v_f_4743_);
return v_e_4742_;
}
else
{
lean_object* v___x_4746_; lean_object* v___x_4747_; lean_object* v___x_4748_; lean_object* v___x_4749_; 
v___x_4746_ = l_Lean_Expr_getAppNumArgs(v_e_4742_);
v___x_4747_ = lean_mk_empty_array_with_capacity(v___x_4746_);
lean_dec(v___x_4746_);
v___x_4748_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_4742_, v___x_4747_);
v___x_4749_ = l_Lean_Expr_betaRev(v_f_4743_, v___x_4748_, v___x_4744_, v___x_4744_);
lean_dec_ref(v___x_4748_);
return v___x_4749_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isHeadBetaTarget(lean_object* v_e_4750_, uint8_t v_useZeta_4751_){
_start:
{
uint8_t v___x_4752_; 
v___x_4752_ = l_Lean_Expr_isApp(v_e_4750_);
if (v___x_4752_ == 0)
{
return v___x_4752_;
}
else
{
lean_object* v___x_4753_; uint8_t v___x_4754_; 
v___x_4753_ = l_Lean_Expr_getAppFn(v_e_4750_);
v___x_4754_ = l_Lean_Expr_isHeadBetaTargetFn(v_useZeta_4751_, v___x_4753_);
lean_dec_ref(v___x_4753_);
return v___x_4754_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHeadBetaTarget___boxed(lean_object* v_e_4755_, lean_object* v_useZeta_4756_){
_start:
{
uint8_t v_useZeta_boxed_4757_; uint8_t v_res_4758_; lean_object* v_r_4759_; 
v_useZeta_boxed_4757_ = lean_unbox(v_useZeta_4756_);
v_res_4758_ = l_Lean_Expr_isHeadBetaTarget(v_e_4755_, v_useZeta_boxed_4757_);
lean_dec_ref(v_e_4755_);
v_r_4759_ = lean_box(v_res_4758_);
return v_r_4759_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_etaExpandedBody(lean_object* v_x_4760_, lean_object* v_x_4761_, lean_object* v_x_4762_){
_start:
{
lean_object* v_f_4764_; 
if (lean_obj_tag(v_x_4760_) == 5)
{
lean_object* v_arg_4768_; 
v_arg_4768_ = lean_ctor_get(v_x_4760_, 1);
if (lean_obj_tag(v_arg_4768_) == 0)
{
lean_object* v_fn_4769_; lean_object* v_deBruijnIndex_4770_; lean_object* v_zero_4771_; uint8_t v_isZero_4772_; 
v_fn_4769_ = lean_ctor_get(v_x_4760_, 0);
v_deBruijnIndex_4770_ = lean_ctor_get(v_arg_4768_, 0);
v_zero_4771_ = lean_unsigned_to_nat(0u);
v_isZero_4772_ = lean_nat_dec_eq(v_x_4761_, v_zero_4771_);
if (v_isZero_4772_ == 1)
{
lean_dec(v_x_4762_);
lean_dec(v_x_4761_);
v_f_4764_ = v_x_4760_;
goto v___jp_4763_;
}
else
{
uint8_t v___x_4773_; 
lean_inc(v_deBruijnIndex_4770_);
lean_inc_ref(v_fn_4769_);
lean_dec_ref_known(v_x_4760_, 2);
v___x_4773_ = lean_nat_dec_eq(v_deBruijnIndex_4770_, v_x_4762_);
lean_dec(v_deBruijnIndex_4770_);
if (v___x_4773_ == 0)
{
lean_object* v___x_4774_; 
lean_dec_ref(v_fn_4769_);
lean_dec(v_x_4762_);
lean_dec(v_x_4761_);
v___x_4774_ = lean_box(0);
return v___x_4774_;
}
else
{
lean_object* v_one_4775_; lean_object* v_n_4776_; lean_object* v___x_4777_; 
v_one_4775_ = lean_unsigned_to_nat(1u);
v_n_4776_ = lean_nat_sub(v_x_4761_, v_one_4775_);
lean_dec(v_x_4761_);
v___x_4777_ = lean_nat_add(v_x_4762_, v_one_4775_);
lean_dec(v_x_4762_);
v_x_4760_ = v_fn_4769_;
v_x_4761_ = v_n_4776_;
v_x_4762_ = v___x_4777_;
goto _start;
}
}
}
else
{
lean_object* v_zero_4779_; uint8_t v_isZero_4780_; 
lean_dec(v_x_4762_);
v_zero_4779_ = lean_unsigned_to_nat(0u);
v_isZero_4780_ = lean_nat_dec_eq(v_x_4761_, v_zero_4779_);
lean_dec(v_x_4761_);
if (v_isZero_4780_ == 1)
{
v_f_4764_ = v_x_4760_;
goto v___jp_4763_;
}
else
{
lean_object* v___x_4781_; 
lean_dec_ref_known(v_x_4760_, 2);
v___x_4781_ = lean_box(0);
return v___x_4781_;
}
}
}
else
{
lean_object* v_zero_4782_; uint8_t v_isZero_4783_; 
lean_dec(v_x_4762_);
v_zero_4782_ = lean_unsigned_to_nat(0u);
v_isZero_4783_ = lean_nat_dec_eq(v_x_4761_, v_zero_4782_);
lean_dec(v_x_4761_);
if (v_isZero_4783_ == 1)
{
v_f_4764_ = v_x_4760_;
goto v___jp_4763_;
}
else
{
lean_object* v___x_4784_; 
lean_dec_ref(v_x_4760_);
v___x_4784_ = lean_box(0);
return v___x_4784_;
}
}
v___jp_4763_:
{
uint8_t v___x_4765_; 
v___x_4765_ = l_Lean_Expr_hasLooseBVars(v_f_4764_);
if (v___x_4765_ == 0)
{
lean_object* v___x_4766_; 
v___x_4766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4766_, 0, v_f_4764_);
return v___x_4766_;
}
else
{
lean_object* v___x_4767_; 
lean_dec_ref(v_f_4764_);
v___x_4767_ = lean_box(0);
return v___x_4767_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(lean_object* v_x_4785_, lean_object* v_x_4786_){
_start:
{
if (lean_obj_tag(v_x_4785_) == 6)
{
lean_object* v_body_4787_; lean_object* v___x_4788_; lean_object* v___x_4789_; 
v_body_4787_ = lean_ctor_get(v_x_4785_, 2);
lean_inc_ref(v_body_4787_);
lean_dec_ref_known(v_x_4785_, 3);
v___x_4788_ = lean_unsigned_to_nat(1u);
v___x_4789_ = lean_nat_add(v_x_4786_, v___x_4788_);
lean_dec(v_x_4786_);
v_x_4785_ = v_body_4787_;
v_x_4786_ = v___x_4789_;
goto _start;
}
else
{
lean_object* v___x_4791_; lean_object* v___x_4792_; 
v___x_4791_ = lean_unsigned_to_nat(0u);
v___x_4792_ = l___private_Lean_Expr_0__Lean_Expr_etaExpandedBody(v_x_4785_, v_x_4786_, v___x_4791_);
return v___x_4792_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_etaExpanded_x3f(lean_object* v_e_4793_){
_start:
{
lean_object* v___x_4794_; lean_object* v___x_4795_; 
v___x_4794_ = lean_unsigned_to_nat(0u);
v___x_4795_ = l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(v_e_4793_, v___x_4794_);
return v___x_4795_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_etaExpandedStrict_x3f(lean_object* v_x_4796_){
_start:
{
if (lean_obj_tag(v_x_4796_) == 6)
{
lean_object* v_body_4797_; lean_object* v___x_4798_; lean_object* v___x_4799_; 
v_body_4797_ = lean_ctor_get(v_x_4796_, 2);
lean_inc_ref(v_body_4797_);
lean_dec_ref_known(v_x_4796_, 3);
v___x_4798_ = lean_unsigned_to_nat(1u);
v___x_4799_ = l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(v_body_4797_, v___x_4798_);
return v___x_4799_;
}
else
{
lean_object* v___x_4800_; 
lean_dec_ref(v_x_4796_);
v___x_4800_ = lean_box(0);
return v___x_4800_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getOptParamDefault_x3f(lean_object* v_e_4804_){
_start:
{
lean_object* v___x_4805_; lean_object* v___x_4806_; uint8_t v___x_4807_; 
v___x_4805_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4806_ = lean_unsigned_to_nat(2u);
v___x_4807_ = l_Lean_Expr_isAppOfArity(v_e_4804_, v___x_4805_, v___x_4806_);
if (v___x_4807_ == 0)
{
lean_object* v___x_4808_; 
v___x_4808_ = lean_box(0);
return v___x_4808_;
}
else
{
lean_object* v___x_4809_; lean_object* v___x_4810_; 
v___x_4809_ = l_Lean_Expr_appArg_x21(v_e_4804_);
v___x_4810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4810_, 0, v___x_4809_);
return v___x_4810_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getOptParamDefault_x3f___boxed(lean_object* v_e_4811_){
_start:
{
lean_object* v_res_4812_; 
v_res_4812_ = l_Lean_Expr_getOptParamDefault_x3f(v_e_4811_);
lean_dec_ref(v_e_4811_);
return v_res_4812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAutoParamTactic_x3f(lean_object* v_e_4816_){
_start:
{
lean_object* v___x_4817_; lean_object* v___x_4818_; uint8_t v___x_4819_; 
v___x_4817_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4818_ = lean_unsigned_to_nat(2u);
v___x_4819_ = l_Lean_Expr_isAppOfArity(v_e_4816_, v___x_4817_, v___x_4818_);
if (v___x_4819_ == 0)
{
lean_object* v___x_4820_; 
v___x_4820_ = lean_box(0);
return v___x_4820_;
}
else
{
lean_object* v___x_4821_; lean_object* v___x_4822_; 
v___x_4821_ = l_Lean_Expr_appArg_x21(v_e_4816_);
v___x_4822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4822_, 0, v___x_4821_);
return v___x_4822_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAutoParamTactic_x3f___boxed(lean_object* v_e_4823_){
_start:
{
lean_object* v_res_4824_; 
v_res_4824_ = l_Lean_Expr_getAutoParamTactic_x3f(v_e_4823_);
lean_dec_ref(v_e_4823_);
return v_res_4824_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isOutParam(lean_object* v_e_4828_){
_start:
{
lean_object* v___x_4829_; lean_object* v___x_4830_; uint8_t v___x_4831_; 
v___x_4829_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4830_ = lean_unsigned_to_nat(1u);
v___x_4831_ = l_Lean_Expr_isAppOfArity(v_e_4828_, v___x_4829_, v___x_4830_);
return v___x_4831_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isOutParam___boxed(lean_object* v_e_4832_){
_start:
{
uint8_t v_res_4833_; lean_object* v_r_4834_; 
v_res_4833_ = l_Lean_Expr_isOutParam(v_e_4832_);
lean_dec_ref(v_e_4832_);
v_r_4834_ = lean_box(v_res_4833_);
return v_r_4834_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isSemiOutParam(lean_object* v_e_4838_){
_start:
{
lean_object* v___x_4839_; lean_object* v___x_4840_; uint8_t v___x_4841_; 
v___x_4839_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4840_ = lean_unsigned_to_nat(1u);
v___x_4841_ = l_Lean_Expr_isAppOfArity(v_e_4838_, v___x_4839_, v___x_4840_);
return v___x_4841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isSemiOutParam___boxed(lean_object* v_e_4842_){
_start:
{
uint8_t v_res_4843_; lean_object* v_r_4844_; 
v_res_4843_ = l_Lean_Expr_isSemiOutParam(v_e_4842_);
lean_dec_ref(v_e_4842_);
v_r_4844_ = lean_box(v_res_4843_);
return v_r_4844_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isOptParam(lean_object* v_e_4845_){
_start:
{
lean_object* v___x_4846_; lean_object* v___x_4847_; uint8_t v___x_4848_; 
v___x_4846_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4847_ = lean_unsigned_to_nat(2u);
v___x_4848_ = l_Lean_Expr_isAppOfArity(v_e_4845_, v___x_4846_, v___x_4847_);
return v___x_4848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isOptParam___boxed(lean_object* v_e_4849_){
_start:
{
uint8_t v_res_4850_; lean_object* v_r_4851_; 
v_res_4850_ = l_Lean_Expr_isOptParam(v_e_4849_);
lean_dec_ref(v_e_4849_);
v_r_4851_ = lean_box(v_res_4850_);
return v_r_4851_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAutoParam(lean_object* v_e_4852_){
_start:
{
lean_object* v___x_4853_; lean_object* v___x_4854_; uint8_t v___x_4855_; 
v___x_4853_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4854_ = lean_unsigned_to_nat(2u);
v___x_4855_ = l_Lean_Expr_isAppOfArity(v_e_4852_, v___x_4853_, v___x_4854_);
return v___x_4855_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAutoParam___boxed(lean_object* v_e_4856_){
_start:
{
uint8_t v_res_4857_; lean_object* v_r_4858_; 
v_res_4857_ = l_Lean_Expr_isAutoParam(v_e_4856_);
lean_dec_ref(v_e_4856_);
v_r_4858_ = lean_box(v_res_4857_);
return v_r_4858_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isTypeAnnotation(lean_object* v_e_4859_){
_start:
{
lean_object* v___x_4860_; 
v___x_4860_ = l_Lean_Expr_getAppFn(v_e_4859_);
if (lean_obj_tag(v___x_4860_) == 4)
{
lean_object* v_declName_4861_; lean_object* v___x_4862_; uint8_t v___x_4863_; 
v_declName_4861_ = lean_ctor_get(v___x_4860_, 0);
lean_inc(v_declName_4861_);
lean_dec_ref_known(v___x_4860_, 2);
v___x_4862_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4863_ = lean_name_eq(v_declName_4861_, v___x_4862_);
if (v___x_4863_ == 0)
{
lean_object* v___x_4864_; uint8_t v___x_4865_; 
v___x_4864_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4865_ = lean_name_eq(v_declName_4861_, v___x_4864_);
if (v___x_4865_ == 0)
{
lean_object* v___x_4866_; uint8_t v___x_4867_; 
v___x_4866_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4867_ = lean_name_eq(v_declName_4861_, v___x_4866_);
if (v___x_4867_ == 0)
{
lean_object* v___x_4868_; uint8_t v___x_4869_; 
v___x_4868_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4869_ = lean_name_eq(v_declName_4861_, v___x_4868_);
lean_dec(v_declName_4861_);
return v___x_4869_;
}
else
{
lean_dec(v_declName_4861_);
return v___x_4867_;
}
}
else
{
lean_dec(v_declName_4861_);
return v___x_4865_;
}
}
else
{
lean_dec(v_declName_4861_);
return v___x_4863_;
}
}
else
{
uint8_t v___x_4870_; 
lean_dec_ref(v___x_4860_);
v___x_4870_ = 0;
return v___x_4870_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isTypeAnnotation___boxed(lean_object* v_e_4871_){
_start:
{
uint8_t v_res_4872_; lean_object* v_r_4873_; 
v_res_4872_ = l_Lean_Expr_isTypeAnnotation(v_e_4871_);
lean_dec_ref(v_e_4871_);
v_r_4873_ = lean_box(v_res_4872_);
return v_r_4873_;
}
}
LEAN_EXPORT lean_object* lean_expr_consume_type_annotations(lean_object* v_e_4874_){
_start:
{
if (lean_obj_tag(v_e_4874_) == 5)
{
lean_object* v_fn_4875_; 
v_fn_4875_ = lean_ctor_get(v_e_4874_, 0);
switch(lean_obj_tag(v_fn_4875_))
{
case 4:
{
lean_object* v_arg_4876_; lean_object* v_declName_4877_; lean_object* v___x_4878_; uint8_t v___x_4879_; 
v_arg_4876_ = lean_ctor_get(v_e_4874_, 1);
v_declName_4877_ = lean_ctor_get(v_fn_4875_, 0);
v___x_4878_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4879_ = lean_name_eq(v_declName_4877_, v___x_4878_);
if (v___x_4879_ == 0)
{
lean_object* v___x_4880_; uint8_t v___x_4881_; 
v___x_4880_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4881_ = lean_name_eq(v_declName_4877_, v___x_4880_);
if (v___x_4881_ == 0)
{
return v_e_4874_;
}
else
{
lean_inc_ref(v_arg_4876_);
lean_dec_ref_known(v_e_4874_, 2);
v_e_4874_ = v_arg_4876_;
goto _start;
}
}
else
{
lean_inc_ref(v_arg_4876_);
lean_dec_ref_known(v_e_4874_, 2);
v_e_4874_ = v_arg_4876_;
goto _start;
}
}
case 5:
{
lean_object* v_fn_4884_; 
v_fn_4884_ = lean_ctor_get(v_fn_4875_, 0);
if (lean_obj_tag(v_fn_4884_) == 4)
{
lean_object* v_arg_4885_; lean_object* v_declName_4886_; lean_object* v___x_4887_; uint8_t v___x_4888_; 
v_arg_4885_ = lean_ctor_get(v_fn_4875_, 1);
v_declName_4886_ = lean_ctor_get(v_fn_4884_, 0);
v___x_4887_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4888_ = lean_name_eq(v_declName_4886_, v___x_4887_);
if (v___x_4888_ == 0)
{
lean_object* v___x_4889_; uint8_t v___x_4890_; 
v___x_4889_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4890_ = lean_name_eq(v_declName_4886_, v___x_4889_);
if (v___x_4890_ == 0)
{
return v_e_4874_;
}
else
{
lean_inc_ref(v_arg_4885_);
lean_dec_ref_known(v_e_4874_, 2);
v_e_4874_ = v_arg_4885_;
goto _start;
}
}
else
{
lean_inc_ref(v_arg_4885_);
lean_dec_ref_known(v_e_4874_, 2);
v_e_4874_ = v_arg_4885_;
goto _start;
}
}
else
{
return v_e_4874_;
}
}
default: 
{
return v_e_4874_;
}
}
}
else
{
return v_e_4874_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_cleanupAnnotations(lean_object* v_e_4893_){
_start:
{
switch(lean_obj_tag(v_e_4893_))
{
case 10:
{
lean_object* v_expr_4894_; 
v_expr_4894_ = lean_ctor_get(v_e_4893_, 1);
v_e_4893_ = v_expr_4894_;
goto _start;
}
case 5:
{
lean_object* v_fn_4896_; 
v_fn_4896_ = lean_ctor_get(v_e_4893_, 0);
switch(lean_obj_tag(v_fn_4896_))
{
case 4:
{
lean_object* v_arg_4897_; lean_object* v_declName_4898_; lean_object* v___x_4899_; uint8_t v___x_4900_; 
v_arg_4897_ = lean_ctor_get(v_e_4893_, 1);
v_declName_4898_ = lean_ctor_get(v_fn_4896_, 0);
v___x_4899_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4900_ = lean_name_eq(v_declName_4898_, v___x_4899_);
if (v___x_4900_ == 0)
{
lean_object* v___x_4901_; uint8_t v___x_4902_; 
v___x_4901_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4902_ = lean_name_eq(v_declName_4898_, v___x_4901_);
if (v___x_4902_ == 0)
{
lean_inc_ref(v_e_4893_);
return v_e_4893_;
}
else
{
v_e_4893_ = v_arg_4897_;
goto _start;
}
}
else
{
v_e_4893_ = v_arg_4897_;
goto _start;
}
}
case 5:
{
lean_object* v_fn_4905_; 
v_fn_4905_ = lean_ctor_get(v_fn_4896_, 0);
if (lean_obj_tag(v_fn_4905_) == 4)
{
lean_object* v_arg_4906_; lean_object* v_declName_4907_; lean_object* v___x_4908_; uint8_t v___x_4909_; 
v_arg_4906_ = lean_ctor_get(v_fn_4896_, 1);
v_declName_4907_ = lean_ctor_get(v_fn_4905_, 0);
v___x_4908_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4909_ = lean_name_eq(v_declName_4907_, v___x_4908_);
if (v___x_4909_ == 0)
{
lean_object* v___x_4910_; uint8_t v___x_4911_; 
v___x_4910_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4911_ = lean_name_eq(v_declName_4907_, v___x_4910_);
if (v___x_4911_ == 0)
{
lean_inc_ref(v_e_4893_);
return v_e_4893_;
}
else
{
v_e_4893_ = v_arg_4906_;
goto _start;
}
}
else
{
v_e_4893_ = v_arg_4906_;
goto _start;
}
}
else
{
lean_inc_ref(v_e_4893_);
return v_e_4893_;
}
}
default: 
{
lean_inc_ref(v_e_4893_);
return v_e_4893_;
}
}
}
default: 
{
lean_inc_ref(v_e_4893_);
return v_e_4893_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_cleanupAnnotations___boxed(lean_object* v_e_4914_){
_start:
{
lean_object* v_res_4915_; 
v_res_4915_ = l_Lean_Expr_cleanupAnnotations(v_e_4914_);
lean_dec_ref(v_e_4914_);
return v_res_4915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object* v_e_4916_){
_start:
{
lean_object* v_fn_4917_; lean_object* v___x_4918_; 
v_fn_4917_ = lean_ctor_get(v_e_4916_, 0);
v___x_4918_ = l_Lean_Expr_cleanupAnnotations(v_fn_4917_);
return v___x_4918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___redArg___boxed(lean_object* v_e_4919_){
_start:
{
lean_object* v_res_4920_; 
v_res_4920_ = l_Lean_Expr_appFnCleanup___redArg(v_e_4919_);
lean_dec_ref(v_e_4919_);
return v_res_4920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup(lean_object* v_e_4921_, lean_object* v_h_4922_){
_start:
{
lean_object* v___x_4923_; 
v___x_4923_ = l_Lean_Expr_appFnCleanup___redArg(v_e_4921_);
return v___x_4923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___boxed(lean_object* v_e_4924_, lean_object* v_h_4925_){
_start:
{
lean_object* v_res_4926_; 
v_res_4926_ = l_Lean_Expr_appFnCleanup(v_e_4924_, v_h_4925_);
lean_dec_ref(v_e_4924_);
return v_res_4926_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isFalse(lean_object* v_e_4930_){
_start:
{
lean_object* v___x_4931_; lean_object* v___x_4932_; uint8_t v___x_4933_; 
v___x_4931_ = l_Lean_Expr_cleanupAnnotations(v_e_4930_);
v___x_4932_ = ((lean_object*)(l_Lean_Expr_isFalse___closed__1));
v___x_4933_ = l_Lean_Expr_isConstOf(v___x_4931_, v___x_4932_);
lean_dec_ref(v___x_4931_);
return v___x_4933_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isFalse___boxed(lean_object* v_e_4934_){
_start:
{
uint8_t v_res_4935_; lean_object* v_r_4936_; 
v_res_4935_ = l_Lean_Expr_isFalse(v_e_4934_);
lean_dec_ref(v_e_4934_);
v_r_4936_ = lean_box(v_res_4935_);
return v_r_4936_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isTrue(lean_object* v_e_4940_){
_start:
{
lean_object* v___x_4941_; lean_object* v___x_4942_; uint8_t v___x_4943_; 
v___x_4941_ = l_Lean_Expr_cleanupAnnotations(v_e_4940_);
v___x_4942_ = ((lean_object*)(l_Lean_Expr_isTrue___closed__1));
v___x_4943_ = l_Lean_Expr_isConstOf(v___x_4941_, v___x_4942_);
lean_dec_ref(v___x_4941_);
return v___x_4943_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isTrue___boxed(lean_object* v_e_4944_){
_start:
{
uint8_t v_res_4945_; lean_object* v_r_4946_; 
v_res_4945_ = l_Lean_Expr_isTrue(v_e_4944_);
lean_dec_ref(v_e_4944_);
v_r_4946_ = lean_box(v_res_4945_);
return v_r_4946_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBoolFalse(lean_object* v_e_4952_){
_start:
{
lean_object* v___x_4953_; lean_object* v___x_4954_; uint8_t v___x_4955_; 
v___x_4953_ = l_Lean_Expr_cleanupAnnotations(v_e_4952_);
v___x_4954_ = ((lean_object*)(l_Lean_Expr_isBoolFalse___closed__2));
v___x_4955_ = l_Lean_Expr_isConstOf(v___x_4953_, v___x_4954_);
lean_dec_ref(v___x_4953_);
return v___x_4955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBoolFalse___boxed(lean_object* v_e_4956_){
_start:
{
uint8_t v_res_4957_; lean_object* v_r_4958_; 
v_res_4957_ = l_Lean_Expr_isBoolFalse(v_e_4956_);
lean_dec_ref(v_e_4956_);
v_r_4958_ = lean_box(v_res_4957_);
return v_r_4958_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBoolTrue(lean_object* v_e_4962_){
_start:
{
lean_object* v___x_4963_; lean_object* v___x_4964_; uint8_t v___x_4965_; 
v___x_4963_ = l_Lean_Expr_cleanupAnnotations(v_e_4962_);
v___x_4964_ = ((lean_object*)(l_Lean_Expr_isBoolTrue___closed__0));
v___x_4965_ = l_Lean_Expr_isConstOf(v___x_4963_, v___x_4964_);
lean_dec_ref(v___x_4963_);
return v___x_4965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBoolTrue___boxed(lean_object* v_e_4966_){
_start:
{
uint8_t v_res_4967_; lean_object* v_r_4968_; 
v_res_4967_ = l_Lean_Expr_isBoolTrue(v_e_4966_);
lean_dec_ref(v_e_4966_);
v_r_4968_ = lean_box(v_res_4967_);
return v_r_4968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallArity(lean_object* v_x_4969_){
_start:
{
switch(lean_obj_tag(v_x_4969_))
{
case 10:
{
lean_object* v_expr_4970_; 
v_expr_4970_ = lean_ctor_get(v_x_4969_, 1);
lean_inc_ref(v_expr_4970_);
lean_dec_ref_known(v_x_4969_, 2);
v_x_4969_ = v_expr_4970_;
goto _start;
}
case 7:
{
lean_object* v_body_4972_; lean_object* v___x_4973_; lean_object* v___x_4974_; lean_object* v___x_4975_; 
v_body_4972_ = lean_ctor_get(v_x_4969_, 2);
lean_inc_ref(v_body_4972_);
lean_dec_ref_known(v_x_4969_, 3);
v___x_4973_ = l_Lean_Expr_getForallArity(v_body_4972_);
v___x_4974_ = lean_unsigned_to_nat(1u);
v___x_4975_ = lean_nat_add(v___x_4973_, v___x_4974_);
lean_dec(v___x_4973_);
return v___x_4975_;
}
default: 
{
uint8_t v___x_4976_; uint8_t v___x_4977_; 
v___x_4976_ = 0;
v___x_4977_ = l_Lean_Expr_isHeadBetaTarget(v_x_4969_, v___x_4976_);
if (v___x_4977_ == 0)
{
lean_object* v_e_x27_4978_; uint8_t v___x_4979_; 
v_e_x27_4978_ = l_Lean_Expr_cleanupAnnotations(v_x_4969_);
v___x_4979_ = lean_expr_eqv(v_x_4969_, v_e_x27_4978_);
lean_dec_ref(v_x_4969_);
if (v___x_4979_ == 0)
{
v_x_4969_ = v_e_x27_4978_;
goto _start;
}
else
{
lean_object* v___x_4981_; 
lean_dec_ref(v_e_x27_4978_);
v___x_4981_ = lean_unsigned_to_nat(0u);
return v___x_4981_;
}
}
else
{
lean_object* v___x_4982_; 
v___x_4982_ = l_Lean_Expr_headBeta(v_x_4969_);
v_x_4969_ = v___x_4982_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_nat_x3f(lean_object* v_e_4984_){
_start:
{
lean_object* v___x_4985_; uint8_t v___x_4986_; 
v___x_4985_ = l_Lean_Expr_cleanupAnnotations(v_e_4984_);
v___x_4986_ = l_Lean_Expr_isApp(v___x_4985_);
if (v___x_4986_ == 0)
{
lean_object* v___x_4987_; 
lean_dec_ref(v___x_4985_);
v___x_4987_ = lean_box(0);
return v___x_4987_;
}
else
{
lean_object* v___x_4988_; uint8_t v___x_4989_; 
v___x_4988_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4985_);
lean_dec_ref(v___x_4985_);
v___x_4989_ = l_Lean_Expr_isApp(v___x_4988_);
if (v___x_4989_ == 0)
{
lean_object* v___x_4990_; 
lean_dec_ref(v___x_4988_);
v___x_4990_ = lean_box(0);
return v___x_4990_;
}
else
{
lean_object* v_arg_4991_; lean_object* v___x_4992_; uint8_t v___x_4993_; 
v_arg_4991_ = lean_ctor_get(v___x_4988_, 1);
lean_inc_ref(v_arg_4991_);
v___x_4992_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4988_);
lean_dec_ref(v___x_4988_);
v___x_4993_ = l_Lean_Expr_isApp(v___x_4992_);
if (v___x_4993_ == 0)
{
lean_object* v___x_4994_; 
lean_dec_ref(v___x_4992_);
lean_dec_ref(v_arg_4991_);
v___x_4994_ = lean_box(0);
return v___x_4994_;
}
else
{
lean_object* v___x_4995_; lean_object* v___x_4996_; uint8_t v___x_4997_; 
v___x_4995_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4992_);
lean_dec_ref(v___x_4992_);
v___x_4996_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__2));
v___x_4997_ = l_Lean_Expr_isConstOf(v___x_4995_, v___x_4996_);
lean_dec_ref(v___x_4995_);
if (v___x_4997_ == 0)
{
lean_object* v___x_4998_; 
lean_dec_ref(v_arg_4991_);
v___x_4998_ = lean_box(0);
return v___x_4998_;
}
else
{
if (lean_obj_tag(v_arg_4991_) == 9)
{
lean_object* v_a_4999_; 
v_a_4999_ = lean_ctor_get(v_arg_4991_, 0);
lean_inc_ref(v_a_4999_);
lean_dec_ref_known(v_arg_4991_, 1);
if (lean_obj_tag(v_a_4999_) == 0)
{
lean_object* v_val_5000_; lean_object* v___x_5002_; uint8_t v_isShared_5003_; uint8_t v_isSharedCheck_5007_; 
v_val_5000_ = lean_ctor_get(v_a_4999_, 0);
v_isSharedCheck_5007_ = !lean_is_exclusive(v_a_4999_);
if (v_isSharedCheck_5007_ == 0)
{
v___x_5002_ = v_a_4999_;
v_isShared_5003_ = v_isSharedCheck_5007_;
goto v_resetjp_5001_;
}
else
{
lean_inc(v_val_5000_);
lean_dec(v_a_4999_);
v___x_5002_ = lean_box(0);
v_isShared_5003_ = v_isSharedCheck_5007_;
goto v_resetjp_5001_;
}
v_resetjp_5001_:
{
lean_object* v___x_5005_; 
if (v_isShared_5003_ == 0)
{
lean_ctor_set_tag(v___x_5002_, 1);
v___x_5005_ = v___x_5002_;
goto v_reusejp_5004_;
}
else
{
lean_object* v_reuseFailAlloc_5006_; 
v_reuseFailAlloc_5006_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5006_, 0, v_val_5000_);
v___x_5005_ = v_reuseFailAlloc_5006_;
goto v_reusejp_5004_;
}
v_reusejp_5004_:
{
return v___x_5005_;
}
}
}
else
{
lean_object* v___x_5008_; 
lean_dec_ref(v_a_4999_);
v___x_5008_ = lean_box(0);
return v___x_5008_;
}
}
else
{
lean_object* v___x_5009_; 
lean_dec_ref(v_arg_4991_);
v___x_5009_ = lean_box(0);
return v___x_5009_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_nat_x3f___boxed(lean_object* v_e_5010_){
_start:
{
lean_object* v_res_5011_; 
v_res_5011_ = l_Lean_Expr_nat_x3f(v_e_5010_);
lean_dec_ref(v_e_5010_);
return v_res_5011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_int_x3f(lean_object* v_e_5017_){
_start:
{
lean_object* v___x_5030_; uint8_t v___x_5031_; 
v___x_5030_ = l_Lean_Expr_cleanupAnnotations(v_e_5017_);
v___x_5031_ = l_Lean_Expr_isApp(v___x_5030_);
if (v___x_5031_ == 0)
{
lean_dec_ref(v___x_5030_);
goto v___jp_5018_;
}
else
{
lean_object* v_arg_5032_; lean_object* v___x_5033_; uint8_t v___x_5034_; 
v_arg_5032_ = lean_ctor_get(v___x_5030_, 1);
lean_inc_ref(v_arg_5032_);
v___x_5033_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5030_);
lean_dec_ref(v___x_5030_);
v___x_5034_ = l_Lean_Expr_isApp(v___x_5033_);
if (v___x_5034_ == 0)
{
lean_dec_ref(v___x_5033_);
lean_dec_ref(v_arg_5032_);
goto v___jp_5018_;
}
else
{
lean_object* v___x_5035_; uint8_t v___x_5036_; 
v___x_5035_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5033_);
lean_dec_ref(v___x_5033_);
v___x_5036_ = l_Lean_Expr_isApp(v___x_5035_);
if (v___x_5036_ == 0)
{
lean_dec_ref(v___x_5035_);
lean_dec_ref(v_arg_5032_);
goto v___jp_5018_;
}
else
{
lean_object* v___x_5037_; lean_object* v___x_5038_; uint8_t v___x_5039_; 
v___x_5037_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5035_);
lean_dec_ref(v___x_5035_);
v___x_5038_ = ((lean_object*)(l_Lean_Expr_int_x3f___closed__2));
v___x_5039_ = l_Lean_Expr_isConstOf(v___x_5037_, v___x_5038_);
lean_dec_ref(v___x_5037_);
if (v___x_5039_ == 0)
{
lean_dec_ref(v_arg_5032_);
goto v___jp_5018_;
}
else
{
lean_object* v___x_5040_; 
v___x_5040_ = l_Lean_Expr_nat_x3f(v_arg_5032_);
lean_dec_ref(v_arg_5032_);
if (lean_obj_tag(v___x_5040_) == 0)
{
lean_object* v___x_5041_; 
v___x_5041_ = lean_box(0);
return v___x_5041_;
}
else
{
lean_object* v_val_5042_; lean_object* v___x_5044_; uint8_t v_isShared_5045_; uint8_t v_isSharedCheck_5054_; 
v_val_5042_ = lean_ctor_get(v___x_5040_, 0);
v_isSharedCheck_5054_ = !lean_is_exclusive(v___x_5040_);
if (v_isSharedCheck_5054_ == 0)
{
v___x_5044_ = v___x_5040_;
v_isShared_5045_ = v_isSharedCheck_5054_;
goto v_resetjp_5043_;
}
else
{
lean_inc(v_val_5042_);
lean_dec(v___x_5040_);
v___x_5044_ = lean_box(0);
v_isShared_5045_ = v_isSharedCheck_5054_;
goto v_resetjp_5043_;
}
v_resetjp_5043_:
{
lean_object* v___x_5046_; uint8_t v___x_5047_; 
v___x_5046_ = lean_unsigned_to_nat(0u);
v___x_5047_ = lean_nat_dec_eq(v_val_5042_, v___x_5046_);
if (v___x_5047_ == 0)
{
lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v___x_5051_; 
v___x_5048_ = lean_nat_to_int(v_val_5042_);
v___x_5049_ = lean_int_neg(v___x_5048_);
lean_dec(v___x_5048_);
if (v_isShared_5045_ == 0)
{
lean_ctor_set(v___x_5044_, 0, v___x_5049_);
v___x_5051_ = v___x_5044_;
goto v_reusejp_5050_;
}
else
{
lean_object* v_reuseFailAlloc_5052_; 
v_reuseFailAlloc_5052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5052_, 0, v___x_5049_);
v___x_5051_ = v_reuseFailAlloc_5052_;
goto v_reusejp_5050_;
}
v_reusejp_5050_:
{
return v___x_5051_;
}
}
else
{
lean_object* v___x_5053_; 
lean_del_object(v___x_5044_);
lean_dec(v_val_5042_);
v___x_5053_ = lean_box(0);
return v___x_5053_;
}
}
}
}
}
}
}
v___jp_5018_:
{
lean_object* v___x_5019_; 
v___x_5019_ = l_Lean_Expr_nat_x3f(v_e_5017_);
if (lean_obj_tag(v___x_5019_) == 0)
{
lean_object* v___x_5020_; 
v___x_5020_ = lean_box(0);
return v___x_5020_;
}
else
{
lean_object* v_val_5021_; lean_object* v___x_5023_; uint8_t v_isShared_5024_; uint8_t v_isSharedCheck_5029_; 
v_val_5021_ = lean_ctor_get(v___x_5019_, 0);
v_isSharedCheck_5029_ = !lean_is_exclusive(v___x_5019_);
if (v_isSharedCheck_5029_ == 0)
{
v___x_5023_ = v___x_5019_;
v_isShared_5024_ = v_isSharedCheck_5029_;
goto v_resetjp_5022_;
}
else
{
lean_inc(v_val_5021_);
lean_dec(v___x_5019_);
v___x_5023_ = lean_box(0);
v_isShared_5024_ = v_isSharedCheck_5029_;
goto v_resetjp_5022_;
}
v_resetjp_5022_:
{
lean_object* v___x_5025_; lean_object* v___x_5027_; 
v___x_5025_ = lean_nat_to_int(v_val_5021_);
if (v_isShared_5024_ == 0)
{
lean_ctor_set(v___x_5023_, 0, v___x_5025_);
v___x_5027_ = v___x_5023_;
goto v_reusejp_5026_;
}
else
{
lean_object* v_reuseFailAlloc_5028_; 
v_reuseFailAlloc_5028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5028_, 0, v___x_5025_);
v___x_5027_ = v_reuseFailAlloc_5028_;
goto v_reusejp_5026_;
}
v_reusejp_5026_:
{
return v___x_5027_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_int_x3f___boxed(lean_object* v_e_5055_){
_start:
{
lean_object* v_res_5056_; 
v_res_5056_ = l_Lean_Expr_int_x3f(v_e_5055_);
lean_dec_ref(v_e_5055_);
return v_res_5056_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(lean_object* v_p_5057_, lean_object* v_e_5058_){
_start:
{
uint8_t v___x_5059_; lean_object* v_d_5061_; lean_object* v_b_5062_; 
v___x_5059_ = l_Lean_Expr_hasFVar(v_e_5058_);
if (v___x_5059_ == 0)
{
lean_dec_ref(v_e_5058_);
lean_dec_ref(v_p_5057_);
return v___x_5059_;
}
else
{
switch(lean_obj_tag(v_e_5058_))
{
case 7:
{
lean_object* v_binderType_5065_; lean_object* v_body_5066_; 
v_binderType_5065_ = lean_ctor_get(v_e_5058_, 1);
lean_inc_ref(v_binderType_5065_);
v_body_5066_ = lean_ctor_get(v_e_5058_, 2);
lean_inc_ref(v_body_5066_);
lean_dec_ref_known(v_e_5058_, 3);
v_d_5061_ = v_binderType_5065_;
v_b_5062_ = v_body_5066_;
goto v___jp_5060_;
}
case 6:
{
lean_object* v_binderType_5067_; lean_object* v_body_5068_; 
v_binderType_5067_ = lean_ctor_get(v_e_5058_, 1);
lean_inc_ref(v_binderType_5067_);
v_body_5068_ = lean_ctor_get(v_e_5058_, 2);
lean_inc_ref(v_body_5068_);
lean_dec_ref_known(v_e_5058_, 3);
v_d_5061_ = v_binderType_5067_;
v_b_5062_ = v_body_5068_;
goto v___jp_5060_;
}
case 10:
{
lean_object* v_expr_5069_; 
v_expr_5069_ = lean_ctor_get(v_e_5058_, 1);
lean_inc_ref(v_expr_5069_);
lean_dec_ref_known(v_e_5058_, 2);
v_e_5058_ = v_expr_5069_;
goto _start;
}
case 8:
{
lean_object* v_type_5071_; lean_object* v_value_5072_; lean_object* v_body_5073_; uint8_t v___x_5074_; 
v_type_5071_ = lean_ctor_get(v_e_5058_, 1);
lean_inc_ref(v_type_5071_);
v_value_5072_ = lean_ctor_get(v_e_5058_, 2);
lean_inc_ref(v_value_5072_);
v_body_5073_ = lean_ctor_get(v_e_5058_, 3);
lean_inc_ref(v_body_5073_);
lean_dec_ref_known(v_e_5058_, 4);
lean_inc_ref(v_p_5057_);
v___x_5074_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(v_p_5057_, v_type_5071_);
if (v___x_5074_ == 0)
{
uint8_t v___x_5075_; 
lean_inc_ref(v_p_5057_);
v___x_5075_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(v_p_5057_, v_value_5072_);
if (v___x_5075_ == 0)
{
v_e_5058_ = v_body_5073_;
goto _start;
}
else
{
lean_dec_ref(v_body_5073_);
lean_dec_ref(v_p_5057_);
return v___x_5059_;
}
}
else
{
lean_dec_ref(v_body_5073_);
lean_dec_ref(v_value_5072_);
lean_dec_ref(v_p_5057_);
return v___x_5059_;
}
}
case 5:
{
lean_object* v_fn_5077_; lean_object* v_arg_5078_; uint8_t v___x_5079_; 
v_fn_5077_ = lean_ctor_get(v_e_5058_, 0);
lean_inc_ref(v_fn_5077_);
v_arg_5078_ = lean_ctor_get(v_e_5058_, 1);
lean_inc_ref(v_arg_5078_);
lean_dec_ref_known(v_e_5058_, 2);
lean_inc_ref(v_p_5057_);
v___x_5079_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(v_p_5057_, v_fn_5077_);
if (v___x_5079_ == 0)
{
v_e_5058_ = v_arg_5078_;
goto _start;
}
else
{
lean_dec_ref(v_arg_5078_);
lean_dec_ref(v_p_5057_);
return v___x_5059_;
}
}
case 11:
{
lean_object* v_struct_5081_; 
v_struct_5081_ = lean_ctor_get(v_e_5058_, 2);
lean_inc_ref(v_struct_5081_);
lean_dec_ref_known(v_e_5058_, 3);
v_e_5058_ = v_struct_5081_;
goto _start;
}
case 1:
{
lean_object* v_fvarId_5083_; lean_object* v___x_5084_; uint8_t v___x_5085_; 
v_fvarId_5083_ = lean_ctor_get(v_e_5058_, 0);
lean_inc(v_fvarId_5083_);
lean_dec_ref_known(v_e_5058_, 1);
v___x_5084_ = lean_apply_1(v_p_5057_, v_fvarId_5083_);
v___x_5085_ = lean_unbox(v___x_5084_);
return v___x_5085_;
}
default: 
{
uint8_t v___x_5086_; 
lean_dec_ref(v_e_5058_);
lean_dec_ref(v_p_5057_);
v___x_5086_ = 0;
return v___x_5086_;
}
}
}
v___jp_5060_:
{
uint8_t v___x_5063_; 
lean_inc_ref(v_p_5057_);
v___x_5063_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(v_p_5057_, v_d_5061_);
if (v___x_5063_ == 0)
{
v_e_5058_ = v_b_5062_;
goto _start;
}
else
{
lean_dec_ref(v_b_5062_);
lean_dec_ref(v_p_5057_);
return v___x_5059_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___boxed(lean_object* v_p_5087_, lean_object* v_e_5088_){
_start:
{
uint8_t v_res_5089_; lean_object* v_r_5090_; 
v_res_5089_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(v_p_5087_, v_e_5088_);
v_r_5090_ = lean_box(v_res_5089_);
return v_r_5090_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyFVar(lean_object* v_e_5091_, lean_object* v_p_5092_){
_start:
{
uint8_t v___x_5093_; 
v___x_5093_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(v_p_5092_, v_e_5091_);
return v___x_5093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyFVar___boxed(lean_object* v_e_5094_, lean_object* v_p_5095_){
_start:
{
uint8_t v_res_5096_; lean_object* v_r_5097_; 
v_res_5096_ = l_Lean_Expr_hasAnyFVar(v_e_5094_, v_p_5095_);
v_r_5097_ = lean_box(v_res_5096_);
return v_r_5097_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(lean_object* v_fvarId_5098_, lean_object* v_e_5099_){
_start:
{
uint8_t v___x_5100_; lean_object* v_d_5102_; lean_object* v_b_5103_; 
v___x_5100_ = l_Lean_Expr_hasFVar(v_e_5099_);
if (v___x_5100_ == 0)
{
return v___x_5100_;
}
else
{
switch(lean_obj_tag(v_e_5099_))
{
case 7:
{
lean_object* v_binderType_5106_; lean_object* v_body_5107_; 
v_binderType_5106_ = lean_ctor_get(v_e_5099_, 1);
v_body_5107_ = lean_ctor_get(v_e_5099_, 2);
v_d_5102_ = v_binderType_5106_;
v_b_5103_ = v_body_5107_;
goto v___jp_5101_;
}
case 6:
{
lean_object* v_binderType_5108_; lean_object* v_body_5109_; 
v_binderType_5108_ = lean_ctor_get(v_e_5099_, 1);
v_body_5109_ = lean_ctor_get(v_e_5099_, 2);
v_d_5102_ = v_binderType_5108_;
v_b_5103_ = v_body_5109_;
goto v___jp_5101_;
}
case 10:
{
lean_object* v_expr_5110_; 
v_expr_5110_ = lean_ctor_get(v_e_5099_, 1);
v_e_5099_ = v_expr_5110_;
goto _start;
}
case 8:
{
lean_object* v_type_5112_; lean_object* v_value_5113_; lean_object* v_body_5114_; uint8_t v___x_5115_; 
v_type_5112_ = lean_ctor_get(v_e_5099_, 1);
v_value_5113_ = lean_ctor_get(v_e_5099_, 2);
v_body_5114_ = lean_ctor_get(v_e_5099_, 3);
v___x_5115_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5098_, v_type_5112_);
if (v___x_5115_ == 0)
{
uint8_t v___x_5116_; 
v___x_5116_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5098_, v_value_5113_);
if (v___x_5116_ == 0)
{
v_e_5099_ = v_body_5114_;
goto _start;
}
else
{
return v___x_5100_;
}
}
else
{
return v___x_5100_;
}
}
case 5:
{
lean_object* v_fn_5118_; lean_object* v_arg_5119_; uint8_t v___x_5120_; 
v_fn_5118_ = lean_ctor_get(v_e_5099_, 0);
v_arg_5119_ = lean_ctor_get(v_e_5099_, 1);
v___x_5120_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5098_, v_fn_5118_);
if (v___x_5120_ == 0)
{
v_e_5099_ = v_arg_5119_;
goto _start;
}
else
{
return v___x_5100_;
}
}
case 11:
{
lean_object* v_struct_5122_; 
v_struct_5122_ = lean_ctor_get(v_e_5099_, 2);
v_e_5099_ = v_struct_5122_;
goto _start;
}
case 1:
{
lean_object* v_fvarId_5124_; uint8_t v___x_5125_; 
v_fvarId_5124_ = lean_ctor_get(v_e_5099_, 0);
v___x_5125_ = lean_name_eq(v_fvarId_5124_, v_fvarId_5098_);
return v___x_5125_;
}
default: 
{
uint8_t v___x_5126_; 
v___x_5126_ = 0;
return v___x_5126_;
}
}
}
v___jp_5101_:
{
uint8_t v___x_5104_; 
v___x_5104_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5098_, v_d_5102_);
if (v___x_5104_ == 0)
{
v_e_5099_ = v_b_5103_;
goto _start;
}
else
{
return v___x_5100_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0___boxed(lean_object* v_fvarId_5127_, lean_object* v_e_5128_){
_start:
{
uint8_t v_res_5129_; lean_object* v_r_5130_; 
v_res_5129_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5127_, v_e_5128_);
lean_dec_ref(v_e_5128_);
lean_dec(v_fvarId_5127_);
v_r_5130_ = lean_box(v_res_5129_);
return v_r_5130_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_containsFVar(lean_object* v_e_5131_, lean_object* v_fvarId_5132_){
_start:
{
uint8_t v___x_5133_; 
v___x_5133_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5132_, v_e_5131_);
return v___x_5133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_containsFVar___boxed(lean_object* v_e_5134_, lean_object* v_fvarId_5135_){
_start:
{
uint8_t v_res_5136_; lean_object* v_r_5137_; 
v_res_5136_ = l_Lean_Expr_containsFVar(v_e_5134_, v_fvarId_5135_);
lean_dec(v_fvarId_5135_);
lean_dec_ref(v_e_5134_);
v_r_5137_ = lean_box(v_res_5136_);
return v_r_5137_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(lean_object* v_p_5138_, lean_object* v_e_5139_){
_start:
{
uint8_t v___x_5140_; lean_object* v_d_5142_; lean_object* v_b_5143_; 
v___x_5140_ = l_Lean_Expr_hasExprMVar(v_e_5139_);
if (v___x_5140_ == 0)
{
lean_dec_ref(v_e_5139_);
lean_dec_ref(v_p_5138_);
return v___x_5140_;
}
else
{
switch(lean_obj_tag(v_e_5139_))
{
case 7:
{
lean_object* v_binderType_5146_; lean_object* v_body_5147_; 
v_binderType_5146_ = lean_ctor_get(v_e_5139_, 1);
lean_inc_ref(v_binderType_5146_);
v_body_5147_ = lean_ctor_get(v_e_5139_, 2);
lean_inc_ref(v_body_5147_);
lean_dec_ref_known(v_e_5139_, 3);
v_d_5142_ = v_binderType_5146_;
v_b_5143_ = v_body_5147_;
goto v___jp_5141_;
}
case 6:
{
lean_object* v_binderType_5148_; lean_object* v_body_5149_; 
v_binderType_5148_ = lean_ctor_get(v_e_5139_, 1);
lean_inc_ref(v_binderType_5148_);
v_body_5149_ = lean_ctor_get(v_e_5139_, 2);
lean_inc_ref(v_body_5149_);
lean_dec_ref_known(v_e_5139_, 3);
v_d_5142_ = v_binderType_5148_;
v_b_5143_ = v_body_5149_;
goto v___jp_5141_;
}
case 10:
{
lean_object* v_expr_5150_; 
v_expr_5150_ = lean_ctor_get(v_e_5139_, 1);
lean_inc_ref(v_expr_5150_);
lean_dec_ref_known(v_e_5139_, 2);
v_e_5139_ = v_expr_5150_;
goto _start;
}
case 8:
{
lean_object* v_type_5152_; lean_object* v_value_5153_; lean_object* v_body_5154_; uint8_t v___x_5155_; 
v_type_5152_ = lean_ctor_get(v_e_5139_, 1);
lean_inc_ref(v_type_5152_);
v_value_5153_ = lean_ctor_get(v_e_5139_, 2);
lean_inc_ref(v_value_5153_);
v_body_5154_ = lean_ctor_get(v_e_5139_, 3);
lean_inc_ref(v_body_5154_);
lean_dec_ref_known(v_e_5139_, 4);
lean_inc_ref(v_p_5138_);
v___x_5155_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(v_p_5138_, v_type_5152_);
if (v___x_5155_ == 0)
{
uint8_t v___x_5156_; 
lean_inc_ref(v_p_5138_);
v___x_5156_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(v_p_5138_, v_value_5153_);
if (v___x_5156_ == 0)
{
v_e_5139_ = v_body_5154_;
goto _start;
}
else
{
lean_dec_ref(v_body_5154_);
lean_dec_ref(v_p_5138_);
return v___x_5140_;
}
}
else
{
lean_dec_ref(v_body_5154_);
lean_dec_ref(v_value_5153_);
lean_dec_ref(v_p_5138_);
return v___x_5140_;
}
}
case 5:
{
lean_object* v_fn_5158_; lean_object* v_arg_5159_; uint8_t v___x_5160_; 
v_fn_5158_ = lean_ctor_get(v_e_5139_, 0);
lean_inc_ref(v_fn_5158_);
v_arg_5159_ = lean_ctor_get(v_e_5139_, 1);
lean_inc_ref(v_arg_5159_);
lean_dec_ref_known(v_e_5139_, 2);
lean_inc_ref(v_p_5138_);
v___x_5160_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(v_p_5138_, v_fn_5158_);
if (v___x_5160_ == 0)
{
v_e_5139_ = v_arg_5159_;
goto _start;
}
else
{
lean_dec_ref(v_arg_5159_);
lean_dec_ref(v_p_5138_);
return v___x_5140_;
}
}
case 11:
{
lean_object* v_struct_5162_; 
v_struct_5162_ = lean_ctor_get(v_e_5139_, 2);
lean_inc_ref(v_struct_5162_);
lean_dec_ref_known(v_e_5139_, 3);
v_e_5139_ = v_struct_5162_;
goto _start;
}
case 2:
{
lean_object* v_mvarId_5164_; lean_object* v___x_5165_; uint8_t v___x_5166_; 
v_mvarId_5164_ = lean_ctor_get(v_e_5139_, 0);
lean_inc(v_mvarId_5164_);
lean_dec_ref_known(v_e_5139_, 1);
v___x_5165_ = lean_apply_1(v_p_5138_, v_mvarId_5164_);
v___x_5166_ = lean_unbox(v___x_5165_);
return v___x_5166_;
}
default: 
{
uint8_t v___x_5167_; 
lean_dec_ref(v_e_5139_);
lean_dec_ref(v_p_5138_);
v___x_5167_ = 0;
return v___x_5167_;
}
}
}
v___jp_5141_:
{
uint8_t v___x_5144_; 
lean_inc_ref(v_p_5138_);
v___x_5144_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(v_p_5138_, v_d_5142_);
if (v___x_5144_ == 0)
{
v_e_5139_ = v_b_5143_;
goto _start;
}
else
{
lean_dec_ref(v_b_5143_);
lean_dec_ref(v_p_5138_);
return v___x_5140_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___boxed(lean_object* v_p_5168_, lean_object* v_e_5169_){
_start:
{
uint8_t v_res_5170_; lean_object* v_r_5171_; 
v_res_5170_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(v_p_5168_, v_e_5169_);
v_r_5171_ = lean_box(v_res_5170_);
return v_r_5171_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyMVar(lean_object* v_e_5172_, lean_object* v_p_5173_){
_start:
{
uint8_t v___x_5174_; 
v___x_5174_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(v_p_5173_, v_e_5172_);
return v___x_5174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyMVar___boxed(lean_object* v_e_5175_, lean_object* v_p_5176_){
_start:
{
uint8_t v_res_5177_; lean_object* v_r_5178_; 
v_res_5177_ = l_Lean_Expr_hasAnyMVar(v_e_5175_, v_p_5176_);
v_r_5178_ = lean_box(v_res_5177_);
return v_r_5178_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(lean_object* v_mvarId_5179_, lean_object* v_e_5180_){
_start:
{
uint8_t v___x_5181_; lean_object* v_d_5183_; lean_object* v_b_5184_; 
v___x_5181_ = l_Lean_Expr_hasExprMVar(v_e_5180_);
if (v___x_5181_ == 0)
{
return v___x_5181_;
}
else
{
switch(lean_obj_tag(v_e_5180_))
{
case 7:
{
lean_object* v_binderType_5187_; lean_object* v_body_5188_; 
v_binderType_5187_ = lean_ctor_get(v_e_5180_, 1);
v_body_5188_ = lean_ctor_get(v_e_5180_, 2);
v_d_5183_ = v_binderType_5187_;
v_b_5184_ = v_body_5188_;
goto v___jp_5182_;
}
case 6:
{
lean_object* v_binderType_5189_; lean_object* v_body_5190_; 
v_binderType_5189_ = lean_ctor_get(v_e_5180_, 1);
v_body_5190_ = lean_ctor_get(v_e_5180_, 2);
v_d_5183_ = v_binderType_5189_;
v_b_5184_ = v_body_5190_;
goto v___jp_5182_;
}
case 10:
{
lean_object* v_expr_5191_; 
v_expr_5191_ = lean_ctor_get(v_e_5180_, 1);
v_e_5180_ = v_expr_5191_;
goto _start;
}
case 8:
{
lean_object* v_type_5193_; lean_object* v_value_5194_; lean_object* v_body_5195_; uint8_t v___x_5196_; 
v_type_5193_ = lean_ctor_get(v_e_5180_, 1);
v_value_5194_ = lean_ctor_get(v_e_5180_, 2);
v_body_5195_ = lean_ctor_get(v_e_5180_, 3);
v___x_5196_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5179_, v_type_5193_);
if (v___x_5196_ == 0)
{
uint8_t v___x_5197_; 
v___x_5197_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5179_, v_value_5194_);
if (v___x_5197_ == 0)
{
v_e_5180_ = v_body_5195_;
goto _start;
}
else
{
return v___x_5181_;
}
}
else
{
return v___x_5181_;
}
}
case 5:
{
lean_object* v_fn_5199_; lean_object* v_arg_5200_; uint8_t v___x_5201_; 
v_fn_5199_ = lean_ctor_get(v_e_5180_, 0);
v_arg_5200_ = lean_ctor_get(v_e_5180_, 1);
v___x_5201_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5179_, v_fn_5199_);
if (v___x_5201_ == 0)
{
v_e_5180_ = v_arg_5200_;
goto _start;
}
else
{
return v___x_5181_;
}
}
case 11:
{
lean_object* v_struct_5203_; 
v_struct_5203_ = lean_ctor_get(v_e_5180_, 2);
v_e_5180_ = v_struct_5203_;
goto _start;
}
case 2:
{
lean_object* v_mvarId_5205_; uint8_t v___x_5206_; 
v_mvarId_5205_ = lean_ctor_get(v_e_5180_, 0);
v___x_5206_ = lean_name_eq(v_mvarId_5205_, v_mvarId_5179_);
return v___x_5206_;
}
default: 
{
uint8_t v___x_5207_; 
v___x_5207_ = 0;
return v___x_5207_;
}
}
}
v___jp_5182_:
{
uint8_t v___x_5185_; 
v___x_5185_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5179_, v_d_5183_);
if (v___x_5185_ == 0)
{
v_e_5180_ = v_b_5184_;
goto _start;
}
else
{
return v___x_5181_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0___boxed(lean_object* v_mvarId_5208_, lean_object* v_e_5209_){
_start:
{
uint8_t v_res_5210_; lean_object* v_r_5211_; 
v_res_5210_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5208_, v_e_5209_);
lean_dec_ref(v_e_5209_);
lean_dec(v_mvarId_5208_);
v_r_5211_ = lean_box(v_res_5210_);
return v_r_5211_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_containsMVar(lean_object* v_e_5212_, lean_object* v_mvarId_5213_){
_start:
{
uint8_t v___x_5214_; 
v___x_5214_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5213_, v_e_5212_);
return v___x_5214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_containsMVar___boxed(lean_object* v_e_5215_, lean_object* v_mvarId_5216_){
_start:
{
uint8_t v_res_5217_; lean_object* v_r_5218_; 
v_res_5217_ = l_Lean_Expr_containsMVar(v_e_5215_, v_mvarId_5216_);
lean_dec(v_mvarId_5216_);
lean_dec_ref(v_e_5215_);
v_r_5218_ = lean_box(v_res_5217_);
return v_r_5218_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1(void){
_start:
{
lean_object* v___x_5220_; lean_object* v___x_5221_; lean_object* v___x_5222_; lean_object* v___x_5223_; lean_object* v___x_5224_; lean_object* v___x_5225_; 
v___x_5220_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_5221_ = lean_unsigned_to_nat(18u);
v___x_5222_ = lean_unsigned_to_nat(1956u);
v___x_5223_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__0));
v___x_5224_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5225_ = l_mkPanicMessageWithDecl(v___x_5224_, v___x_5223_, v___x_5222_, v___x_5221_, v___x_5220_);
return v___x_5225_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl(lean_object* v_e_5226_, lean_object* v_newFn_5227_, lean_object* v_newArg_5228_){
_start:
{
if (lean_obj_tag(v_e_5226_) == 5)
{
lean_object* v_fn_5229_; lean_object* v_arg_5230_; size_t v___x_5231_; size_t v___x_5232_; uint8_t v___x_5233_; 
v_fn_5229_ = lean_ctor_get(v_e_5226_, 0);
v_arg_5230_ = lean_ctor_get(v_e_5226_, 1);
v___x_5231_ = lean_ptr_addr(v_fn_5229_);
v___x_5232_ = lean_ptr_addr(v_newFn_5227_);
v___x_5233_ = lean_usize_dec_eq(v___x_5231_, v___x_5232_);
if (v___x_5233_ == 0)
{
lean_object* v___x_5234_; 
v___x_5234_ = l_Lean_Expr_app___override(v_newFn_5227_, v_newArg_5228_);
return v___x_5234_;
}
else
{
size_t v___x_5235_; size_t v___x_5236_; uint8_t v___x_5237_; 
v___x_5235_ = lean_ptr_addr(v_arg_5230_);
v___x_5236_ = lean_ptr_addr(v_newArg_5228_);
v___x_5237_ = lean_usize_dec_eq(v___x_5235_, v___x_5236_);
if (v___x_5237_ == 0)
{
lean_object* v___x_5238_; 
v___x_5238_ = l_Lean_Expr_app___override(v_newFn_5227_, v_newArg_5228_);
return v___x_5238_;
}
else
{
lean_dec_ref(v_newArg_5228_);
lean_dec_ref(v_newFn_5227_);
lean_inc_ref(v_e_5226_);
return v_e_5226_;
}
}
}
else
{
lean_object* v___x_5239_; lean_object* v___x_5240_; lean_object* v___x_5241_; 
lean_dec_ref(v_newArg_5228_);
lean_dec_ref(v_newFn_5227_);
v___x_5239_ = l_Lean_instInhabitedExpr;
v___x_5240_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1, &l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1);
v___x_5241_ = l_panic___redArg(v___x_5239_, v___x_5240_);
return v___x_5241_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___boxed(lean_object* v_e_5242_, lean_object* v_newFn_5243_, lean_object* v_newArg_5244_){
_start:
{
lean_object* v_res_5245_; 
v_res_5245_ = l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl(v_e_5242_, v_newFn_5243_, v_newArg_5244_);
lean_dec_ref(v_e_5242_);
return v_res_5245_;
}
}
static lean_object* _init_l_Lean_Expr_updateFVar_x21___closed__1(void){
_start:
{
lean_object* v___x_5247_; lean_object* v___x_5248_; lean_object* v___x_5249_; lean_object* v___x_5250_; lean_object* v___x_5251_; lean_object* v___x_5252_; 
v___x_5247_ = ((lean_object*)(l_Lean_Expr_fvarId_x21___closed__1));
v___x_5248_ = lean_unsigned_to_nat(20u);
v___x_5249_ = lean_unsigned_to_nat(1967u);
v___x_5250_ = ((lean_object*)(l_Lean_Expr_updateFVar_x21___closed__0));
v___x_5251_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5252_ = l_mkPanicMessageWithDecl(v___x_5251_, v___x_5250_, v___x_5249_, v___x_5248_, v___x_5247_);
return v___x_5252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFVar_x21(lean_object* v_e_5253_, lean_object* v_fvarIdNew_5254_){
_start:
{
if (lean_obj_tag(v_e_5253_) == 1)
{
lean_object* v_fvarId_5255_; uint8_t v___x_5256_; 
v_fvarId_5255_ = lean_ctor_get(v_e_5253_, 0);
v___x_5256_ = lean_name_eq(v_fvarId_5255_, v_fvarIdNew_5254_);
if (v___x_5256_ == 0)
{
lean_object* v___x_5257_; 
v___x_5257_ = l_Lean_Expr_fvar___override(v_fvarIdNew_5254_);
return v___x_5257_;
}
else
{
lean_dec(v_fvarIdNew_5254_);
lean_inc_ref(v_e_5253_);
return v_e_5253_;
}
}
else
{
lean_object* v___x_5258_; lean_object* v___x_5259_; lean_object* v___x_5260_; 
lean_dec(v_fvarIdNew_5254_);
v___x_5258_ = l_Lean_instInhabitedExpr;
v___x_5259_ = lean_obj_once(&l_Lean_Expr_updateFVar_x21___closed__1, &l_Lean_Expr_updateFVar_x21___closed__1_once, _init_l_Lean_Expr_updateFVar_x21___closed__1);
v___x_5260_ = l_panic___redArg(v___x_5258_, v___x_5259_);
return v___x_5260_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFVar_x21___boxed(lean_object* v_e_5261_, lean_object* v_fvarIdNew_5262_){
_start:
{
lean_object* v_res_5263_; 
v_res_5263_ = l_Lean_Expr_updateFVar_x21(v_e_5261_, v_fvarIdNew_5262_);
lean_dec_ref(v_e_5261_);
return v_res_5263_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1(void){
_start:
{
lean_object* v___x_5265_; lean_object* v___x_5266_; lean_object* v___x_5267_; lean_object* v___x_5268_; lean_object* v___x_5269_; lean_object* v___x_5270_; 
v___x_5265_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__1));
v___x_5266_ = lean_unsigned_to_nat(18u);
v___x_5267_ = lean_unsigned_to_nat(1972u);
v___x_5268_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__0));
v___x_5269_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5270_ = l_mkPanicMessageWithDecl(v___x_5269_, v___x_5268_, v___x_5267_, v___x_5266_, v___x_5265_);
return v___x_5270_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl(lean_object* v_e_5271_, lean_object* v_newLevels_5272_){
_start:
{
if (lean_obj_tag(v_e_5271_) == 4)
{
lean_object* v_declName_5273_; lean_object* v_us_5274_; uint8_t v___x_5275_; 
v_declName_5273_ = lean_ctor_get(v_e_5271_, 0);
v_us_5274_ = lean_ctor_get(v_e_5271_, 1);
v___x_5275_ = l_ptrEqList___redArg(v_us_5274_, v_newLevels_5272_);
if (v___x_5275_ == 0)
{
lean_object* v___x_5276_; 
lean_inc(v_declName_5273_);
lean_dec_ref_known(v_e_5271_, 2);
v___x_5276_ = l_Lean_Expr_const___override(v_declName_5273_, v_newLevels_5272_);
return v___x_5276_;
}
else
{
lean_dec(v_newLevels_5272_);
return v_e_5271_;
}
}
else
{
lean_object* v___x_5277_; lean_object* v___x_5278_; lean_object* v___x_5279_; 
lean_dec(v_newLevels_5272_);
lean_dec_ref(v_e_5271_);
v___x_5277_ = l_Lean_instInhabitedExpr;
v___x_5278_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1, &l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1);
v___x_5279_ = l_panic___redArg(v___x_5277_, v___x_5278_);
return v___x_5279_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5282_; lean_object* v___x_5283_; lean_object* v___x_5284_; lean_object* v___x_5285_; lean_object* v___x_5286_; lean_object* v___x_5287_; 
v___x_5282_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__1));
v___x_5283_ = lean_unsigned_to_nat(14u);
v___x_5284_ = lean_unsigned_to_nat(1983u);
v___x_5285_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__0));
v___x_5286_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5287_ = l_mkPanicMessageWithDecl(v___x_5286_, v___x_5285_, v___x_5284_, v___x_5283_, v___x_5282_);
return v___x_5287_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl(lean_object* v_e_5288_, lean_object* v_u_x27_5289_){
_start:
{
if (lean_obj_tag(v_e_5288_) == 3)
{
lean_object* v_u_5290_; size_t v___x_5291_; size_t v___x_5292_; uint8_t v___x_5293_; 
v_u_5290_ = lean_ctor_get(v_e_5288_, 0);
v___x_5291_ = lean_ptr_addr(v_u_5290_);
v___x_5292_ = lean_ptr_addr(v_u_x27_5289_);
v___x_5293_ = lean_usize_dec_eq(v___x_5291_, v___x_5292_);
if (v___x_5293_ == 0)
{
lean_object* v___x_5294_; 
v___x_5294_ = l_Lean_Expr_sort___override(v_u_x27_5289_);
return v___x_5294_;
}
else
{
lean_dec(v_u_x27_5289_);
lean_inc_ref(v_e_5288_);
return v_e_5288_;
}
}
else
{
lean_object* v___x_5295_; lean_object* v___x_5296_; lean_object* v___x_5297_; 
lean_dec(v_u_x27_5289_);
v___x_5295_ = l_Lean_instInhabitedExpr;
v___x_5296_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2);
v___x_5297_ = l_panic___redArg(v___x_5295_, v___x_5296_);
return v___x_5297_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___boxed(lean_object* v_e_5298_, lean_object* v_u_x27_5299_){
_start:
{
lean_object* v_res_5300_; 
v_res_5300_ = l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl(v_e_5298_, v_u_x27_5299_);
lean_dec_ref(v_e_5298_);
return v_res_5300_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5303_; lean_object* v___x_5304_; lean_object* v___x_5305_; lean_object* v___x_5306_; lean_object* v___x_5307_; lean_object* v___x_5308_; 
v___x_5303_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__1));
v___x_5304_ = lean_unsigned_to_nat(17u);
v___x_5305_ = lean_unsigned_to_nat(1994u);
v___x_5306_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__0));
v___x_5307_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5308_ = l_mkPanicMessageWithDecl(v___x_5307_, v___x_5306_, v___x_5305_, v___x_5304_, v___x_5303_);
return v___x_5308_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl(lean_object* v_e_5309_, lean_object* v_newExpr_5310_){
_start:
{
if (lean_obj_tag(v_e_5309_) == 10)
{
lean_object* v_data_5311_; lean_object* v_expr_5312_; size_t v___x_5313_; size_t v___x_5314_; uint8_t v___x_5315_; 
v_data_5311_ = lean_ctor_get(v_e_5309_, 0);
v_expr_5312_ = lean_ctor_get(v_e_5309_, 1);
v___x_5313_ = lean_ptr_addr(v_expr_5312_);
v___x_5314_ = lean_ptr_addr(v_newExpr_5310_);
v___x_5315_ = lean_usize_dec_eq(v___x_5313_, v___x_5314_);
if (v___x_5315_ == 0)
{
lean_object* v___x_5316_; 
lean_inc(v_data_5311_);
lean_dec_ref_known(v_e_5309_, 2);
v___x_5316_ = l_Lean_Expr_mdata___override(v_data_5311_, v_newExpr_5310_);
return v___x_5316_;
}
else
{
lean_dec_ref(v_newExpr_5310_);
return v_e_5309_;
}
}
else
{
lean_object* v___x_5317_; lean_object* v___x_5318_; lean_object* v___x_5319_; 
lean_dec_ref(v_newExpr_5310_);
lean_dec_ref(v_e_5309_);
v___x_5317_ = l_Lean_instInhabitedExpr;
v___x_5318_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2);
v___x_5319_ = l_panic___redArg(v___x_5317_, v___x_5318_);
return v___x_5319_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5322_; lean_object* v___x_5323_; lean_object* v___x_5324_; lean_object* v___x_5325_; lean_object* v___x_5326_; lean_object* v___x_5327_; 
v___x_5322_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__1));
v___x_5323_ = lean_unsigned_to_nat(18u);
v___x_5324_ = lean_unsigned_to_nat(2005u);
v___x_5325_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__0));
v___x_5326_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5327_ = l_mkPanicMessageWithDecl(v___x_5326_, v___x_5325_, v___x_5324_, v___x_5323_, v___x_5322_);
return v___x_5327_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl(lean_object* v_e_5328_, lean_object* v_newExpr_5329_){
_start:
{
if (lean_obj_tag(v_e_5328_) == 11)
{
lean_object* v_typeName_5330_; lean_object* v_idx_5331_; lean_object* v_struct_5332_; size_t v___x_5333_; size_t v___x_5334_; uint8_t v___x_5335_; 
v_typeName_5330_ = lean_ctor_get(v_e_5328_, 0);
v_idx_5331_ = lean_ctor_get(v_e_5328_, 1);
v_struct_5332_ = lean_ctor_get(v_e_5328_, 2);
v___x_5333_ = lean_ptr_addr(v_struct_5332_);
v___x_5334_ = lean_ptr_addr(v_newExpr_5329_);
v___x_5335_ = lean_usize_dec_eq(v___x_5333_, v___x_5334_);
if (v___x_5335_ == 0)
{
lean_object* v___x_5336_; 
lean_inc(v_idx_5331_);
lean_inc(v_typeName_5330_);
lean_dec_ref_known(v_e_5328_, 3);
v___x_5336_ = l_Lean_Expr_proj___override(v_typeName_5330_, v_idx_5331_, v_newExpr_5329_);
return v___x_5336_;
}
else
{
lean_dec_ref(v_newExpr_5329_);
return v_e_5328_;
}
}
else
{
lean_object* v___x_5337_; lean_object* v___x_5338_; lean_object* v___x_5339_; 
lean_dec_ref(v_newExpr_5329_);
lean_dec_ref(v_e_5328_);
v___x_5337_ = l_Lean_instInhabitedExpr;
v___x_5338_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2);
v___x_5339_ = l_panic___redArg(v___x_5337_, v___x_5338_);
return v___x_5339_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5342_; lean_object* v___x_5343_; lean_object* v___x_5344_; lean_object* v___x_5345_; lean_object* v___x_5346_; lean_object* v___x_5347_; 
v___x_5342_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1));
v___x_5343_ = lean_unsigned_to_nat(23u);
v___x_5344_ = lean_unsigned_to_nat(2020u);
v___x_5345_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__0));
v___x_5346_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5347_ = l_mkPanicMessageWithDecl(v___x_5346_, v___x_5345_, v___x_5344_, v___x_5343_, v___x_5342_);
return v___x_5347_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl(lean_object* v_e_5348_, uint8_t v_newBinfo_5349_, lean_object* v_newDomain_5350_, lean_object* v_newBody_5351_){
_start:
{
if (lean_obj_tag(v_e_5348_) == 7)
{
lean_object* v_binderName_5352_; lean_object* v_binderType_5353_; lean_object* v_body_5354_; uint8_t v_binderInfo_5355_; size_t v___x_5356_; size_t v___x_5357_; uint8_t v___x_5358_; 
v_binderName_5352_ = lean_ctor_get(v_e_5348_, 0);
v_binderType_5353_ = lean_ctor_get(v_e_5348_, 1);
v_body_5354_ = lean_ctor_get(v_e_5348_, 2);
v_binderInfo_5355_ = lean_ctor_get_uint8(v_e_5348_, sizeof(void*)*3 + 8);
v___x_5356_ = lean_ptr_addr(v_binderType_5353_);
v___x_5357_ = lean_ptr_addr(v_newDomain_5350_);
v___x_5358_ = lean_usize_dec_eq(v___x_5356_, v___x_5357_);
if (v___x_5358_ == 0)
{
lean_object* v___x_5359_; 
lean_inc(v_binderName_5352_);
lean_dec_ref_known(v_e_5348_, 3);
v___x_5359_ = l_Lean_Expr_forallE___override(v_binderName_5352_, v_newDomain_5350_, v_newBody_5351_, v_newBinfo_5349_);
return v___x_5359_;
}
else
{
size_t v___x_5360_; size_t v___x_5361_; uint8_t v___x_5362_; 
v___x_5360_ = lean_ptr_addr(v_body_5354_);
v___x_5361_ = lean_ptr_addr(v_newBody_5351_);
v___x_5362_ = lean_usize_dec_eq(v___x_5360_, v___x_5361_);
if (v___x_5362_ == 0)
{
lean_object* v___x_5363_; 
lean_inc(v_binderName_5352_);
lean_dec_ref_known(v_e_5348_, 3);
v___x_5363_ = l_Lean_Expr_forallE___override(v_binderName_5352_, v_newDomain_5350_, v_newBody_5351_, v_newBinfo_5349_);
return v___x_5363_;
}
else
{
uint8_t v___x_5364_; 
v___x_5364_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5355_, v_newBinfo_5349_);
if (v___x_5364_ == 0)
{
lean_object* v___x_5365_; 
lean_inc(v_binderName_5352_);
lean_dec_ref_known(v_e_5348_, 3);
v___x_5365_ = l_Lean_Expr_forallE___override(v_binderName_5352_, v_newDomain_5350_, v_newBody_5351_, v_newBinfo_5349_);
return v___x_5365_;
}
else
{
lean_dec_ref(v_newBody_5351_);
lean_dec_ref(v_newDomain_5350_);
return v_e_5348_;
}
}
}
}
else
{
lean_object* v___x_5366_; lean_object* v___x_5367_; lean_object* v___x_5368_; 
lean_dec_ref(v_newBody_5351_);
lean_dec_ref(v_newDomain_5350_);
lean_dec_ref(v_e_5348_);
v___x_5366_ = l_Lean_instInhabitedExpr;
v___x_5367_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2);
v___x_5368_ = l_panic___redArg(v___x_5366_, v___x_5367_);
return v___x_5368_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___boxed(lean_object* v_e_5369_, lean_object* v_newBinfo_5370_, lean_object* v_newDomain_5371_, lean_object* v_newBody_5372_){
_start:
{
uint8_t v_newBinfo_boxed_5373_; lean_object* v_res_5374_; 
v_newBinfo_boxed_5373_ = lean_unbox(v_newBinfo_5370_);
v_res_5374_ = l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl(v_e_5369_, v_newBinfo_boxed_5373_, v_newDomain_5371_, v_newBody_5372_);
return v_res_5374_;
}
}
static lean_object* _init_l_Lean_Expr_updateForallE_x21___closed__1(void){
_start:
{
lean_object* v___x_5376_; lean_object* v___x_5377_; lean_object* v___x_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; lean_object* v___x_5381_; 
v___x_5376_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1));
v___x_5377_ = lean_unsigned_to_nat(24u);
v___x_5378_ = lean_unsigned_to_nat(2031u);
v___x_5379_ = ((lean_object*)(l_Lean_Expr_updateForallE_x21___closed__0));
v___x_5380_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5381_ = l_mkPanicMessageWithDecl(v___x_5380_, v___x_5379_, v___x_5378_, v___x_5377_, v___x_5376_);
return v___x_5381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallE_x21(lean_object* v_e_5382_, lean_object* v_newDomain_5383_, lean_object* v_newBody_5384_){
_start:
{
if (lean_obj_tag(v_e_5382_) == 7)
{
lean_object* v_binderName_5385_; lean_object* v_binderType_5386_; lean_object* v_body_5387_; uint8_t v_binderInfo_5388_; size_t v___x_5389_; size_t v___x_5390_; uint8_t v___x_5391_; 
v_binderName_5385_ = lean_ctor_get(v_e_5382_, 0);
v_binderType_5386_ = lean_ctor_get(v_e_5382_, 1);
v_body_5387_ = lean_ctor_get(v_e_5382_, 2);
v_binderInfo_5388_ = lean_ctor_get_uint8(v_e_5382_, sizeof(void*)*3 + 8);
v___x_5389_ = lean_ptr_addr(v_binderType_5386_);
v___x_5390_ = lean_ptr_addr(v_newDomain_5383_);
v___x_5391_ = lean_usize_dec_eq(v___x_5389_, v___x_5390_);
if (v___x_5391_ == 0)
{
lean_object* v___x_5392_; 
lean_inc(v_binderName_5385_);
lean_dec_ref_known(v_e_5382_, 3);
v___x_5392_ = l_Lean_Expr_forallE___override(v_binderName_5385_, v_newDomain_5383_, v_newBody_5384_, v_binderInfo_5388_);
return v___x_5392_;
}
else
{
size_t v___x_5393_; size_t v___x_5394_; uint8_t v___x_5395_; 
v___x_5393_ = lean_ptr_addr(v_body_5387_);
v___x_5394_ = lean_ptr_addr(v_newBody_5384_);
v___x_5395_ = lean_usize_dec_eq(v___x_5393_, v___x_5394_);
if (v___x_5395_ == 0)
{
lean_object* v___x_5396_; 
lean_inc(v_binderName_5385_);
lean_dec_ref_known(v_e_5382_, 3);
v___x_5396_ = l_Lean_Expr_forallE___override(v_binderName_5385_, v_newDomain_5383_, v_newBody_5384_, v_binderInfo_5388_);
return v___x_5396_;
}
else
{
uint8_t v___x_5397_; 
v___x_5397_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5388_, v_binderInfo_5388_);
if (v___x_5397_ == 0)
{
lean_object* v___x_5398_; 
lean_inc(v_binderName_5385_);
lean_dec_ref_known(v_e_5382_, 3);
v___x_5398_ = l_Lean_Expr_forallE___override(v_binderName_5385_, v_newDomain_5383_, v_newBody_5384_, v_binderInfo_5388_);
return v___x_5398_;
}
else
{
lean_dec_ref(v_newBody_5384_);
lean_dec_ref(v_newDomain_5383_);
return v_e_5382_;
}
}
}
}
else
{
lean_object* v___x_5399_; lean_object* v___x_5400_; lean_object* v___x_5401_; 
lean_dec_ref(v_newBody_5384_);
lean_dec_ref(v_newDomain_5383_);
lean_dec_ref(v_e_5382_);
v___x_5399_ = l_Lean_instInhabitedExpr;
v___x_5400_ = lean_obj_once(&l_Lean_Expr_updateForallE_x21___closed__1, &l_Lean_Expr_updateForallE_x21___closed__1_once, _init_l_Lean_Expr_updateForallE_x21___closed__1);
v___x_5401_ = l_panic___redArg(v___x_5399_, v___x_5400_);
return v___x_5401_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5404_; lean_object* v___x_5405_; lean_object* v___x_5406_; lean_object* v___x_5407_; lean_object* v___x_5408_; lean_object* v___x_5409_; 
v___x_5404_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1));
v___x_5405_ = lean_unsigned_to_nat(19u);
v___x_5406_ = lean_unsigned_to_nat(2040u);
v___x_5407_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__0));
v___x_5408_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5409_ = l_mkPanicMessageWithDecl(v___x_5408_, v___x_5407_, v___x_5406_, v___x_5405_, v___x_5404_);
return v___x_5409_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl(lean_object* v_e_5410_, uint8_t v_newBinfo_5411_, lean_object* v_newDomain_5412_, lean_object* v_newBody_5413_){
_start:
{
if (lean_obj_tag(v_e_5410_) == 6)
{
lean_object* v_binderName_5414_; lean_object* v_binderType_5415_; lean_object* v_body_5416_; uint8_t v_binderInfo_5417_; size_t v___x_5418_; size_t v___x_5419_; uint8_t v___x_5420_; 
v_binderName_5414_ = lean_ctor_get(v_e_5410_, 0);
v_binderType_5415_ = lean_ctor_get(v_e_5410_, 1);
v_body_5416_ = lean_ctor_get(v_e_5410_, 2);
v_binderInfo_5417_ = lean_ctor_get_uint8(v_e_5410_, sizeof(void*)*3 + 8);
v___x_5418_ = lean_ptr_addr(v_binderType_5415_);
v___x_5419_ = lean_ptr_addr(v_newDomain_5412_);
v___x_5420_ = lean_usize_dec_eq(v___x_5418_, v___x_5419_);
if (v___x_5420_ == 0)
{
lean_object* v___x_5421_; 
lean_inc(v_binderName_5414_);
lean_dec_ref_known(v_e_5410_, 3);
v___x_5421_ = l_Lean_Expr_lam___override(v_binderName_5414_, v_newDomain_5412_, v_newBody_5413_, v_newBinfo_5411_);
return v___x_5421_;
}
else
{
size_t v___x_5422_; size_t v___x_5423_; uint8_t v___x_5424_; 
v___x_5422_ = lean_ptr_addr(v_body_5416_);
v___x_5423_ = lean_ptr_addr(v_newBody_5413_);
v___x_5424_ = lean_usize_dec_eq(v___x_5422_, v___x_5423_);
if (v___x_5424_ == 0)
{
lean_object* v___x_5425_; 
lean_inc(v_binderName_5414_);
lean_dec_ref_known(v_e_5410_, 3);
v___x_5425_ = l_Lean_Expr_lam___override(v_binderName_5414_, v_newDomain_5412_, v_newBody_5413_, v_newBinfo_5411_);
return v___x_5425_;
}
else
{
uint8_t v___x_5426_; 
v___x_5426_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5417_, v_newBinfo_5411_);
if (v___x_5426_ == 0)
{
lean_object* v___x_5427_; 
lean_inc(v_binderName_5414_);
lean_dec_ref_known(v_e_5410_, 3);
v___x_5427_ = l_Lean_Expr_lam___override(v_binderName_5414_, v_newDomain_5412_, v_newBody_5413_, v_newBinfo_5411_);
return v___x_5427_;
}
else
{
lean_dec_ref(v_newBody_5413_);
lean_dec_ref(v_newDomain_5412_);
return v_e_5410_;
}
}
}
}
else
{
lean_object* v___x_5428_; lean_object* v___x_5429_; lean_object* v___x_5430_; 
lean_dec_ref(v_newBody_5413_);
lean_dec_ref(v_newDomain_5412_);
lean_dec_ref(v_e_5410_);
v___x_5428_ = l_Lean_instInhabitedExpr;
v___x_5429_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2);
v___x_5430_ = l_panic___redArg(v___x_5428_, v___x_5429_);
return v___x_5430_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___boxed(lean_object* v_e_5431_, lean_object* v_newBinfo_5432_, lean_object* v_newDomain_5433_, lean_object* v_newBody_5434_){
_start:
{
uint8_t v_newBinfo_boxed_5435_; lean_object* v_res_5436_; 
v_newBinfo_boxed_5435_ = lean_unbox(v_newBinfo_5432_);
v_res_5436_ = l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl(v_e_5431_, v_newBinfo_boxed_5435_, v_newDomain_5433_, v_newBody_5434_);
return v_res_5436_;
}
}
static lean_object* _init_l_Lean_Expr_updateLambdaE_x21___closed__1(void){
_start:
{
lean_object* v___x_5438_; lean_object* v___x_5439_; lean_object* v___x_5440_; lean_object* v___x_5441_; lean_object* v___x_5442_; lean_object* v___x_5443_; 
v___x_5438_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1));
v___x_5439_ = lean_unsigned_to_nat(20u);
v___x_5440_ = lean_unsigned_to_nat(2051u);
v___x_5441_ = ((lean_object*)(l_Lean_Expr_updateLambdaE_x21___closed__0));
v___x_5442_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5443_ = l_mkPanicMessageWithDecl(v___x_5442_, v___x_5441_, v___x_5440_, v___x_5439_, v___x_5438_);
return v___x_5443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLambdaE_x21(lean_object* v_e_5444_, lean_object* v_newDomain_5445_, lean_object* v_newBody_5446_){
_start:
{
if (lean_obj_tag(v_e_5444_) == 6)
{
lean_object* v_binderName_5447_; lean_object* v_binderType_5448_; lean_object* v_body_5449_; uint8_t v_binderInfo_5450_; size_t v___x_5451_; size_t v___x_5452_; uint8_t v___x_5453_; 
v_binderName_5447_ = lean_ctor_get(v_e_5444_, 0);
v_binderType_5448_ = lean_ctor_get(v_e_5444_, 1);
v_body_5449_ = lean_ctor_get(v_e_5444_, 2);
v_binderInfo_5450_ = lean_ctor_get_uint8(v_e_5444_, sizeof(void*)*3 + 8);
v___x_5451_ = lean_ptr_addr(v_binderType_5448_);
v___x_5452_ = lean_ptr_addr(v_newDomain_5445_);
v___x_5453_ = lean_usize_dec_eq(v___x_5451_, v___x_5452_);
if (v___x_5453_ == 0)
{
lean_object* v___x_5454_; 
lean_inc(v_binderName_5447_);
lean_dec_ref_known(v_e_5444_, 3);
v___x_5454_ = l_Lean_Expr_lam___override(v_binderName_5447_, v_newDomain_5445_, v_newBody_5446_, v_binderInfo_5450_);
return v___x_5454_;
}
else
{
size_t v___x_5455_; size_t v___x_5456_; uint8_t v___x_5457_; 
v___x_5455_ = lean_ptr_addr(v_body_5449_);
v___x_5456_ = lean_ptr_addr(v_newBody_5446_);
v___x_5457_ = lean_usize_dec_eq(v___x_5455_, v___x_5456_);
if (v___x_5457_ == 0)
{
lean_object* v___x_5458_; 
lean_inc(v_binderName_5447_);
lean_dec_ref_known(v_e_5444_, 3);
v___x_5458_ = l_Lean_Expr_lam___override(v_binderName_5447_, v_newDomain_5445_, v_newBody_5446_, v_binderInfo_5450_);
return v___x_5458_;
}
else
{
uint8_t v___x_5459_; 
v___x_5459_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5450_, v_binderInfo_5450_);
if (v___x_5459_ == 0)
{
lean_object* v___x_5460_; 
lean_inc(v_binderName_5447_);
lean_dec_ref_known(v_e_5444_, 3);
v___x_5460_ = l_Lean_Expr_lam___override(v_binderName_5447_, v_newDomain_5445_, v_newBody_5446_, v_binderInfo_5450_);
return v___x_5460_;
}
else
{
lean_dec_ref(v_newBody_5446_);
lean_dec_ref(v_newDomain_5445_);
return v_e_5444_;
}
}
}
}
else
{
lean_object* v___x_5461_; lean_object* v___x_5462_; lean_object* v___x_5463_; 
lean_dec_ref(v_newBody_5446_);
lean_dec_ref(v_newDomain_5445_);
lean_dec_ref(v_e_5444_);
v___x_5461_ = l_Lean_instInhabitedExpr;
v___x_5462_ = lean_obj_once(&l_Lean_Expr_updateLambdaE_x21___closed__1, &l_Lean_Expr_updateLambdaE_x21___closed__1_once, _init_l_Lean_Expr_updateLambdaE_x21___closed__1);
v___x_5463_ = l_panic___redArg(v___x_5461_, v___x_5462_);
return v___x_5463_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1(void){
_start:
{
lean_object* v___x_5465_; lean_object* v___x_5466_; lean_object* v___x_5467_; lean_object* v___x_5468_; lean_object* v___x_5469_; lean_object* v___x_5470_; 
v___x_5465_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_5466_ = lean_unsigned_to_nat(22u);
v___x_5467_ = lean_unsigned_to_nat(2060u);
v___x_5468_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__0));
v___x_5469_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5470_ = l_mkPanicMessageWithDecl(v___x_5469_, v___x_5468_, v___x_5467_, v___x_5466_, v___x_5465_);
return v___x_5470_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl(lean_object* v_e_5471_, lean_object* v_newType_5472_, lean_object* v_newVal_5473_, lean_object* v_newBody_5474_, uint8_t v_newNondep_5475_){
_start:
{
if (lean_obj_tag(v_e_5471_) == 8)
{
lean_object* v_declName_5476_; lean_object* v_type_5477_; lean_object* v_value_5478_; lean_object* v_body_5479_; uint8_t v_nondep_5480_; size_t v___x_5481_; size_t v___x_5482_; uint8_t v___x_5483_; 
v_declName_5476_ = lean_ctor_get(v_e_5471_, 0);
v_type_5477_ = lean_ctor_get(v_e_5471_, 1);
v_value_5478_ = lean_ctor_get(v_e_5471_, 2);
v_body_5479_ = lean_ctor_get(v_e_5471_, 3);
v_nondep_5480_ = lean_ctor_get_uint8(v_e_5471_, sizeof(void*)*4 + 8);
v___x_5481_ = lean_ptr_addr(v_type_5477_);
v___x_5482_ = lean_ptr_addr(v_newType_5472_);
v___x_5483_ = lean_usize_dec_eq(v___x_5481_, v___x_5482_);
if (v___x_5483_ == 0)
{
lean_object* v___x_5484_; 
lean_inc(v_declName_5476_);
lean_dec_ref_known(v_e_5471_, 4);
v___x_5484_ = l_Lean_Expr_letE___override(v_declName_5476_, v_newType_5472_, v_newVal_5473_, v_newBody_5474_, v_newNondep_5475_);
return v___x_5484_;
}
else
{
size_t v___x_5485_; size_t v___x_5486_; uint8_t v___x_5487_; 
v___x_5485_ = lean_ptr_addr(v_value_5478_);
v___x_5486_ = lean_ptr_addr(v_newVal_5473_);
v___x_5487_ = lean_usize_dec_eq(v___x_5485_, v___x_5486_);
if (v___x_5487_ == 0)
{
lean_object* v___x_5488_; 
lean_inc(v_declName_5476_);
lean_dec_ref_known(v_e_5471_, 4);
v___x_5488_ = l_Lean_Expr_letE___override(v_declName_5476_, v_newType_5472_, v_newVal_5473_, v_newBody_5474_, v_newNondep_5475_);
return v___x_5488_;
}
else
{
size_t v___x_5489_; size_t v___x_5490_; uint8_t v___x_5491_; 
v___x_5489_ = lean_ptr_addr(v_body_5479_);
v___x_5490_ = lean_ptr_addr(v_newBody_5474_);
v___x_5491_ = lean_usize_dec_eq(v___x_5489_, v___x_5490_);
if (v___x_5491_ == 0)
{
lean_object* v___x_5492_; 
lean_inc(v_declName_5476_);
lean_dec_ref_known(v_e_5471_, 4);
v___x_5492_ = l_Lean_Expr_letE___override(v_declName_5476_, v_newType_5472_, v_newVal_5473_, v_newBody_5474_, v_newNondep_5475_);
return v___x_5492_;
}
else
{
if (v_newNondep_5475_ == 0)
{
if (v_nondep_5480_ == 0)
{
lean_dec_ref(v_newBody_5474_);
lean_dec_ref(v_newVal_5473_);
lean_dec_ref(v_newType_5472_);
return v_e_5471_;
}
else
{
lean_object* v___x_5493_; 
lean_inc(v_declName_5476_);
lean_dec_ref_known(v_e_5471_, 4);
v___x_5493_ = l_Lean_Expr_letE___override(v_declName_5476_, v_newType_5472_, v_newVal_5473_, v_newBody_5474_, v_newNondep_5475_);
return v___x_5493_;
}
}
else
{
if (v_nondep_5480_ == 0)
{
lean_object* v___x_5494_; 
lean_inc(v_declName_5476_);
lean_dec_ref_known(v_e_5471_, 4);
v___x_5494_ = l_Lean_Expr_letE___override(v_declName_5476_, v_newType_5472_, v_newVal_5473_, v_newBody_5474_, v_newNondep_5475_);
return v___x_5494_;
}
else
{
lean_dec_ref(v_newBody_5474_);
lean_dec_ref(v_newVal_5473_);
lean_dec_ref(v_newType_5472_);
return v_e_5471_;
}
}
}
}
}
}
else
{
lean_object* v___x_5495_; lean_object* v___x_5496_; lean_object* v___x_5497_; 
lean_dec_ref(v_newBody_5474_);
lean_dec_ref(v_newVal_5473_);
lean_dec_ref(v_newType_5472_);
lean_dec_ref(v_e_5471_);
v___x_5495_ = l_Lean_instInhabitedExpr;
v___x_5496_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1, &l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1);
v___x_5497_ = l_panic___redArg(v___x_5495_, v___x_5496_);
return v___x_5497_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___boxed(lean_object* v_e_5498_, lean_object* v_newType_5499_, lean_object* v_newVal_5500_, lean_object* v_newBody_5501_, lean_object* v_newNondep_5502_){
_start:
{
uint8_t v_newNondep_boxed_5503_; lean_object* v_res_5504_; 
v_newNondep_boxed_5503_ = lean_unbox(v_newNondep_5502_);
v_res_5504_ = l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl(v_e_5498_, v_newType_5499_, v_newVal_5500_, v_newBody_5501_, v_newNondep_boxed_5503_);
return v_res_5504_;
}
}
static lean_object* _init_l_Lean_Expr_updateLetE_x21___closed__1(void){
_start:
{
lean_object* v___x_5506_; lean_object* v___x_5507_; lean_object* v___x_5508_; lean_object* v___x_5509_; lean_object* v___x_5510_; lean_object* v___x_5511_; 
v___x_5506_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_5507_ = lean_unsigned_to_nat(27u);
v___x_5508_ = lean_unsigned_to_nat(2073u);
v___x_5509_ = ((lean_object*)(l_Lean_Expr_updateLetE_x21___closed__0));
v___x_5510_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5511_ = l_mkPanicMessageWithDecl(v___x_5510_, v___x_5509_, v___x_5508_, v___x_5507_, v___x_5506_);
return v___x_5511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLetE_x21(lean_object* v_e_5512_, lean_object* v_newType_5513_, lean_object* v_newVal_5514_, lean_object* v_newBody_5515_){
_start:
{
if (lean_obj_tag(v_e_5512_) == 8)
{
lean_object* v_declName_5516_; lean_object* v_type_5517_; lean_object* v_value_5518_; lean_object* v_body_5519_; uint8_t v_nondep_5520_; size_t v___x_5521_; size_t v___x_5522_; uint8_t v___x_5523_; 
v_declName_5516_ = lean_ctor_get(v_e_5512_, 0);
v_type_5517_ = lean_ctor_get(v_e_5512_, 1);
v_value_5518_ = lean_ctor_get(v_e_5512_, 2);
v_body_5519_ = lean_ctor_get(v_e_5512_, 3);
v_nondep_5520_ = lean_ctor_get_uint8(v_e_5512_, sizeof(void*)*4 + 8);
v___x_5521_ = lean_ptr_addr(v_type_5517_);
v___x_5522_ = lean_ptr_addr(v_newType_5513_);
v___x_5523_ = lean_usize_dec_eq(v___x_5521_, v___x_5522_);
if (v___x_5523_ == 0)
{
lean_object* v___x_5524_; 
lean_inc(v_declName_5516_);
lean_dec_ref_known(v_e_5512_, 4);
v___x_5524_ = l_Lean_Expr_letE___override(v_declName_5516_, v_newType_5513_, v_newVal_5514_, v_newBody_5515_, v_nondep_5520_);
return v___x_5524_;
}
else
{
size_t v___x_5525_; size_t v___x_5526_; uint8_t v___x_5527_; 
v___x_5525_ = lean_ptr_addr(v_value_5518_);
v___x_5526_ = lean_ptr_addr(v_newVal_5514_);
v___x_5527_ = lean_usize_dec_eq(v___x_5525_, v___x_5526_);
if (v___x_5527_ == 0)
{
lean_object* v___x_5528_; 
lean_inc(v_declName_5516_);
lean_dec_ref_known(v_e_5512_, 4);
v___x_5528_ = l_Lean_Expr_letE___override(v_declName_5516_, v_newType_5513_, v_newVal_5514_, v_newBody_5515_, v_nondep_5520_);
return v___x_5528_;
}
else
{
size_t v___x_5529_; size_t v___x_5530_; uint8_t v___x_5531_; 
v___x_5529_ = lean_ptr_addr(v_body_5519_);
v___x_5530_ = lean_ptr_addr(v_newBody_5515_);
v___x_5531_ = lean_usize_dec_eq(v___x_5529_, v___x_5530_);
if (v___x_5531_ == 0)
{
lean_object* v___x_5532_; 
lean_inc(v_declName_5516_);
lean_dec_ref_known(v_e_5512_, 4);
v___x_5532_ = l_Lean_Expr_letE___override(v_declName_5516_, v_newType_5513_, v_newVal_5514_, v_newBody_5515_, v_nondep_5520_);
return v___x_5532_;
}
else
{
lean_dec_ref(v_newBody_5515_);
lean_dec_ref(v_newVal_5514_);
lean_dec_ref(v_newType_5513_);
return v_e_5512_;
}
}
}
}
else
{
lean_object* v___x_5533_; lean_object* v___x_5534_; lean_object* v___x_5535_; 
lean_dec_ref(v_newBody_5515_);
lean_dec_ref(v_newVal_5514_);
lean_dec_ref(v_newType_5513_);
lean_dec_ref(v_e_5512_);
v___x_5533_ = l_Lean_instInhabitedExpr;
v___x_5534_ = lean_obj_once(&l_Lean_Expr_updateLetE_x21___closed__1, &l_Lean_Expr_updateLetE_x21___closed__1_once, _init_l_Lean_Expr_updateLetE_x21___closed__1);
v___x_5535_ = l_panic___redArg(v___x_5533_, v___x_5534_);
return v___x_5535_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFn(lean_object* v_x_5536_, lean_object* v_x_5537_){
_start:
{
if (lean_obj_tag(v_x_5536_) == 5)
{
lean_object* v_fn_5538_; lean_object* v_arg_5539_; lean_object* v___x_5540_; size_t v___x_5541_; size_t v___x_5542_; uint8_t v___x_5543_; 
v_fn_5538_ = lean_ctor_get(v_x_5536_, 0);
v_arg_5539_ = lean_ctor_get(v_x_5536_, 1);
lean_inc_ref(v_fn_5538_);
v___x_5540_ = l_Lean_Expr_updateFn(v_fn_5538_, v_x_5537_);
v___x_5541_ = lean_ptr_addr(v_fn_5538_);
v___x_5542_ = lean_ptr_addr(v___x_5540_);
v___x_5543_ = lean_usize_dec_eq(v___x_5541_, v___x_5542_);
if (v___x_5543_ == 0)
{
lean_object* v___x_5544_; 
lean_inc_ref(v_arg_5539_);
lean_dec_ref_known(v_x_5536_, 2);
v___x_5544_ = l_Lean_Expr_app___override(v___x_5540_, v_arg_5539_);
return v___x_5544_;
}
else
{
size_t v___x_5545_; size_t v___x_5546_; uint8_t v___x_5547_; 
v___x_5545_ = lean_ptr_addr(v_arg_5539_);
v___x_5546_ = lean_ptr_addr(v_arg_5539_);
v___x_5547_ = lean_usize_dec_eq(v___x_5545_, v___x_5546_);
if (v___x_5547_ == 0)
{
lean_object* v___x_5548_; 
lean_inc_ref(v_arg_5539_);
lean_dec_ref_known(v_x_5536_, 2);
v___x_5548_ = l_Lean_Expr_app___override(v___x_5540_, v_arg_5539_);
return v___x_5548_;
}
else
{
lean_dec_ref(v___x_5540_);
return v_x_5536_;
}
}
}
else
{
lean_dec_ref(v_x_5536_);
lean_inc_ref(v_x_5537_);
return v_x_5537_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFn___boxed(lean_object* v_x_5549_, lean_object* v_x_5550_){
_start:
{
lean_object* v_res_5551_; 
v_res_5551_ = l_Lean_Expr_updateFn(v_x_5549_, v_x_5550_);
lean_dec_ref(v_x_5550_);
return v_res_5551_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(lean_object* v_newFn_5552_, lean_object* v_newArgs_5553_, lean_object* v_a_5554_, lean_object* v_a_5555_){
_start:
{
lean_object* v_i_5557_; 
if (lean_obj_tag(v_a_5554_) == 5)
{
lean_object* v_fn_5560_; lean_object* v_arg_5561_; lean_object* v_zero_5562_; uint8_t v_isZero_5563_; 
v_fn_5560_ = lean_ctor_get(v_a_5554_, 0);
v_arg_5561_ = lean_ctor_get(v_a_5554_, 1);
v_zero_5562_ = lean_unsigned_to_nat(0u);
v_isZero_5563_ = lean_nat_dec_eq(v_a_5555_, v_zero_5562_);
if (v_isZero_5563_ == 0)
{
lean_object* v___x_5564_; lean_object* v_one_5565_; lean_object* v_n_5566_; lean_object* v___x_5567_; lean_object* v___x_5568_; size_t v___x_5569_; size_t v___x_5570_; uint8_t v___x_5571_; 
v___x_5564_ = l_Lean_instInhabitedExpr;
v_one_5565_ = lean_unsigned_to_nat(1u);
v_n_5566_ = lean_nat_sub(v_a_5555_, v_one_5565_);
v___x_5567_ = l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(v_newFn_5552_, v_newArgs_5553_, v_fn_5560_, v_n_5566_);
v___x_5568_ = lean_array_get_borrowed(v___x_5564_, v_newArgs_5553_, v_n_5566_);
lean_dec(v_n_5566_);
v___x_5569_ = lean_ptr_addr(v_fn_5560_);
v___x_5570_ = lean_ptr_addr(v___x_5567_);
v___x_5571_ = lean_usize_dec_eq(v___x_5569_, v___x_5570_);
if (v___x_5571_ == 0)
{
lean_object* v___x_5572_; 
lean_inc(v___x_5568_);
v___x_5572_ = l_Lean_Expr_app___override(v___x_5567_, v___x_5568_);
return v___x_5572_;
}
else
{
size_t v___x_5573_; size_t v___x_5574_; uint8_t v___x_5575_; 
v___x_5573_ = lean_ptr_addr(v_arg_5561_);
v___x_5574_ = lean_ptr_addr(v___x_5568_);
v___x_5575_ = lean_usize_dec_eq(v___x_5573_, v___x_5574_);
if (v___x_5575_ == 0)
{
lean_object* v___x_5576_; 
lean_inc(v___x_5568_);
v___x_5576_ = l_Lean_Expr_app___override(v___x_5567_, v___x_5568_);
return v___x_5576_;
}
else
{
lean_dec_ref(v___x_5567_);
lean_inc_ref(v_a_5554_);
return v_a_5554_;
}
}
}
else
{
v_i_5557_ = v_a_5555_;
goto v___jp_5556_;
}
}
else
{
v_i_5557_ = v_a_5555_;
goto v___jp_5556_;
}
v___jp_5556_:
{
lean_object* v___x_5558_; lean_object* v___x_5559_; 
v___x_5558_ = lean_unsigned_to_nat(0u);
v___x_5559_ = l___private_Lean_Expr_0__Lean_mkAppRangeAux(v_i_5557_, v_newArgs_5553_, v___x_5558_, v_newFn_5552_);
return v___x_5559_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateAppN_go___boxed(lean_object* v_newFn_5577_, lean_object* v_newArgs_5578_, lean_object* v_a_5579_, lean_object* v_a_5580_){
_start:
{
lean_object* v_res_5581_; 
v_res_5581_ = l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(v_newFn_5577_, v_newArgs_5578_, v_a_5579_, v_a_5580_);
lean_dec(v_a_5580_);
lean_dec_ref(v_a_5579_);
lean_dec_ref(v_newArgs_5578_);
return v_res_5581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppN(lean_object* v_e_5582_, lean_object* v_newFn_5583_, lean_object* v_newArgs_5584_){
_start:
{
lean_object* v___x_5585_; lean_object* v___x_5586_; 
v___x_5585_ = lean_array_get_size(v_newArgs_5584_);
v___x_5586_ = l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(v_newFn_5583_, v_newArgs_5584_, v_e_5582_, v___x_5585_);
return v___x_5586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppN___boxed(lean_object* v_e_5587_, lean_object* v_newFn_5588_, lean_object* v_newArgs_5589_){
_start:
{
lean_object* v_res_5590_; 
v_res_5590_ = l_Lean_Expr_updateAppN(v_e_5587_, v_newFn_5588_, v_newArgs_5589_);
lean_dec_ref(v_newArgs_5589_);
lean_dec_ref(v_e_5587_);
return v_res_5590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__0(lean_object* v_e_5591_, lean_object* v_toPure_5592_, lean_object* v_____x_5593_){
_start:
{
lean_object* v_fst_5594_; lean_object* v_snd_5595_; lean_object* v___x_5596_; lean_object* v___x_5597_; 
v_fst_5594_ = lean_ctor_get(v_____x_5593_, 0);
lean_inc(v_fst_5594_);
v_snd_5595_ = lean_ctor_get(v_____x_5593_, 1);
lean_inc(v_snd_5595_);
lean_dec_ref(v_____x_5593_);
v___x_5596_ = l_Lean_Expr_updateAppN(v_e_5591_, v_fst_5594_, v_snd_5595_);
lean_dec(v_snd_5595_);
v___x_5597_ = lean_apply_2(v_toPure_5592_, lean_box(0), v___x_5596_);
return v___x_5597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__0___boxed(lean_object* v_e_5598_, lean_object* v_toPure_5599_, lean_object* v_____x_5600_){
_start:
{
lean_object* v_res_5601_; 
v_res_5601_ = l_Lean_Expr_mapAppN___redArg___lam__0(v_e_5598_, v_toPure_5599_, v_____x_5600_);
lean_dec_ref(v_e_5598_);
return v_res_5601_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__1(lean_object* v_k_5602_, lean_object* v_toBind_5603_, lean_object* v___f_5604_, lean_object* v_f_5605_, lean_object* v_args_5606_){
_start:
{
lean_object* v___x_5607_; lean_object* v___x_5608_; 
v___x_5607_ = lean_apply_2(v_k_5602_, v_f_5605_, v_args_5606_);
v___x_5608_ = lean_apply_4(v_toBind_5603_, lean_box(0), lean_box(0), v___x_5607_, v___f_5604_);
return v___x_5608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg(lean_object* v_inst_5609_, lean_object* v_e_5610_, lean_object* v_k_5611_){
_start:
{
lean_object* v_toApplicative_5612_; lean_object* v_toBind_5613_; lean_object* v_toPure_5614_; lean_object* v___f_5615_; lean_object* v___f_5616_; lean_object* v_dummy_5617_; lean_object* v_nargs_5618_; lean_object* v___x_5619_; lean_object* v___x_5620_; lean_object* v___x_5621_; lean_object* v___x_5622_; 
v_toApplicative_5612_ = lean_ctor_get(v_inst_5609_, 0);
lean_inc_ref(v_toApplicative_5612_);
v_toBind_5613_ = lean_ctor_get(v_inst_5609_, 1);
lean_inc(v_toBind_5613_);
lean_dec_ref(v_inst_5609_);
v_toPure_5614_ = lean_ctor_get(v_toApplicative_5612_, 1);
lean_inc(v_toPure_5614_);
lean_dec_ref(v_toApplicative_5612_);
lean_inc_ref(v_e_5610_);
v___f_5615_ = lean_alloc_closure((void*)(l_Lean_Expr_mapAppN___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_5615_, 0, v_e_5610_);
lean_closure_set(v___f_5615_, 1, v_toPure_5614_);
v___f_5616_ = lean_alloc_closure((void*)(l_Lean_Expr_mapAppN___redArg___lam__1), 5, 3);
lean_closure_set(v___f_5616_, 0, v_k_5611_);
lean_closure_set(v___f_5616_, 1, v_toBind_5613_);
lean_closure_set(v___f_5616_, 2, v___f_5615_);
v_dummy_5617_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_5618_ = l_Lean_Expr_getAppNumArgs(v_e_5610_);
lean_inc(v_nargs_5618_);
v___x_5619_ = lean_mk_array(v_nargs_5618_, v_dummy_5617_);
v___x_5620_ = lean_unsigned_to_nat(1u);
v___x_5621_ = lean_nat_sub(v_nargs_5618_, v___x_5620_);
lean_dec(v_nargs_5618_);
v___x_5622_ = l_Lean_Expr_withAppAux___redArg(v___f_5616_, v_e_5610_, v___x_5619_, v___x_5621_);
return v___x_5622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN(lean_object* v_m_5623_, lean_object* v_inst_5624_, lean_object* v_e_5625_, lean_object* v_k_5626_){
_start:
{
lean_object* v_toApplicative_5627_; lean_object* v_toBind_5628_; lean_object* v_toPure_5629_; lean_object* v___f_5630_; lean_object* v___f_5631_; lean_object* v_dummy_5632_; lean_object* v_nargs_5633_; lean_object* v___x_5634_; lean_object* v___x_5635_; lean_object* v___x_5636_; lean_object* v___x_5637_; 
v_toApplicative_5627_ = lean_ctor_get(v_inst_5624_, 0);
lean_inc_ref(v_toApplicative_5627_);
v_toBind_5628_ = lean_ctor_get(v_inst_5624_, 1);
lean_inc(v_toBind_5628_);
lean_dec_ref(v_inst_5624_);
v_toPure_5629_ = lean_ctor_get(v_toApplicative_5627_, 1);
lean_inc(v_toPure_5629_);
lean_dec_ref(v_toApplicative_5627_);
lean_inc_ref(v_e_5625_);
v___f_5630_ = lean_alloc_closure((void*)(l_Lean_Expr_mapAppN___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_5630_, 0, v_e_5625_);
lean_closure_set(v___f_5630_, 1, v_toPure_5629_);
v___f_5631_ = lean_alloc_closure((void*)(l_Lean_Expr_mapAppN___redArg___lam__1), 5, 3);
lean_closure_set(v___f_5631_, 0, v_k_5626_);
lean_closure_set(v___f_5631_, 1, v_toBind_5628_);
lean_closure_set(v___f_5631_, 2, v___f_5630_);
v_dummy_5632_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_5633_ = l_Lean_Expr_getAppNumArgs(v_e_5625_);
lean_inc(v_nargs_5633_);
v___x_5634_ = lean_mk_array(v_nargs_5633_, v_dummy_5632_);
v___x_5635_ = lean_unsigned_to_nat(1u);
v___x_5636_ = lean_nat_sub(v_nargs_5633_, v___x_5635_);
lean_dec(v_nargs_5633_);
v___x_5637_ = l_Lean_Expr_withAppAux___redArg(v___f_5631_, v_e_5625_, v___x_5634_, v___x_5636_);
return v___x_5637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eta(lean_object* v_e_5638_){
_start:
{
if (lean_obj_tag(v_e_5638_) == 6)
{
lean_object* v_binderName_5639_; lean_object* v_binderType_5640_; lean_object* v_body_5641_; uint8_t v_binderInfo_5642_; lean_object* v_b_x27_5643_; 
v_binderName_5639_ = lean_ctor_get(v_e_5638_, 0);
v_binderType_5640_ = lean_ctor_get(v_e_5638_, 1);
v_body_5641_ = lean_ctor_get(v_e_5638_, 2);
v_binderInfo_5642_ = lean_ctor_get_uint8(v_e_5638_, sizeof(void*)*3 + 8);
lean_inc_ref(v_body_5641_);
v_b_x27_5643_ = l_Lean_Expr_eta(v_body_5641_);
if (lean_obj_tag(v_b_x27_5643_) == 5)
{
lean_object* v_arg_5655_; 
v_arg_5655_ = lean_ctor_get(v_b_x27_5643_, 1);
if (lean_obj_tag(v_arg_5655_) == 0)
{
lean_object* v_fn_5656_; lean_object* v_deBruijnIndex_5657_; lean_object* v___x_5658_; uint8_t v___x_5659_; 
v_fn_5656_ = lean_ctor_get(v_b_x27_5643_, 0);
v_deBruijnIndex_5657_ = lean_ctor_get(v_arg_5655_, 0);
v___x_5658_ = lean_unsigned_to_nat(0u);
v___x_5659_ = lean_nat_dec_eq(v_deBruijnIndex_5657_, v___x_5658_);
if (v___x_5659_ == 0)
{
goto v___jp_5644_;
}
else
{
uint8_t v___x_5660_; 
v___x_5660_ = lean_expr_has_loose_bvar(v_fn_5656_, v___x_5658_);
if (v___x_5660_ == 0)
{
lean_object* v___x_5661_; lean_object* v___x_5662_; 
lean_inc_ref(v_fn_5656_);
lean_dec_ref_known(v_b_x27_5643_, 2);
lean_dec_ref_known(v_e_5638_, 3);
v___x_5661_ = lean_unsigned_to_nat(1u);
v___x_5662_ = lean_expr_lower_loose_bvars(v_fn_5656_, v___x_5661_, v___x_5661_);
lean_dec_ref(v_fn_5656_);
return v___x_5662_;
}
else
{
size_t v___x_5663_; size_t v___x_5664_; uint8_t v___x_5665_; 
v___x_5663_ = lean_ptr_addr(v_binderType_5640_);
v___x_5664_ = lean_ptr_addr(v_binderType_5640_);
v___x_5665_ = lean_usize_dec_eq(v___x_5663_, v___x_5664_);
if (v___x_5665_ == 0)
{
lean_object* v___x_5666_; 
lean_inc_ref(v_binderType_5640_);
lean_inc(v_binderName_5639_);
lean_dec_ref_known(v_e_5638_, 3);
v___x_5666_ = l_Lean_Expr_lam___override(v_binderName_5639_, v_binderType_5640_, v_b_x27_5643_, v_binderInfo_5642_);
return v___x_5666_;
}
else
{
size_t v___x_5667_; size_t v___x_5668_; uint8_t v___x_5669_; 
v___x_5667_ = lean_ptr_addr(v_body_5641_);
v___x_5668_ = lean_ptr_addr(v_b_x27_5643_);
v___x_5669_ = lean_usize_dec_eq(v___x_5667_, v___x_5668_);
if (v___x_5669_ == 0)
{
lean_object* v___x_5670_; 
lean_inc_ref(v_binderType_5640_);
lean_inc(v_binderName_5639_);
lean_dec_ref_known(v_e_5638_, 3);
v___x_5670_ = l_Lean_Expr_lam___override(v_binderName_5639_, v_binderType_5640_, v_b_x27_5643_, v_binderInfo_5642_);
return v___x_5670_;
}
else
{
uint8_t v___x_5671_; 
v___x_5671_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5642_, v_binderInfo_5642_);
if (v___x_5671_ == 0)
{
lean_object* v___x_5672_; 
lean_inc_ref(v_binderType_5640_);
lean_inc(v_binderName_5639_);
lean_dec_ref_known(v_e_5638_, 3);
v___x_5672_ = l_Lean_Expr_lam___override(v_binderName_5639_, v_binderType_5640_, v_b_x27_5643_, v_binderInfo_5642_);
return v___x_5672_;
}
else
{
lean_dec_ref_known(v_b_x27_5643_, 2);
return v_e_5638_;
}
}
}
}
}
}
else
{
goto v___jp_5644_;
}
}
else
{
goto v___jp_5644_;
}
v___jp_5644_:
{
size_t v___x_5645_; size_t v___x_5646_; uint8_t v___x_5647_; 
v___x_5645_ = lean_ptr_addr(v_binderType_5640_);
v___x_5646_ = lean_ptr_addr(v_binderType_5640_);
v___x_5647_ = lean_usize_dec_eq(v___x_5645_, v___x_5646_);
if (v___x_5647_ == 0)
{
lean_object* v___x_5648_; 
lean_inc_ref(v_binderType_5640_);
lean_inc(v_binderName_5639_);
lean_dec_ref_known(v_e_5638_, 3);
v___x_5648_ = l_Lean_Expr_lam___override(v_binderName_5639_, v_binderType_5640_, v_b_x27_5643_, v_binderInfo_5642_);
return v___x_5648_;
}
else
{
size_t v___x_5649_; size_t v___x_5650_; uint8_t v___x_5651_; 
v___x_5649_ = lean_ptr_addr(v_body_5641_);
v___x_5650_ = lean_ptr_addr(v_b_x27_5643_);
v___x_5651_ = lean_usize_dec_eq(v___x_5649_, v___x_5650_);
if (v___x_5651_ == 0)
{
lean_object* v___x_5652_; 
lean_inc_ref(v_binderType_5640_);
lean_inc(v_binderName_5639_);
lean_dec_ref_known(v_e_5638_, 3);
v___x_5652_ = l_Lean_Expr_lam___override(v_binderName_5639_, v_binderType_5640_, v_b_x27_5643_, v_binderInfo_5642_);
return v___x_5652_;
}
else
{
uint8_t v___x_5653_; 
v___x_5653_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5642_, v_binderInfo_5642_);
if (v___x_5653_ == 0)
{
lean_object* v___x_5654_; 
lean_inc_ref(v_binderType_5640_);
lean_inc(v_binderName_5639_);
lean_dec_ref_known(v_e_5638_, 3);
v___x_5654_ = l_Lean_Expr_lam___override(v_binderName_5639_, v_binderType_5640_, v_b_x27_5643_, v_binderInfo_5642_);
return v___x_5654_;
}
else
{
lean_dec_ref(v_b_x27_5643_);
return v_e_5638_;
}
}
}
}
}
else
{
return v_e_5638_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___redArg(lean_object* v_e_5673_, lean_object* v_optionName_5674_, lean_object* v_inst_5675_, lean_object* v_val_5676_){
_start:
{
lean_object* v_toDataValue_5677_; lean_object* v___x_5678_; lean_object* v___x_5679_; lean_object* v___x_5680_; lean_object* v___x_5681_; 
v_toDataValue_5677_ = lean_ctor_get(v_inst_5675_, 0);
lean_inc_ref(v_toDataValue_5677_);
lean_dec_ref(v_inst_5675_);
v___x_5678_ = lean_box(0);
v___x_5679_ = lean_apply_1(v_toDataValue_5677_, v_val_5676_);
v___x_5680_ = l_Lean_KVMap_insert(v___x_5678_, v_optionName_5674_, v___x_5679_);
v___x_5681_ = l_Lean_Expr_mdata___override(v___x_5680_, v_e_5673_);
return v___x_5681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption(lean_object* v_00_u03b1_5682_, lean_object* v_e_5683_, lean_object* v_optionName_5684_, lean_object* v_inst_5685_, lean_object* v_val_5686_){
_start:
{
lean_object* v___x_5687_; 
v___x_5687_ = l_Lean_Expr_setOption___redArg(v_e_5683_, v_optionName_5684_, v_inst_5685_, v_val_5686_);
return v___x_5687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(lean_object* v_e_5688_, lean_object* v_optionName_5689_, uint8_t v_val_5690_){
_start:
{
lean_object* v___x_5691_; lean_object* v___x_5692_; lean_object* v___x_5693_; lean_object* v___x_5694_; 
v___x_5691_ = lean_box(0);
v___x_5692_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_5692_, 0, v_val_5690_);
v___x_5693_ = l_Lean_KVMap_insert(v___x_5691_, v_optionName_5689_, v___x_5692_);
v___x_5694_ = l_Lean_Expr_mdata___override(v___x_5693_, v_e_5688_);
return v___x_5694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0___boxed(lean_object* v_e_5695_, lean_object* v_optionName_5696_, lean_object* v_val_5697_){
_start:
{
uint8_t v_val_boxed_5698_; lean_object* v_res_5699_; 
v_val_boxed_5698_ = lean_unbox(v_val_5697_);
v_res_5699_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5695_, v_optionName_5696_, v_val_boxed_5698_);
return v_res_5699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPExplicit(lean_object* v_e_5705_, uint8_t v_flag_5706_){
_start:
{
lean_object* v___x_5707_; lean_object* v___x_5708_; 
v___x_5707_ = ((lean_object*)(l_Lean_Expr_setPPExplicit___closed__2));
v___x_5708_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5705_, v___x_5707_, v_flag_5706_);
return v___x_5708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPExplicit___boxed(lean_object* v_e_5709_, lean_object* v_flag_5710_){
_start:
{
uint8_t v_flag_boxed_5711_; lean_object* v_res_5712_; 
v_flag_boxed_5711_ = lean_unbox(v_flag_5710_);
v_res_5712_ = l_Lean_Expr_setPPExplicit(v_e_5709_, v_flag_boxed_5711_);
return v_res_5712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPUniverses(lean_object* v_e_5717_, uint8_t v_flag_5718_){
_start:
{
lean_object* v___x_5719_; lean_object* v___x_5720_; 
v___x_5719_ = ((lean_object*)(l_Lean_Expr_setPPUniverses___closed__1));
v___x_5720_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5717_, v___x_5719_, v_flag_5718_);
return v___x_5720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPUniverses___boxed(lean_object* v_e_5721_, lean_object* v_flag_5722_){
_start:
{
uint8_t v_flag_boxed_5723_; lean_object* v_res_5724_; 
v_flag_boxed_5723_ = lean_unbox(v_flag_5722_);
v_res_5724_ = l_Lean_Expr_setPPUniverses(v_e_5721_, v_flag_boxed_5723_);
return v_res_5724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPPiBinderTypes(lean_object* v_e_5729_, uint8_t v_flag_5730_){
_start:
{
lean_object* v___x_5731_; lean_object* v___x_5732_; 
v___x_5731_ = ((lean_object*)(l_Lean_Expr_setPPPiBinderTypes___closed__1));
v___x_5732_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5729_, v___x_5731_, v_flag_5730_);
return v___x_5732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPPiBinderTypes___boxed(lean_object* v_e_5733_, lean_object* v_flag_5734_){
_start:
{
uint8_t v_flag_boxed_5735_; lean_object* v_res_5736_; 
v_flag_boxed_5735_ = lean_unbox(v_flag_5734_);
v_res_5736_ = l_Lean_Expr_setPPPiBinderTypes(v_e_5733_, v_flag_boxed_5735_);
return v_res_5736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPFunBinderTypes(lean_object* v_e_5741_, uint8_t v_flag_5742_){
_start:
{
lean_object* v___x_5743_; lean_object* v___x_5744_; 
v___x_5743_ = ((lean_object*)(l_Lean_Expr_setPPFunBinderTypes___closed__1));
v___x_5744_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5741_, v___x_5743_, v_flag_5742_);
return v___x_5744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPFunBinderTypes___boxed(lean_object* v_e_5745_, lean_object* v_flag_5746_){
_start:
{
uint8_t v_flag_boxed_5747_; lean_object* v_res_5748_; 
v_flag_boxed_5747_ = lean_unbox(v_flag_5746_);
v_res_5748_ = l_Lean_Expr_setPPFunBinderTypes(v_e_5745_, v_flag_boxed_5747_);
return v_res_5748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPNumericTypes(lean_object* v_e_5753_, uint8_t v_flag_5754_){
_start:
{
lean_object* v___x_5755_; lean_object* v___x_5756_; 
v___x_5755_ = ((lean_object*)(l_Lean_Expr_setPPNumericTypes___closed__1));
v___x_5756_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5753_, v___x_5755_, v_flag_5754_);
return v___x_5756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPNumericTypes___boxed(lean_object* v_e_5757_, lean_object* v_flag_5758_){
_start:
{
uint8_t v_flag_boxed_5759_; lean_object* v_res_5760_; 
v_flag_boxed_5759_ = lean_unbox(v_flag_5758_);
v_res_5760_ = l_Lean_Expr_setPPNumericTypes(v_e_5757_, v_flag_boxed_5759_);
return v_res_5760_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(size_t v_sz_5761_, size_t v_i_5762_, lean_object* v_bs_5763_){
_start:
{
uint8_t v___x_5764_; 
v___x_5764_ = lean_usize_dec_lt(v_i_5762_, v_sz_5761_);
if (v___x_5764_ == 0)
{
return v_bs_5763_;
}
else
{
uint8_t v___x_5765_; lean_object* v_v_5766_; lean_object* v___x_5767_; lean_object* v_bs_x27_5768_; lean_object* v___x_5769_; size_t v___x_5770_; size_t v___x_5771_; lean_object* v___x_5772_; 
v___x_5765_ = 0;
v_v_5766_ = lean_array_uget(v_bs_5763_, v_i_5762_);
v___x_5767_ = lean_unsigned_to_nat(0u);
v_bs_x27_5768_ = lean_array_uset(v_bs_5763_, v_i_5762_, v___x_5767_);
v___x_5769_ = l_Lean_Expr_setPPExplicit(v_v_5766_, v___x_5765_);
v___x_5770_ = ((size_t)1ULL);
v___x_5771_ = lean_usize_add(v_i_5762_, v___x_5770_);
v___x_5772_ = lean_array_uset(v_bs_x27_5768_, v_i_5762_, v___x_5769_);
v_i_5762_ = v___x_5771_;
v_bs_5763_ = v___x_5772_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0___boxed(lean_object* v_sz_5774_, lean_object* v_i_5775_, lean_object* v_bs_5776_){
_start:
{
size_t v_sz_boxed_5777_; size_t v_i_boxed_5778_; lean_object* v_res_5779_; 
v_sz_boxed_5777_ = lean_unbox_usize(v_sz_5774_);
lean_dec(v_sz_5774_);
v_i_boxed_5778_ = lean_unbox_usize(v_i_5775_);
lean_dec(v_i_5775_);
v_res_5779_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(v_sz_boxed_5777_, v_i_boxed_5778_, v_bs_5776_);
return v_res_5779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicit(lean_object* v_e_5780_){
_start:
{
if (lean_obj_tag(v_e_5780_) == 5)
{
lean_object* v___x_5781_; uint8_t v___x_5782_; lean_object* v_f_5783_; lean_object* v_dummy_5784_; lean_object* v_nargs_5785_; lean_object* v___x_5786_; lean_object* v___x_5787_; lean_object* v___x_5788_; lean_object* v___x_5789_; size_t v_sz_5790_; size_t v___x_5791_; lean_object* v_args_5792_; lean_object* v___x_5793_; uint8_t v___x_5794_; lean_object* v___x_5795_; 
v___x_5781_ = l_Lean_Expr_getAppFn(v_e_5780_);
v___x_5782_ = 0;
v_f_5783_ = l_Lean_Expr_setPPExplicit(v___x_5781_, v___x_5782_);
v_dummy_5784_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_5785_ = l_Lean_Expr_getAppNumArgs(v_e_5780_);
lean_inc(v_nargs_5785_);
v___x_5786_ = lean_mk_array(v_nargs_5785_, v_dummy_5784_);
v___x_5787_ = lean_unsigned_to_nat(1u);
v___x_5788_ = lean_nat_sub(v_nargs_5785_, v___x_5787_);
lean_dec(v_nargs_5785_);
v___x_5789_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_5780_, v___x_5786_, v___x_5788_);
v_sz_5790_ = lean_array_size(v___x_5789_);
v___x_5791_ = ((size_t)0ULL);
v_args_5792_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(v_sz_5790_, v___x_5791_, v___x_5789_);
v___x_5793_ = l_Lean_mkAppN(v_f_5783_, v_args_5792_);
lean_dec_ref(v_args_5792_);
v___x_5794_ = 1;
v___x_5795_ = l_Lean_Expr_setPPExplicit(v___x_5793_, v___x_5794_);
return v___x_5795_;
}
else
{
return v_e_5780_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(size_t v_sz_5796_, size_t v_i_5797_, lean_object* v_bs_5798_){
_start:
{
uint8_t v___x_5799_; 
v___x_5799_ = lean_usize_dec_lt(v_i_5797_, v_sz_5796_);
if (v___x_5799_ == 0)
{
return v_bs_5798_;
}
else
{
lean_object* v_v_5800_; lean_object* v___x_5801_; lean_object* v_bs_x27_5802_; lean_object* v___y_5804_; uint8_t v___x_5809_; 
v_v_5800_ = lean_array_uget(v_bs_5798_, v_i_5797_);
v___x_5801_ = lean_unsigned_to_nat(0u);
v_bs_x27_5802_ = lean_array_uset(v_bs_5798_, v_i_5797_, v___x_5801_);
v___x_5809_ = l_Lean_Expr_hasMVar(v_v_5800_);
if (v___x_5809_ == 0)
{
lean_object* v___x_5810_; 
v___x_5810_ = l_Lean_Expr_setPPExplicit(v_v_5800_, v___x_5809_);
v___y_5804_ = v___x_5810_;
goto v___jp_5803_;
}
else
{
v___y_5804_ = v_v_5800_;
goto v___jp_5803_;
}
v___jp_5803_:
{
size_t v___x_5805_; size_t v___x_5806_; lean_object* v___x_5807_; 
v___x_5805_ = ((size_t)1ULL);
v___x_5806_ = lean_usize_add(v_i_5797_, v___x_5805_);
v___x_5807_ = lean_array_uset(v_bs_x27_5802_, v_i_5797_, v___y_5804_);
v_i_5797_ = v___x_5806_;
v_bs_5798_ = v___x_5807_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0___boxed(lean_object* v_sz_5811_, lean_object* v_i_5812_, lean_object* v_bs_5813_){
_start:
{
size_t v_sz_boxed_5814_; size_t v_i_boxed_5815_; lean_object* v_res_5816_; 
v_sz_boxed_5814_ = lean_unbox_usize(v_sz_5811_);
lean_dec(v_sz_5811_);
v_i_boxed_5815_ = lean_unbox_usize(v_i_5812_);
lean_dec(v_i_5812_);
v_res_5816_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(v_sz_boxed_5814_, v_i_boxed_5815_, v_bs_5813_);
return v_res_5816_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicitForExposingMVars(lean_object* v_e_5817_){
_start:
{
if (lean_obj_tag(v_e_5817_) == 5)
{
lean_object* v___x_5818_; uint8_t v___x_5819_; lean_object* v_f_5820_; lean_object* v_dummy_5821_; lean_object* v_nargs_5822_; lean_object* v___x_5823_; lean_object* v___x_5824_; lean_object* v___x_5825_; lean_object* v___x_5826_; size_t v_sz_5827_; size_t v___x_5828_; lean_object* v_args_5829_; lean_object* v___x_5830_; uint8_t v___x_5831_; lean_object* v___x_5832_; 
v___x_5818_ = l_Lean_Expr_getAppFn(v_e_5817_);
v___x_5819_ = 0;
v_f_5820_ = l_Lean_Expr_setPPExplicit(v___x_5818_, v___x_5819_);
v_dummy_5821_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_5822_ = l_Lean_Expr_getAppNumArgs(v_e_5817_);
lean_inc(v_nargs_5822_);
v___x_5823_ = lean_mk_array(v_nargs_5822_, v_dummy_5821_);
v___x_5824_ = lean_unsigned_to_nat(1u);
v___x_5825_ = lean_nat_sub(v_nargs_5822_, v___x_5824_);
lean_dec(v_nargs_5822_);
v___x_5826_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_5817_, v___x_5823_, v___x_5825_);
v_sz_5827_ = lean_array_size(v___x_5826_);
v___x_5828_ = ((size_t)0ULL);
v_args_5829_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(v_sz_5827_, v___x_5828_, v___x_5826_);
v___x_5830_ = l_Lean_mkAppN(v_f_5820_, v_args_5829_);
lean_dec_ref(v_args_5829_);
v___x_5831_ = 1;
v___x_5832_ = l_Lean_Expr_setPPExplicit(v___x_5830_, v___x_5831_);
return v___x_5832_;
}
else
{
return v_e_5817_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__0(lean_object* v_f_5833_, lean_object* v_body_5834_, lean_object* v_x_5835_){
_start:
{
lean_object* v___x_5836_; 
v___x_5836_ = lean_apply_1(v_f_5833_, v_body_5834_);
return v___x_5836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__1(lean_object* v_f_5837_, lean_object* v_binderType_5838_, lean_object* v_x_5839_){
_start:
{
lean_object* v___x_5840_; 
v___x_5840_ = lean_apply_1(v_f_5837_, v_binderType_5838_);
return v___x_5840_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__5(lean_object* v_f_5841_, lean_object* v_value_5842_, lean_object* v_x_5843_){
_start:
{
lean_object* v___x_5844_; 
v___x_5844_ = lean_apply_1(v_f_5841_, v_value_5842_);
return v___x_5844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__2(lean_object* v_f_5845_, lean_object* v_type_5846_, lean_object* v_x_5847_){
_start:
{
lean_object* v___x_5848_; 
v___x_5848_ = lean_apply_1(v_f_5845_, v_type_5846_);
return v___x_5848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__3(lean_object* v_f_5849_, lean_object* v_arg_5850_, lean_object* v_x_5851_){
_start:
{
lean_object* v___x_5852_; 
v___x_5852_ = lean_apply_1(v_f_5849_, v_arg_5850_);
return v___x_5852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__4(lean_object* v_f_5853_, lean_object* v_fn_5854_, lean_object* v_x_5855_){
_start:
{
lean_object* v___x_5856_; 
v___x_5856_ = lean_apply_1(v_f_5853_, v_fn_5854_);
return v___x_5856_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg(lean_object* v_inst_5857_, lean_object* v_f_5858_, lean_object* v_x_5859_){
_start:
{
switch(lean_obj_tag(v_x_5859_))
{
case 7:
{
lean_object* v_toPure_5860_; lean_object* v_toSeq_5861_; lean_object* v_binderType_5862_; lean_object* v_body_5863_; lean_object* v___f_5864_; lean_object* v___f_5865_; lean_object* v___x_5866_; lean_object* v___x_5867_; lean_object* v___x_5868_; lean_object* v___x_5869_; 
v_toPure_5860_ = lean_ctor_get(v_inst_5857_, 1);
lean_inc(v_toPure_5860_);
v_toSeq_5861_ = lean_ctor_get(v_inst_5857_, 2);
lean_inc_n(v_toSeq_5861_, 2);
lean_dec_ref(v_inst_5857_);
v_binderType_5862_ = lean_ctor_get(v_x_5859_, 1);
v_body_5863_ = lean_ctor_get(v_x_5859_, 2);
lean_inc_ref(v_body_5863_);
lean_inc(v_f_5858_);
v___f_5864_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__0), 3, 2);
lean_closure_set(v___f_5864_, 0, v_f_5858_);
lean_closure_set(v___f_5864_, 1, v_body_5863_);
lean_inc_ref(v_binderType_5862_);
v___f_5865_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__1), 3, 2);
lean_closure_set(v___f_5865_, 0, v_f_5858_);
lean_closure_set(v___f_5865_, 1, v_binderType_5862_);
v___x_5866_ = lean_alloc_closure((void*)(l_Lean_Expr_updateForallE_x21), 3, 1);
lean_closure_set(v___x_5866_, 0, v_x_5859_);
v___x_5867_ = lean_apply_2(v_toPure_5860_, lean_box(0), v___x_5866_);
v___x_5868_ = lean_apply_4(v_toSeq_5861_, lean_box(0), lean_box(0), v___x_5867_, v___f_5865_);
v___x_5869_ = lean_apply_4(v_toSeq_5861_, lean_box(0), lean_box(0), v___x_5868_, v___f_5864_);
return v___x_5869_;
}
case 6:
{
lean_object* v_toPure_5870_; lean_object* v_toSeq_5871_; lean_object* v_binderType_5872_; lean_object* v_body_5873_; lean_object* v___f_5874_; lean_object* v___f_5875_; lean_object* v___x_5876_; lean_object* v___x_5877_; lean_object* v___x_5878_; lean_object* v___x_5879_; 
v_toPure_5870_ = lean_ctor_get(v_inst_5857_, 1);
lean_inc(v_toPure_5870_);
v_toSeq_5871_ = lean_ctor_get(v_inst_5857_, 2);
lean_inc_n(v_toSeq_5871_, 2);
lean_dec_ref(v_inst_5857_);
v_binderType_5872_ = lean_ctor_get(v_x_5859_, 1);
v_body_5873_ = lean_ctor_get(v_x_5859_, 2);
lean_inc_ref(v_body_5873_);
lean_inc(v_f_5858_);
v___f_5874_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__0), 3, 2);
lean_closure_set(v___f_5874_, 0, v_f_5858_);
lean_closure_set(v___f_5874_, 1, v_body_5873_);
lean_inc_ref(v_binderType_5872_);
v___f_5875_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__1), 3, 2);
lean_closure_set(v___f_5875_, 0, v_f_5858_);
lean_closure_set(v___f_5875_, 1, v_binderType_5872_);
v___x_5876_ = lean_alloc_closure((void*)(l_Lean_Expr_updateLambdaE_x21), 3, 1);
lean_closure_set(v___x_5876_, 0, v_x_5859_);
v___x_5877_ = lean_apply_2(v_toPure_5870_, lean_box(0), v___x_5876_);
v___x_5878_ = lean_apply_4(v_toSeq_5871_, lean_box(0), lean_box(0), v___x_5877_, v___f_5875_);
v___x_5879_ = lean_apply_4(v_toSeq_5871_, lean_box(0), lean_box(0), v___x_5878_, v___f_5874_);
return v___x_5879_;
}
case 10:
{
lean_object* v_toFunctor_5880_; lean_object* v_expr_5881_; lean_object* v_map_5882_; lean_object* v___x_5883_; lean_object* v___x_5884_; lean_object* v___x_5885_; 
v_toFunctor_5880_ = lean_ctor_get(v_inst_5857_, 0);
lean_inc_ref(v_toFunctor_5880_);
lean_dec_ref(v_inst_5857_);
v_expr_5881_ = lean_ctor_get(v_x_5859_, 1);
lean_inc_ref(v_expr_5881_);
v_map_5882_ = lean_ctor_get(v_toFunctor_5880_, 0);
lean_inc(v_map_5882_);
lean_dec_ref(v_toFunctor_5880_);
v___x_5883_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl), 2, 1);
lean_closure_set(v___x_5883_, 0, v_x_5859_);
v___x_5884_ = lean_apply_1(v_f_5858_, v_expr_5881_);
v___x_5885_ = lean_apply_4(v_map_5882_, lean_box(0), lean_box(0), v___x_5883_, v___x_5884_);
return v___x_5885_;
}
case 8:
{
lean_object* v_toPure_5886_; lean_object* v_toSeq_5887_; lean_object* v_type_5888_; lean_object* v_value_5889_; lean_object* v_body_5890_; lean_object* v___f_5891_; lean_object* v___f_5892_; lean_object* v___f_5893_; lean_object* v___x_5894_; lean_object* v___x_5895_; lean_object* v___x_5896_; lean_object* v___x_5897_; lean_object* v___x_5898_; 
v_toPure_5886_ = lean_ctor_get(v_inst_5857_, 1);
lean_inc(v_toPure_5886_);
v_toSeq_5887_ = lean_ctor_get(v_inst_5857_, 2);
lean_inc_n(v_toSeq_5887_, 3);
lean_dec_ref(v_inst_5857_);
v_type_5888_ = lean_ctor_get(v_x_5859_, 1);
v_value_5889_ = lean_ctor_get(v_x_5859_, 2);
v_body_5890_ = lean_ctor_get(v_x_5859_, 3);
lean_inc_ref(v_body_5890_);
lean_inc_n(v_f_5858_, 2);
v___f_5891_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__0), 3, 2);
lean_closure_set(v___f_5891_, 0, v_f_5858_);
lean_closure_set(v___f_5891_, 1, v_body_5890_);
lean_inc_ref(v_value_5889_);
v___f_5892_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__5), 3, 2);
lean_closure_set(v___f_5892_, 0, v_f_5858_);
lean_closure_set(v___f_5892_, 1, v_value_5889_);
lean_inc_ref(v_type_5888_);
v___f_5893_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__2), 3, 2);
lean_closure_set(v___f_5893_, 0, v_f_5858_);
lean_closure_set(v___f_5893_, 1, v_type_5888_);
v___x_5894_ = lean_alloc_closure((void*)(l_Lean_Expr_updateLetE_x21), 4, 1);
lean_closure_set(v___x_5894_, 0, v_x_5859_);
v___x_5895_ = lean_apply_2(v_toPure_5886_, lean_box(0), v___x_5894_);
v___x_5896_ = lean_apply_4(v_toSeq_5887_, lean_box(0), lean_box(0), v___x_5895_, v___f_5893_);
v___x_5897_ = lean_apply_4(v_toSeq_5887_, lean_box(0), lean_box(0), v___x_5896_, v___f_5892_);
v___x_5898_ = lean_apply_4(v_toSeq_5887_, lean_box(0), lean_box(0), v___x_5897_, v___f_5891_);
return v___x_5898_;
}
case 5:
{
lean_object* v_toPure_5899_; lean_object* v_toSeq_5900_; lean_object* v_fn_5901_; lean_object* v_arg_5902_; lean_object* v___f_5903_; lean_object* v___f_5904_; lean_object* v___x_5905_; lean_object* v___x_5906_; lean_object* v___x_5907_; lean_object* v___x_5908_; 
v_toPure_5899_ = lean_ctor_get(v_inst_5857_, 1);
lean_inc(v_toPure_5899_);
v_toSeq_5900_ = lean_ctor_get(v_inst_5857_, 2);
lean_inc_n(v_toSeq_5900_, 2);
lean_dec_ref(v_inst_5857_);
v_fn_5901_ = lean_ctor_get(v_x_5859_, 0);
v_arg_5902_ = lean_ctor_get(v_x_5859_, 1);
lean_inc_ref(v_arg_5902_);
lean_inc(v_f_5858_);
v___f_5903_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__3), 3, 2);
lean_closure_set(v___f_5903_, 0, v_f_5858_);
lean_closure_set(v___f_5903_, 1, v_arg_5902_);
lean_inc_ref(v_fn_5901_);
v___f_5904_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__4), 3, 2);
lean_closure_set(v___f_5904_, 0, v_f_5858_);
lean_closure_set(v___f_5904_, 1, v_fn_5901_);
v___x_5905_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___boxed), 3, 1);
lean_closure_set(v___x_5905_, 0, v_x_5859_);
v___x_5906_ = lean_apply_2(v_toPure_5899_, lean_box(0), v___x_5905_);
v___x_5907_ = lean_apply_4(v_toSeq_5900_, lean_box(0), lean_box(0), v___x_5906_, v___f_5904_);
v___x_5908_ = lean_apply_4(v_toSeq_5900_, lean_box(0), lean_box(0), v___x_5907_, v___f_5903_);
return v___x_5908_;
}
case 11:
{
lean_object* v_toFunctor_5909_; lean_object* v_struct_5910_; lean_object* v_map_5911_; lean_object* v___x_5912_; lean_object* v___x_5913_; lean_object* v___x_5914_; 
v_toFunctor_5909_ = lean_ctor_get(v_inst_5857_, 0);
lean_inc_ref(v_toFunctor_5909_);
lean_dec_ref(v_inst_5857_);
v_struct_5910_ = lean_ctor_get(v_x_5859_, 2);
lean_inc_ref(v_struct_5910_);
v_map_5911_ = lean_ctor_get(v_toFunctor_5909_, 0);
lean_inc(v_map_5911_);
lean_dec_ref(v_toFunctor_5909_);
v___x_5912_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl), 2, 1);
lean_closure_set(v___x_5912_, 0, v_x_5859_);
v___x_5913_ = lean_apply_1(v_f_5858_, v_struct_5910_);
v___x_5914_ = lean_apply_4(v_map_5911_, lean_box(0), lean_box(0), v___x_5912_, v___x_5913_);
return v___x_5914_;
}
default: 
{
lean_object* v_toPure_5915_; lean_object* v___x_5916_; 
lean_dec(v_f_5858_);
v_toPure_5915_ = lean_ctor_get(v_inst_5857_, 1);
lean_inc(v_toPure_5915_);
lean_dec_ref(v_inst_5857_);
v___x_5916_ = lean_apply_2(v_toPure_5915_, lean_box(0), v_x_5859_);
return v___x_5916_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren(lean_object* v_M_5917_, lean_object* v_inst_5918_, lean_object* v_f_5919_, lean_object* v_x_5920_){
_start:
{
lean_object* v___x_5921_; 
v___x_5921_ = l_Lean_Expr_traverseChildren___redArg(v_inst_5918_, v_f_5919_, v_x_5920_);
return v___x_5921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__0(lean_object* v_self_5922_){
_start:
{
lean_object* v_snd_5923_; 
v_snd_5923_ = lean_ctor_get(v_self_5922_, 1);
lean_inc(v_snd_5923_);
return v_snd_5923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__0___boxed(lean_object* v_self_5924_){
_start:
{
lean_object* v_res_5925_; 
v_res_5925_ = l_Lean_Expr_foldlM___redArg___lam__0(v_self_5924_);
lean_dec_ref(v_self_5924_);
return v_res_5925_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__1(lean_object* v_e_x27_5926_, lean_object* v_snd_5927_){
_start:
{
lean_object* v___x_5928_; 
v___x_5928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5928_, 0, v_e_x27_5926_);
lean_ctor_set(v___x_5928_, 1, v_snd_5927_);
return v___x_5928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__2(lean_object* v_f_5929_, lean_object* v_map_5930_, lean_object* v_e_x27_5931_, lean_object* v_a_5932_){
_start:
{
lean_object* v___f_5933_; lean_object* v___x_5934_; lean_object* v___x_5935_; 
lean_inc_ref(v_e_x27_5931_);
v___f_5933_ = lean_alloc_closure((void*)(l_Lean_Expr_foldlM___redArg___lam__1), 2, 1);
lean_closure_set(v___f_5933_, 0, v_e_x27_5931_);
v___x_5934_ = lean_apply_2(v_f_5929_, v_a_5932_, v_e_x27_5931_);
v___x_5935_ = lean_apply_4(v_map_5930_, lean_box(0), lean_box(0), v___f_5933_, v___x_5934_);
return v___x_5935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg(lean_object* v_inst_5937_, lean_object* v_f_5938_, lean_object* v_init_5939_, lean_object* v_e_5940_){
_start:
{
lean_object* v_toApplicative_5941_; lean_object* v_toFunctor_5942_; lean_object* v___x_5944_; uint8_t v_isShared_5945_; uint8_t v_isSharedCheck_5969_; 
v_toApplicative_5941_ = lean_ctor_get(v_inst_5937_, 0);
lean_inc_ref(v_toApplicative_5941_);
v_toFunctor_5942_ = lean_ctor_get(v_toApplicative_5941_, 0);
v_isSharedCheck_5969_ = !lean_is_exclusive(v_toApplicative_5941_);
if (v_isSharedCheck_5969_ == 0)
{
lean_object* v_unused_5970_; lean_object* v_unused_5971_; lean_object* v_unused_5972_; lean_object* v_unused_5973_; 
v_unused_5970_ = lean_ctor_get(v_toApplicative_5941_, 4);
lean_dec(v_unused_5970_);
v_unused_5971_ = lean_ctor_get(v_toApplicative_5941_, 3);
lean_dec(v_unused_5971_);
v_unused_5972_ = lean_ctor_get(v_toApplicative_5941_, 2);
lean_dec(v_unused_5972_);
v_unused_5973_ = lean_ctor_get(v_toApplicative_5941_, 1);
lean_dec(v_unused_5973_);
v___x_5944_ = v_toApplicative_5941_;
v_isShared_5945_ = v_isSharedCheck_5969_;
goto v_resetjp_5943_;
}
else
{
lean_inc(v_toFunctor_5942_);
lean_dec(v_toApplicative_5941_);
v___x_5944_ = lean_box(0);
v_isShared_5945_ = v_isSharedCheck_5969_;
goto v_resetjp_5943_;
}
v_resetjp_5943_:
{
lean_object* v_map_5946_; lean_object* v___x_5948_; uint8_t v_isShared_5949_; uint8_t v_isSharedCheck_5967_; 
v_map_5946_ = lean_ctor_get(v_toFunctor_5942_, 0);
v_isSharedCheck_5967_ = !lean_is_exclusive(v_toFunctor_5942_);
if (v_isSharedCheck_5967_ == 0)
{
lean_object* v_unused_5968_; 
v_unused_5968_ = lean_ctor_get(v_toFunctor_5942_, 1);
lean_dec(v_unused_5968_);
v___x_5948_ = v_toFunctor_5942_;
v_isShared_5949_ = v_isSharedCheck_5967_;
goto v_resetjp_5947_;
}
else
{
lean_inc(v_map_5946_);
lean_dec(v_toFunctor_5942_);
v___x_5948_ = lean_box(0);
v_isShared_5949_ = v_isSharedCheck_5967_;
goto v_resetjp_5947_;
}
v_resetjp_5947_:
{
lean_object* v___f_5950_; lean_object* v___f_5951_; lean_object* v___f_5952_; lean_object* v___f_5953_; lean_object* v___f_5954_; lean_object* v___f_5955_; lean_object* v___x_5956_; lean_object* v___x_5958_; 
v___f_5950_ = ((lean_object*)(l_Lean_Expr_foldlM___redArg___closed__0));
lean_inc(v_map_5946_);
v___f_5951_ = lean_alloc_closure((void*)(l_Lean_Expr_foldlM___redArg___lam__2), 4, 2);
lean_closure_set(v___f_5951_, 0, v_f_5938_);
lean_closure_set(v___f_5951_, 1, v_map_5946_);
lean_inc_ref_n(v_inst_5937_, 5);
v___f_5952_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5952_, 0, v_inst_5937_);
v___f_5953_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5953_, 0, v_inst_5937_);
v___f_5954_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_5954_, 0, v_inst_5937_);
v___f_5955_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_5955_, 0, v_inst_5937_);
v___x_5956_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_5956_, 0, lean_box(0));
lean_closure_set(v___x_5956_, 1, lean_box(0));
lean_closure_set(v___x_5956_, 2, v_inst_5937_);
if (v_isShared_5949_ == 0)
{
lean_ctor_set(v___x_5948_, 1, v___f_5952_);
lean_ctor_set(v___x_5948_, 0, v___x_5956_);
v___x_5958_ = v___x_5948_;
goto v_reusejp_5957_;
}
else
{
lean_object* v_reuseFailAlloc_5966_; 
v_reuseFailAlloc_5966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5966_, 0, v___x_5956_);
lean_ctor_set(v_reuseFailAlloc_5966_, 1, v___f_5952_);
v___x_5958_ = v_reuseFailAlloc_5966_;
goto v_reusejp_5957_;
}
v_reusejp_5957_:
{
lean_object* v___x_5959_; lean_object* v___x_5961_; 
v___x_5959_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_5959_, 0, lean_box(0));
lean_closure_set(v___x_5959_, 1, lean_box(0));
lean_closure_set(v___x_5959_, 2, v_inst_5937_);
if (v_isShared_5945_ == 0)
{
lean_ctor_set(v___x_5944_, 4, v___f_5955_);
lean_ctor_set(v___x_5944_, 3, v___f_5954_);
lean_ctor_set(v___x_5944_, 2, v___f_5953_);
lean_ctor_set(v___x_5944_, 1, v___x_5959_);
lean_ctor_set(v___x_5944_, 0, v___x_5958_);
v___x_5961_ = v___x_5944_;
goto v_reusejp_5960_;
}
else
{
lean_object* v_reuseFailAlloc_5965_; 
v_reuseFailAlloc_5965_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5965_, 0, v___x_5958_);
lean_ctor_set(v_reuseFailAlloc_5965_, 1, v___x_5959_);
lean_ctor_set(v_reuseFailAlloc_5965_, 2, v___f_5953_);
lean_ctor_set(v_reuseFailAlloc_5965_, 3, v___f_5954_);
lean_ctor_set(v_reuseFailAlloc_5965_, 4, v___f_5955_);
v___x_5961_ = v_reuseFailAlloc_5965_;
goto v_reusejp_5960_;
}
v_reusejp_5960_:
{
lean_object* v___x_30__overap_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; 
v___x_30__overap_5962_ = l_Lean_Expr_traverseChildren___redArg(v___x_5961_, v___f_5951_, v_e_5940_);
v___x_5963_ = lean_apply_1(v___x_30__overap_5962_, v_init_5939_);
v___x_5964_ = lean_apply_4(v_map_5946_, lean_box(0), lean_box(0), v___f_5950_, v___x_5963_);
return v___x_5964_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM(lean_object* v_00_u03b1_5974_, lean_object* v_m_5975_, lean_object* v_inst_5976_, lean_object* v_f_5977_, lean_object* v_init_5978_, lean_object* v_e_5979_){
_start:
{
lean_object* v___x_5980_; 
v___x_5980_ = l_Lean_Expr_foldlM___redArg(v_inst_5976_, v_f_5977_, v_init_5978_, v_e_5979_);
return v___x_5980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sizeWithoutSharing(lean_object* v_x_5981_){
_start:
{
lean_object* v_d_5983_; lean_object* v_b_5984_; 
switch(lean_obj_tag(v_x_5981_))
{
case 5:
{
lean_object* v_fn_5990_; lean_object* v_arg_5991_; lean_object* v___x_5992_; lean_object* v___x_5993_; lean_object* v___x_5994_; lean_object* v___x_5995_; lean_object* v___x_5996_; 
v_fn_5990_ = lean_ctor_get(v_x_5981_, 0);
v_arg_5991_ = lean_ctor_get(v_x_5981_, 1);
v___x_5992_ = lean_unsigned_to_nat(1u);
v___x_5993_ = l_Lean_Expr_sizeWithoutSharing(v_fn_5990_);
v___x_5994_ = lean_nat_add(v___x_5992_, v___x_5993_);
lean_dec(v___x_5993_);
v___x_5995_ = l_Lean_Expr_sizeWithoutSharing(v_arg_5991_);
v___x_5996_ = lean_nat_add(v___x_5994_, v___x_5995_);
lean_dec(v___x_5995_);
lean_dec(v___x_5994_);
return v___x_5996_;
}
case 6:
{
lean_object* v_binderType_5997_; lean_object* v_body_5998_; 
v_binderType_5997_ = lean_ctor_get(v_x_5981_, 1);
v_body_5998_ = lean_ctor_get(v_x_5981_, 2);
v_d_5983_ = v_binderType_5997_;
v_b_5984_ = v_body_5998_;
goto v___jp_5982_;
}
case 7:
{
lean_object* v_binderType_5999_; lean_object* v_body_6000_; 
v_binderType_5999_ = lean_ctor_get(v_x_5981_, 1);
v_body_6000_ = lean_ctor_get(v_x_5981_, 2);
v_d_5983_ = v_binderType_5999_;
v_b_5984_ = v_body_6000_;
goto v___jp_5982_;
}
case 8:
{
lean_object* v_type_6001_; lean_object* v_value_6002_; lean_object* v_body_6003_; lean_object* v___x_6004_; lean_object* v___x_6005_; lean_object* v___x_6006_; lean_object* v___x_6007_; lean_object* v___x_6008_; lean_object* v___x_6009_; lean_object* v___x_6010_; 
v_type_6001_ = lean_ctor_get(v_x_5981_, 1);
v_value_6002_ = lean_ctor_get(v_x_5981_, 2);
v_body_6003_ = lean_ctor_get(v_x_5981_, 3);
v___x_6004_ = lean_unsigned_to_nat(1u);
v___x_6005_ = l_Lean_Expr_sizeWithoutSharing(v_type_6001_);
v___x_6006_ = lean_nat_add(v___x_6004_, v___x_6005_);
lean_dec(v___x_6005_);
v___x_6007_ = l_Lean_Expr_sizeWithoutSharing(v_value_6002_);
v___x_6008_ = lean_nat_add(v___x_6006_, v___x_6007_);
lean_dec(v___x_6007_);
lean_dec(v___x_6006_);
v___x_6009_ = l_Lean_Expr_sizeWithoutSharing(v_body_6003_);
v___x_6010_ = lean_nat_add(v___x_6008_, v___x_6009_);
lean_dec(v___x_6009_);
lean_dec(v___x_6008_);
return v___x_6010_;
}
case 10:
{
lean_object* v_expr_6011_; lean_object* v___x_6012_; lean_object* v___x_6013_; lean_object* v___x_6014_; 
v_expr_6011_ = lean_ctor_get(v_x_5981_, 1);
v___x_6012_ = lean_unsigned_to_nat(1u);
v___x_6013_ = l_Lean_Expr_sizeWithoutSharing(v_expr_6011_);
v___x_6014_ = lean_nat_add(v___x_6012_, v___x_6013_);
lean_dec(v___x_6013_);
return v___x_6014_;
}
case 11:
{
lean_object* v_struct_6015_; lean_object* v___x_6016_; lean_object* v___x_6017_; lean_object* v___x_6018_; 
v_struct_6015_ = lean_ctor_get(v_x_5981_, 2);
v___x_6016_ = lean_unsigned_to_nat(1u);
v___x_6017_ = l_Lean_Expr_sizeWithoutSharing(v_struct_6015_);
v___x_6018_ = lean_nat_add(v___x_6016_, v___x_6017_);
lean_dec(v___x_6017_);
return v___x_6018_;
}
default: 
{
lean_object* v___x_6019_; 
v___x_6019_ = lean_unsigned_to_nat(1u);
return v___x_6019_;
}
}
v___jp_5982_:
{
lean_object* v___x_5985_; lean_object* v___x_5986_; lean_object* v___x_5987_; lean_object* v___x_5988_; lean_object* v___x_5989_; 
v___x_5985_ = lean_unsigned_to_nat(1u);
v___x_5986_ = l_Lean_Expr_sizeWithoutSharing(v_d_5983_);
v___x_5987_ = lean_nat_add(v___x_5985_, v___x_5986_);
lean_dec(v___x_5986_);
v___x_5988_ = l_Lean_Expr_sizeWithoutSharing(v_b_5984_);
v___x_5989_ = lean_nat_add(v___x_5987_, v___x_5988_);
lean_dec(v___x_5988_);
lean_dec(v___x_5987_);
return v___x_5989_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sizeWithoutSharing___boxed(lean_object* v_x_6020_){
_start:
{
lean_object* v_res_6021_; 
v_res_6021_ = l_Lean_Expr_sizeWithoutSharing(v_x_6020_);
lean_dec_ref(v_x_6020_);
return v_res_6021_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAnnotation(lean_object* v_kind_6024_, lean_object* v_e_6025_){
_start:
{
lean_object* v___x_6026_; lean_object* v___x_6027_; lean_object* v___x_6028_; lean_object* v___x_6029_; 
v___x_6026_ = l_Lean_KVMap_empty;
v___x_6027_ = ((lean_object*)(l_Lean_mkAnnotation___closed__0));
v___x_6028_ = l_Lean_KVMap_insert(v___x_6026_, v_kind_6024_, v___x_6027_);
v___x_6029_ = l_Lean_Expr_mdata___override(v___x_6028_, v_e_6025_);
return v___x_6029_;
}
}
LEAN_EXPORT lean_object* l_Lean_annotation_x3f(lean_object* v_kind_6030_, lean_object* v_e_6031_){
_start:
{
if (lean_obj_tag(v_e_6031_) == 10)
{
lean_object* v_data_6032_; lean_object* v_expr_6033_; lean_object* v___x_6034_; lean_object* v___x_6035_; uint8_t v___x_6036_; 
v_data_6032_ = lean_ctor_get(v_e_6031_, 0);
v_expr_6033_ = lean_ctor_get(v_e_6031_, 1);
v___x_6034_ = l_Lean_KVMap_size(v_data_6032_);
v___x_6035_ = lean_unsigned_to_nat(1u);
v___x_6036_ = lean_nat_dec_eq(v___x_6034_, v___x_6035_);
lean_dec(v___x_6034_);
if (v___x_6036_ == 0)
{
lean_object* v___x_6037_; 
v___x_6037_ = lean_box(0);
return v___x_6037_;
}
else
{
uint8_t v___x_6038_; uint8_t v___x_6039_; 
v___x_6038_ = 0;
v___x_6039_ = l_Lean_KVMap_getBool(v_data_6032_, v_kind_6030_, v___x_6038_);
if (v___x_6039_ == 0)
{
lean_object* v___x_6040_; 
v___x_6040_ = lean_box(0);
return v___x_6040_;
}
else
{
lean_object* v___x_6041_; 
lean_inc_ref(v_expr_6033_);
v___x_6041_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6041_, 0, v_expr_6033_);
return v___x_6041_;
}
}
}
else
{
lean_object* v___x_6042_; 
v___x_6042_ = lean_box(0);
return v___x_6042_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_annotation_x3f___boxed(lean_object* v_kind_6043_, lean_object* v_e_6044_){
_start:
{
lean_object* v_res_6045_; 
v_res_6045_ = l_Lean_annotation_x3f(v_kind_6043_, v_e_6044_);
lean_dec_ref(v_e_6044_);
lean_dec(v_kind_6043_);
return v_res_6045_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkInaccessible(lean_object* v_e_6049_){
_start:
{
lean_object* v___x_6050_; lean_object* v___x_6051_; 
v___x_6050_ = ((lean_object*)(l_Lean_mkInaccessible___closed__1));
v___x_6051_ = l_Lean_mkAnnotation(v___x_6050_, v_e_6049_);
return v___x_6051_;
}
}
LEAN_EXPORT lean_object* l_Lean_inaccessible_x3f(lean_object* v_e_6052_){
_start:
{
lean_object* v___x_6053_; lean_object* v___x_6054_; 
v___x_6053_ = ((lean_object*)(l_Lean_mkInaccessible___closed__1));
v___x_6054_ = l_Lean_annotation_x3f(v___x_6053_, v_e_6052_);
return v___x_6054_;
}
}
LEAN_EXPORT lean_object* l_Lean_inaccessible_x3f___boxed(lean_object* v_e_6055_){
_start:
{
lean_object* v_res_6056_; 
v_res_6056_ = l_Lean_inaccessible_x3f(v_e_6055_);
lean_dec_ref(v_e_6055_);
return v_res_6056_;
}
}
LEAN_EXPORT lean_object* l_Lean_patternWithRef_x3f(lean_object* v_p_6061_){
_start:
{
if (lean_obj_tag(v_p_6061_) == 10)
{
lean_object* v_data_6062_; lean_object* v___x_6063_; lean_object* v___x_6064_; 
v_data_6062_ = lean_ctor_get(v_p_6061_, 0);
v___x_6063_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_patternRefAnnotationKey));
v___x_6064_ = l_Lean_KVMap_find(v_data_6062_, v___x_6063_);
if (lean_obj_tag(v___x_6064_) == 1)
{
lean_object* v_val_6065_; lean_object* v___x_6067_; uint8_t v_isShared_6068_; uint8_t v_isSharedCheck_6076_; 
v_val_6065_ = lean_ctor_get(v___x_6064_, 0);
v_isSharedCheck_6076_ = !lean_is_exclusive(v___x_6064_);
if (v_isSharedCheck_6076_ == 0)
{
v___x_6067_ = v___x_6064_;
v_isShared_6068_ = v_isSharedCheck_6076_;
goto v_resetjp_6066_;
}
else
{
lean_inc(v_val_6065_);
lean_dec(v___x_6064_);
v___x_6067_ = lean_box(0);
v_isShared_6068_ = v_isSharedCheck_6076_;
goto v_resetjp_6066_;
}
v_resetjp_6066_:
{
if (lean_obj_tag(v_val_6065_) == 5)
{
lean_object* v_v_6069_; lean_object* v___x_6070_; lean_object* v___x_6071_; lean_object* v___x_6073_; 
v_v_6069_ = lean_ctor_get(v_val_6065_, 0);
lean_inc(v_v_6069_);
lean_dec_ref_known(v_val_6065_, 1);
v___x_6070_ = l_Lean_Expr_mdataExpr_x21(v_p_6061_);
v___x_6071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6071_, 0, v_v_6069_);
lean_ctor_set(v___x_6071_, 1, v___x_6070_);
if (v_isShared_6068_ == 0)
{
lean_ctor_set(v___x_6067_, 0, v___x_6071_);
v___x_6073_ = v___x_6067_;
goto v_reusejp_6072_;
}
else
{
lean_object* v_reuseFailAlloc_6074_; 
v_reuseFailAlloc_6074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6074_, 0, v___x_6071_);
v___x_6073_ = v_reuseFailAlloc_6074_;
goto v_reusejp_6072_;
}
v_reusejp_6072_:
{
return v___x_6073_;
}
}
else
{
lean_object* v___x_6075_; 
lean_del_object(v___x_6067_);
lean_dec(v_val_6065_);
v___x_6075_ = lean_box(0);
return v___x_6075_;
}
}
}
else
{
lean_object* v___x_6077_; 
lean_dec(v___x_6064_);
v___x_6077_ = lean_box(0);
return v___x_6077_;
}
}
else
{
lean_object* v___x_6078_; 
v___x_6078_ = lean_box(0);
return v___x_6078_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_patternWithRef_x3f___boxed(lean_object* v_p_6079_){
_start:
{
lean_object* v_res_6080_; 
v_res_6080_ = l_Lean_patternWithRef_x3f(v_p_6079_);
lean_dec_ref(v_p_6079_);
return v_res_6080_;
}
}
LEAN_EXPORT uint8_t l_Lean_isPatternWithRef(lean_object* v_p_6081_){
_start:
{
lean_object* v___x_6082_; 
v___x_6082_ = l_Lean_patternWithRef_x3f(v_p_6081_);
if (lean_obj_tag(v___x_6082_) == 0)
{
uint8_t v___x_6083_; 
v___x_6083_ = 0;
return v___x_6083_;
}
else
{
uint8_t v___x_6084_; 
lean_dec_ref_known(v___x_6082_, 1);
v___x_6084_ = 1;
return v___x_6084_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isPatternWithRef___boxed(lean_object* v_p_6085_){
_start:
{
uint8_t v_res_6086_; lean_object* v_r_6087_; 
v_res_6086_ = l_Lean_isPatternWithRef(v_p_6085_);
lean_dec_ref(v_p_6085_);
v_r_6087_ = lean_box(v_res_6086_);
return v_r_6087_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPatternWithRef(lean_object* v_p_6088_, lean_object* v_stx_6089_){
_start:
{
lean_object* v___x_6090_; 
v___x_6090_ = l_Lean_patternWithRef_x3f(v_p_6088_);
if (lean_obj_tag(v___x_6090_) == 0)
{
lean_object* v___x_6091_; lean_object* v___x_6092_; lean_object* v___x_6093_; lean_object* v___x_6094_; lean_object* v___x_6095_; 
v___x_6091_ = l_Lean_KVMap_empty;
v___x_6092_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_patternRefAnnotationKey));
v___x_6093_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_6093_, 0, v_stx_6089_);
v___x_6094_ = l_Lean_KVMap_insert(v___x_6091_, v___x_6092_, v___x_6093_);
v___x_6095_ = l_Lean_Expr_mdata___override(v___x_6094_, v_p_6088_);
return v___x_6095_;
}
else
{
lean_dec_ref_known(v___x_6090_, 1);
lean_dec(v_stx_6089_);
return v_p_6088_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_patternAnnotation_x3f(lean_object* v_e_6096_){
_start:
{
lean_object* v___x_6097_; 
v___x_6097_ = l_Lean_inaccessible_x3f(v_e_6096_);
if (lean_obj_tag(v___x_6097_) == 1)
{
return v___x_6097_;
}
else
{
lean_object* v___x_6098_; 
lean_dec(v___x_6097_);
v___x_6098_ = l_Lean_patternWithRef_x3f(v_e_6096_);
if (lean_obj_tag(v___x_6098_) == 1)
{
lean_object* v_val_6099_; lean_object* v___x_6101_; uint8_t v_isShared_6102_; uint8_t v_isSharedCheck_6107_; 
v_val_6099_ = lean_ctor_get(v___x_6098_, 0);
v_isSharedCheck_6107_ = !lean_is_exclusive(v___x_6098_);
if (v_isSharedCheck_6107_ == 0)
{
v___x_6101_ = v___x_6098_;
v_isShared_6102_ = v_isSharedCheck_6107_;
goto v_resetjp_6100_;
}
else
{
lean_inc(v_val_6099_);
lean_dec(v___x_6098_);
v___x_6101_ = lean_box(0);
v_isShared_6102_ = v_isSharedCheck_6107_;
goto v_resetjp_6100_;
}
v_resetjp_6100_:
{
lean_object* v_snd_6103_; lean_object* v___x_6105_; 
v_snd_6103_ = lean_ctor_get(v_val_6099_, 1);
lean_inc(v_snd_6103_);
lean_dec(v_val_6099_);
if (v_isShared_6102_ == 0)
{
lean_ctor_set(v___x_6101_, 0, v_snd_6103_);
v___x_6105_ = v___x_6101_;
goto v_reusejp_6104_;
}
else
{
lean_object* v_reuseFailAlloc_6106_; 
v_reuseFailAlloc_6106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6106_, 0, v_snd_6103_);
v___x_6105_ = v_reuseFailAlloc_6106_;
goto v_reusejp_6104_;
}
v_reusejp_6104_:
{
return v___x_6105_;
}
}
}
else
{
lean_object* v___x_6108_; 
lean_dec(v___x_6098_);
v___x_6108_ = lean_box(0);
return v___x_6108_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_patternAnnotation_x3f___boxed(lean_object* v_e_6109_){
_start:
{
lean_object* v_res_6110_; 
v_res_6110_ = l_Lean_patternAnnotation_x3f(v_e_6109_);
lean_dec_ref(v_e_6109_);
return v_res_6110_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLHSGoalRaw(lean_object* v_e_6114_){
_start:
{
lean_object* v___x_6115_; lean_object* v___x_6116_; 
v___x_6115_ = ((lean_object*)(l_Lean_mkLHSGoalRaw___closed__1));
v___x_6116_ = l_Lean_mkAnnotation(v___x_6115_, v_e_6114_);
return v___x_6116_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLHSGoal_x3f(lean_object* v_e_6120_){
_start:
{
lean_object* v___x_6121_; lean_object* v___x_6122_; 
v___x_6121_ = ((lean_object*)(l_Lean_mkLHSGoalRaw___closed__1));
v___x_6122_ = l_Lean_annotation_x3f(v___x_6121_, v_e_6120_);
if (lean_obj_tag(v___x_6122_) == 0)
{
return v___x_6122_;
}
else
{
lean_object* v_val_6123_; lean_object* v___x_6125_; uint8_t v_isShared_6126_; uint8_t v_isSharedCheck_6136_; 
v_val_6123_ = lean_ctor_get(v___x_6122_, 0);
v_isSharedCheck_6136_ = !lean_is_exclusive(v___x_6122_);
if (v_isSharedCheck_6136_ == 0)
{
v___x_6125_ = v___x_6122_;
v_isShared_6126_ = v_isSharedCheck_6136_;
goto v_resetjp_6124_;
}
else
{
lean_inc(v_val_6123_);
lean_dec(v___x_6122_);
v___x_6125_ = lean_box(0);
v_isShared_6126_ = v_isSharedCheck_6136_;
goto v_resetjp_6124_;
}
v_resetjp_6124_:
{
lean_object* v___x_6127_; lean_object* v___x_6128_; uint8_t v___x_6129_; 
v___x_6127_ = ((lean_object*)(l_Lean_isLHSGoal_x3f___closed__1));
v___x_6128_ = lean_unsigned_to_nat(3u);
v___x_6129_ = l_Lean_Expr_isAppOfArity(v_val_6123_, v___x_6127_, v___x_6128_);
if (v___x_6129_ == 0)
{
lean_object* v___x_6130_; 
lean_del_object(v___x_6125_);
lean_dec(v_val_6123_);
v___x_6130_ = lean_box(0);
return v___x_6130_;
}
else
{
lean_object* v___x_6131_; lean_object* v___x_6132_; lean_object* v___x_6134_; 
v___x_6131_ = l_Lean_Expr_appFn_x21(v_val_6123_);
lean_dec(v_val_6123_);
v___x_6132_ = l_Lean_Expr_appArg_x21(v___x_6131_);
lean_dec_ref(v___x_6131_);
if (v_isShared_6126_ == 0)
{
lean_ctor_set(v___x_6125_, 0, v___x_6132_);
v___x_6134_ = v___x_6125_;
goto v_reusejp_6133_;
}
else
{
lean_object* v_reuseFailAlloc_6135_; 
v_reuseFailAlloc_6135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6135_, 0, v___x_6132_);
v___x_6134_ = v_reuseFailAlloc_6135_;
goto v_reusejp_6133_;
}
v_reusejp_6133_:
{
return v___x_6134_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLHSGoal_x3f___boxed(lean_object* v_e_6137_){
_start:
{
lean_object* v_res_6138_; 
v_res_6138_ = l_Lean_isLHSGoal_x3f(v_e_6137_);
lean_dec_ref(v_e_6137_);
return v_res_6138_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___redArg___lam__0(lean_object* v_toPure_6139_, lean_object* v_____do__lift_6140_){
_start:
{
lean_object* v___x_6141_; 
v___x_6141_ = lean_apply_2(v_toPure_6139_, lean_box(0), v_____do__lift_6140_);
return v___x_6141_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___redArg(lean_object* v_inst_6142_, lean_object* v_inst_6143_){
_start:
{
lean_object* v_toApplicative_6144_; lean_object* v_toBind_6145_; lean_object* v_toPure_6146_; lean_object* v___x_6147_; lean_object* v___f_6148_; lean_object* v___x_6149_; 
v_toApplicative_6144_ = lean_ctor_get(v_inst_6142_, 0);
v_toBind_6145_ = lean_ctor_get(v_inst_6142_, 1);
lean_inc(v_toBind_6145_);
v_toPure_6146_ = lean_ctor_get(v_toApplicative_6144_, 1);
lean_inc(v_toPure_6146_);
v___x_6147_ = l_Lean_mkFreshId___redArg(v_inst_6142_, v_inst_6143_);
v___f_6148_ = lean_alloc_closure((void*)(l_Lean_mkFreshFVarId___redArg___lam__0), 2, 1);
lean_closure_set(v___f_6148_, 0, v_toPure_6146_);
v___x_6149_ = lean_apply_4(v_toBind_6145_, lean_box(0), lean_box(0), v___x_6147_, v___f_6148_);
return v___x_6149_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId(lean_object* v_m_6150_, lean_object* v_inst_6151_, lean_object* v_inst_6152_){
_start:
{
lean_object* v___x_6153_; 
v___x_6153_ = l_Lean_mkFreshFVarId___redArg(v_inst_6151_, v_inst_6152_);
return v___x_6153_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshMVarId___redArg(lean_object* v_inst_6154_, lean_object* v_inst_6155_){
_start:
{
lean_object* v_toApplicative_6156_; lean_object* v_toBind_6157_; lean_object* v_toPure_6158_; lean_object* v___x_6159_; lean_object* v___f_6160_; lean_object* v___x_6161_; 
v_toApplicative_6156_ = lean_ctor_get(v_inst_6154_, 0);
v_toBind_6157_ = lean_ctor_get(v_inst_6154_, 1);
lean_inc(v_toBind_6157_);
v_toPure_6158_ = lean_ctor_get(v_toApplicative_6156_, 1);
lean_inc(v_toPure_6158_);
v___x_6159_ = l_Lean_mkFreshId___redArg(v_inst_6154_, v_inst_6155_);
v___f_6160_ = lean_alloc_closure((void*)(l_Lean_mkFreshFVarId___redArg___lam__0), 2, 1);
lean_closure_set(v___f_6160_, 0, v_toPure_6158_);
v___x_6161_ = lean_apply_4(v_toBind_6157_, lean_box(0), lean_box(0), v___x_6159_, v___f_6160_);
return v___x_6161_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshMVarId(lean_object* v_m_6162_, lean_object* v_inst_6163_, lean_object* v_inst_6164_){
_start:
{
lean_object* v___x_6165_; 
v___x_6165_ = l_Lean_mkFreshMVarId___redArg(v_inst_6163_, v_inst_6164_);
return v___x_6165_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshLMVarId___redArg(lean_object* v_inst_6166_, lean_object* v_inst_6167_){
_start:
{
lean_object* v_toApplicative_6168_; lean_object* v_toBind_6169_; lean_object* v_toPure_6170_; lean_object* v___x_6171_; lean_object* v___f_6172_; lean_object* v___x_6173_; 
v_toApplicative_6168_ = lean_ctor_get(v_inst_6166_, 0);
v_toBind_6169_ = lean_ctor_get(v_inst_6166_, 1);
lean_inc(v_toBind_6169_);
v_toPure_6170_ = lean_ctor_get(v_toApplicative_6168_, 1);
lean_inc(v_toPure_6170_);
v___x_6171_ = l_Lean_mkFreshId___redArg(v_inst_6166_, v_inst_6167_);
v___f_6172_ = lean_alloc_closure((void*)(l_Lean_mkFreshFVarId___redArg___lam__0), 2, 1);
lean_closure_set(v___f_6172_, 0, v_toPure_6170_);
v___x_6173_ = lean_apply_4(v_toBind_6169_, lean_box(0), lean_box(0), v___x_6171_, v___f_6172_);
return v___x_6173_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshLMVarId(lean_object* v_m_6174_, lean_object* v_inst_6175_, lean_object* v_inst_6176_){
_start:
{
lean_object* v___x_6177_; 
v___x_6177_ = l_Lean_mkFreshLMVarId___redArg(v_inst_6175_, v_inst_6176_);
return v___x_6177_;
}
}
static lean_object* _init_l_Lean_mkNot___closed__2(void){
_start:
{
lean_object* v___x_6181_; lean_object* v___x_6182_; lean_object* v___x_6183_; 
v___x_6181_ = lean_box(0);
v___x_6182_ = ((lean_object*)(l_Lean_mkNot___closed__1));
v___x_6183_ = l_Lean_Expr_const___override(v___x_6182_, v___x_6181_);
return v___x_6183_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNot(lean_object* v_p_6184_){
_start:
{
lean_object* v___x_6185_; lean_object* v___x_6186_; 
v___x_6185_ = lean_obj_once(&l_Lean_mkNot___closed__2, &l_Lean_mkNot___closed__2_once, _init_l_Lean_mkNot___closed__2);
v___x_6186_ = l_Lean_Expr_app___override(v___x_6185_, v_p_6184_);
return v___x_6186_;
}
}
static lean_object* _init_l_Lean_mkOr___closed__2(void){
_start:
{
lean_object* v___x_6190_; lean_object* v___x_6191_; lean_object* v___x_6192_; 
v___x_6190_ = lean_box(0);
v___x_6191_ = ((lean_object*)(l_Lean_mkOr___closed__1));
v___x_6192_ = l_Lean_Expr_const___override(v___x_6191_, v___x_6190_);
return v___x_6192_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkOr(lean_object* v_p_6193_, lean_object* v_q_6194_){
_start:
{
lean_object* v___x_6195_; lean_object* v___x_6196_; 
v___x_6195_ = lean_obj_once(&l_Lean_mkOr___closed__2, &l_Lean_mkOr___closed__2_once, _init_l_Lean_mkOr___closed__2);
v___x_6196_ = l_Lean_mkAppB(v___x_6195_, v_p_6193_, v_q_6194_);
return v___x_6196_;
}
}
static lean_object* _init_l_Lean_mkAnd___closed__2(void){
_start:
{
lean_object* v___x_6200_; lean_object* v___x_6201_; lean_object* v___x_6202_; 
v___x_6200_ = lean_box(0);
v___x_6201_ = ((lean_object*)(l_Lean_mkAnd___closed__1));
v___x_6202_ = l_Lean_Expr_const___override(v___x_6201_, v___x_6200_);
return v___x_6202_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAnd(lean_object* v_p_6203_, lean_object* v_q_6204_){
_start:
{
lean_object* v___x_6205_; lean_object* v___x_6206_; 
v___x_6205_ = lean_obj_once(&l_Lean_mkAnd___closed__2, &l_Lean_mkAnd___closed__2_once, _init_l_Lean_mkAnd___closed__2);
v___x_6206_ = l_Lean_mkAppB(v___x_6205_, v_p_6203_, v_q_6204_);
return v___x_6206_;
}
}
static lean_object* _init_l_Lean_mkAndN___closed__0(void){
_start:
{
lean_object* v___x_6207_; lean_object* v___x_6208_; lean_object* v___x_6209_; 
v___x_6207_ = lean_box(0);
v___x_6208_ = ((lean_object*)(l_Lean_Expr_isTrue___closed__1));
v___x_6209_ = l_Lean_Expr_const___override(v___x_6208_, v___x_6207_);
return v___x_6209_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAndN(lean_object* v_x_6210_){
_start:
{
if (lean_obj_tag(v_x_6210_) == 0)
{
lean_object* v___x_6211_; 
v___x_6211_ = lean_obj_once(&l_Lean_mkAndN___closed__0, &l_Lean_mkAndN___closed__0_once, _init_l_Lean_mkAndN___closed__0);
return v___x_6211_;
}
else
{
lean_object* v_tail_6212_; 
v_tail_6212_ = lean_ctor_get(v_x_6210_, 1);
if (lean_obj_tag(v_tail_6212_) == 0)
{
lean_object* v_head_6213_; 
v_head_6213_ = lean_ctor_get(v_x_6210_, 0);
lean_inc(v_head_6213_);
lean_dec_ref_known(v_x_6210_, 2);
return v_head_6213_;
}
else
{
lean_object* v_head_6214_; lean_object* v___x_6215_; lean_object* v___x_6216_; 
lean_inc(v_tail_6212_);
v_head_6214_ = lean_ctor_get(v_x_6210_, 0);
lean_inc(v_head_6214_);
lean_dec_ref_known(v_x_6210_, 2);
v___x_6215_ = l_Lean_mkAndN(v_tail_6212_);
v___x_6216_ = l_Lean_mkAnd(v_head_6214_, v___x_6215_);
return v___x_6216_;
}
}
}
}
static lean_object* _init_l_Lean_mkEM___closed__3(void){
_start:
{
lean_object* v___x_6222_; lean_object* v___x_6223_; lean_object* v___x_6224_; 
v___x_6222_ = lean_box(0);
v___x_6223_ = ((lean_object*)(l_Lean_mkEM___closed__2));
v___x_6224_ = l_Lean_Expr_const___override(v___x_6223_, v___x_6222_);
return v___x_6224_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkEM(lean_object* v_p_6225_){
_start:
{
lean_object* v___x_6226_; lean_object* v___x_6227_; 
v___x_6226_ = lean_obj_once(&l_Lean_mkEM___closed__3, &l_Lean_mkEM___closed__3_once, _init_l_Lean_mkEM___closed__3);
v___x_6227_ = l_Lean_Expr_app___override(v___x_6226_, v_p_6225_);
return v___x_6227_;
}
}
static lean_object* _init_l_Lean_mkIff___closed__2(void){
_start:
{
lean_object* v___x_6231_; lean_object* v___x_6232_; lean_object* v___x_6233_; 
v___x_6231_ = lean_box(0);
v___x_6232_ = ((lean_object*)(l_Lean_mkIff___closed__1));
v___x_6233_ = l_Lean_Expr_const___override(v___x_6232_, v___x_6231_);
return v___x_6233_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIff(lean_object* v_p_6234_, lean_object* v_q_6235_){
_start:
{
lean_object* v___x_6236_; lean_object* v___x_6237_; 
v___x_6236_ = lean_obj_once(&l_Lean_mkIff___closed__2, &l_Lean_mkIff___closed__2_once, _init_l_Lean_mkIff___closed__2);
v___x_6237_ = l_Lean_mkAppB(v___x_6236_, v_p_6234_, v_q_6235_);
return v___x_6237_;
}
}
static lean_object* _init_l_Lean_Nat_mkType(void){
_start:
{
lean_object* v___x_6238_; 
v___x_6238_ = lean_obj_once(&l_Lean_Literal_type___closed__2, &l_Lean_Literal_type___closed__2_once, _init_l_Lean_Literal_type___closed__2);
return v___x_6238_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstAdd___closed__2(void){
_start:
{
lean_object* v___x_6242_; lean_object* v___x_6243_; lean_object* v___x_6244_; 
v___x_6242_ = lean_box(0);
v___x_6243_ = ((lean_object*)(l_Lean_Nat_mkInstAdd___closed__1));
v___x_6244_ = l_Lean_Expr_const___override(v___x_6243_, v___x_6242_);
return v___x_6244_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstAdd(void){
_start:
{
lean_object* v___x_6245_; 
v___x_6245_ = lean_obj_once(&l_Lean_Nat_mkInstAdd___closed__2, &l_Lean_Nat_mkInstAdd___closed__2_once, _init_l_Lean_Nat_mkInstAdd___closed__2);
return v___x_6245_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHAdd___closed__2(void){
_start:
{
lean_object* v___x_6249_; lean_object* v___x_6250_; lean_object* v___x_6251_; 
v___x_6249_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6250_ = ((lean_object*)(l_Lean_Nat_mkInstHAdd___closed__1));
v___x_6251_ = l_Lean_Expr_const___override(v___x_6250_, v___x_6249_);
return v___x_6251_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHAdd___closed__3(void){
_start:
{
lean_object* v___x_6252_; lean_object* v___x_6253_; lean_object* v___x_6254_; lean_object* v___x_6255_; 
v___x_6252_ = l_Lean_Nat_mkInstAdd;
v___x_6253_ = l_Lean_Nat_mkType;
v___x_6254_ = lean_obj_once(&l_Lean_Nat_mkInstHAdd___closed__2, &l_Lean_Nat_mkInstHAdd___closed__2_once, _init_l_Lean_Nat_mkInstHAdd___closed__2);
v___x_6255_ = l_Lean_mkAppB(v___x_6254_, v___x_6253_, v___x_6252_);
return v___x_6255_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHAdd(void){
_start:
{
lean_object* v___x_6256_; 
v___x_6256_ = lean_obj_once(&l_Lean_Nat_mkInstHAdd___closed__3, &l_Lean_Nat_mkInstHAdd___closed__3_once, _init_l_Lean_Nat_mkInstHAdd___closed__3);
return v___x_6256_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstSub___closed__2(void){
_start:
{
lean_object* v___x_6260_; lean_object* v___x_6261_; lean_object* v___x_6262_; 
v___x_6260_ = lean_box(0);
v___x_6261_ = ((lean_object*)(l_Lean_Nat_mkInstSub___closed__1));
v___x_6262_ = l_Lean_Expr_const___override(v___x_6261_, v___x_6260_);
return v___x_6262_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstSub(void){
_start:
{
lean_object* v___x_6263_; 
v___x_6263_ = lean_obj_once(&l_Lean_Nat_mkInstSub___closed__2, &l_Lean_Nat_mkInstSub___closed__2_once, _init_l_Lean_Nat_mkInstSub___closed__2);
return v___x_6263_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHSub___closed__2(void){
_start:
{
lean_object* v___x_6267_; lean_object* v___x_6268_; lean_object* v___x_6269_; 
v___x_6267_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6268_ = ((lean_object*)(l_Lean_Nat_mkInstHSub___closed__1));
v___x_6269_ = l_Lean_Expr_const___override(v___x_6268_, v___x_6267_);
return v___x_6269_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHSub___closed__3(void){
_start:
{
lean_object* v___x_6270_; lean_object* v___x_6271_; lean_object* v___x_6272_; lean_object* v___x_6273_; 
v___x_6270_ = l_Lean_Nat_mkInstSub;
v___x_6271_ = l_Lean_Nat_mkType;
v___x_6272_ = lean_obj_once(&l_Lean_Nat_mkInstHSub___closed__2, &l_Lean_Nat_mkInstHSub___closed__2_once, _init_l_Lean_Nat_mkInstHSub___closed__2);
v___x_6273_ = l_Lean_mkAppB(v___x_6272_, v___x_6271_, v___x_6270_);
return v___x_6273_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHSub(void){
_start:
{
lean_object* v___x_6274_; 
v___x_6274_ = lean_obj_once(&l_Lean_Nat_mkInstHSub___closed__3, &l_Lean_Nat_mkInstHSub___closed__3_once, _init_l_Lean_Nat_mkInstHSub___closed__3);
return v___x_6274_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMul___closed__2(void){
_start:
{
lean_object* v___x_6278_; lean_object* v___x_6279_; lean_object* v___x_6280_; 
v___x_6278_ = lean_box(0);
v___x_6279_ = ((lean_object*)(l_Lean_Nat_mkInstMul___closed__1));
v___x_6280_ = l_Lean_Expr_const___override(v___x_6279_, v___x_6278_);
return v___x_6280_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMul(void){
_start:
{
lean_object* v___x_6281_; 
v___x_6281_ = lean_obj_once(&l_Lean_Nat_mkInstMul___closed__2, &l_Lean_Nat_mkInstMul___closed__2_once, _init_l_Lean_Nat_mkInstMul___closed__2);
return v___x_6281_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMul___closed__2(void){
_start:
{
lean_object* v___x_6285_; lean_object* v___x_6286_; lean_object* v___x_6287_; 
v___x_6285_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6286_ = ((lean_object*)(l_Lean_Nat_mkInstHMul___closed__1));
v___x_6287_ = l_Lean_Expr_const___override(v___x_6286_, v___x_6285_);
return v___x_6287_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMul___closed__3(void){
_start:
{
lean_object* v___x_6288_; lean_object* v___x_6289_; lean_object* v___x_6290_; lean_object* v___x_6291_; 
v___x_6288_ = l_Lean_Nat_mkInstMul;
v___x_6289_ = l_Lean_Nat_mkType;
v___x_6290_ = lean_obj_once(&l_Lean_Nat_mkInstHMul___closed__2, &l_Lean_Nat_mkInstHMul___closed__2_once, _init_l_Lean_Nat_mkInstHMul___closed__2);
v___x_6291_ = l_Lean_mkAppB(v___x_6290_, v___x_6289_, v___x_6288_);
return v___x_6291_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMul(void){
_start:
{
lean_object* v___x_6292_; 
v___x_6292_ = lean_obj_once(&l_Lean_Nat_mkInstHMul___closed__3, &l_Lean_Nat_mkInstHMul___closed__3_once, _init_l_Lean_Nat_mkInstHMul___closed__3);
return v___x_6292_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstDiv___closed__2(void){
_start:
{
lean_object* v___x_6297_; lean_object* v___x_6298_; lean_object* v___x_6299_; 
v___x_6297_ = lean_box(0);
v___x_6298_ = ((lean_object*)(l_Lean_Nat_mkInstDiv___closed__1));
v___x_6299_ = l_Lean_Expr_const___override(v___x_6298_, v___x_6297_);
return v___x_6299_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstDiv(void){
_start:
{
lean_object* v___x_6300_; 
v___x_6300_ = lean_obj_once(&l_Lean_Nat_mkInstDiv___closed__2, &l_Lean_Nat_mkInstDiv___closed__2_once, _init_l_Lean_Nat_mkInstDiv___closed__2);
return v___x_6300_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHDiv___closed__2(void){
_start:
{
lean_object* v___x_6304_; lean_object* v___x_6305_; lean_object* v___x_6306_; 
v___x_6304_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6305_ = ((lean_object*)(l_Lean_Nat_mkInstHDiv___closed__1));
v___x_6306_ = l_Lean_Expr_const___override(v___x_6305_, v___x_6304_);
return v___x_6306_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHDiv___closed__3(void){
_start:
{
lean_object* v___x_6307_; lean_object* v___x_6308_; lean_object* v___x_6309_; lean_object* v___x_6310_; 
v___x_6307_ = l_Lean_Nat_mkInstDiv;
v___x_6308_ = l_Lean_Nat_mkType;
v___x_6309_ = lean_obj_once(&l_Lean_Nat_mkInstHDiv___closed__2, &l_Lean_Nat_mkInstHDiv___closed__2_once, _init_l_Lean_Nat_mkInstHDiv___closed__2);
v___x_6310_ = l_Lean_mkAppB(v___x_6309_, v___x_6308_, v___x_6307_);
return v___x_6310_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHDiv(void){
_start:
{
lean_object* v___x_6311_; 
v___x_6311_ = lean_obj_once(&l_Lean_Nat_mkInstHDiv___closed__3, &l_Lean_Nat_mkInstHDiv___closed__3_once, _init_l_Lean_Nat_mkInstHDiv___closed__3);
return v___x_6311_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMod___closed__2(void){
_start:
{
lean_object* v___x_6316_; lean_object* v___x_6317_; lean_object* v___x_6318_; 
v___x_6316_ = lean_box(0);
v___x_6317_ = ((lean_object*)(l_Lean_Nat_mkInstMod___closed__1));
v___x_6318_ = l_Lean_Expr_const___override(v___x_6317_, v___x_6316_);
return v___x_6318_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMod(void){
_start:
{
lean_object* v___x_6319_; 
v___x_6319_ = lean_obj_once(&l_Lean_Nat_mkInstMod___closed__2, &l_Lean_Nat_mkInstMod___closed__2_once, _init_l_Lean_Nat_mkInstMod___closed__2);
return v___x_6319_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMod___closed__2(void){
_start:
{
lean_object* v___x_6323_; lean_object* v___x_6324_; lean_object* v___x_6325_; 
v___x_6323_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6324_ = ((lean_object*)(l_Lean_Nat_mkInstHMod___closed__1));
v___x_6325_ = l_Lean_Expr_const___override(v___x_6324_, v___x_6323_);
return v___x_6325_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMod___closed__3(void){
_start:
{
lean_object* v___x_6326_; lean_object* v___x_6327_; lean_object* v___x_6328_; lean_object* v___x_6329_; 
v___x_6326_ = l_Lean_Nat_mkInstMod;
v___x_6327_ = l_Lean_Nat_mkType;
v___x_6328_ = lean_obj_once(&l_Lean_Nat_mkInstHMod___closed__2, &l_Lean_Nat_mkInstHMod___closed__2_once, _init_l_Lean_Nat_mkInstHMod___closed__2);
v___x_6329_ = l_Lean_mkAppB(v___x_6328_, v___x_6327_, v___x_6326_);
return v___x_6329_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMod(void){
_start:
{
lean_object* v___x_6330_; 
v___x_6330_ = lean_obj_once(&l_Lean_Nat_mkInstHMod___closed__3, &l_Lean_Nat_mkInstHMod___closed__3_once, _init_l_Lean_Nat_mkInstHMod___closed__3);
return v___x_6330_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstNatPow___closed__2(void){
_start:
{
lean_object* v___x_6334_; lean_object* v___x_6335_; lean_object* v___x_6336_; 
v___x_6334_ = lean_box(0);
v___x_6335_ = ((lean_object*)(l_Lean_Nat_mkInstNatPow___closed__1));
v___x_6336_ = l_Lean_Expr_const___override(v___x_6335_, v___x_6334_);
return v___x_6336_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstNatPow(void){
_start:
{
lean_object* v___x_6337_; 
v___x_6337_ = lean_obj_once(&l_Lean_Nat_mkInstNatPow___closed__2, &l_Lean_Nat_mkInstNatPow___closed__2_once, _init_l_Lean_Nat_mkInstNatPow___closed__2);
return v___x_6337_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstPow___closed__2(void){
_start:
{
lean_object* v___x_6341_; lean_object* v___x_6342_; lean_object* v___x_6343_; 
v___x_6341_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6342_ = ((lean_object*)(l_Lean_Nat_mkInstPow___closed__1));
v___x_6343_ = l_Lean_Expr_const___override(v___x_6342_, v___x_6341_);
return v___x_6343_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstPow___closed__3(void){
_start:
{
lean_object* v___x_6344_; lean_object* v___x_6345_; lean_object* v___x_6346_; lean_object* v___x_6347_; 
v___x_6344_ = l_Lean_Nat_mkInstNatPow;
v___x_6345_ = l_Lean_Nat_mkType;
v___x_6346_ = lean_obj_once(&l_Lean_Nat_mkInstPow___closed__2, &l_Lean_Nat_mkInstPow___closed__2_once, _init_l_Lean_Nat_mkInstPow___closed__2);
v___x_6347_ = l_Lean_mkAppB(v___x_6346_, v___x_6345_, v___x_6344_);
return v___x_6347_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstPow(void){
_start:
{
lean_object* v___x_6348_; 
v___x_6348_ = lean_obj_once(&l_Lean_Nat_mkInstPow___closed__3, &l_Lean_Nat_mkInstPow___closed__3_once, _init_l_Lean_Nat_mkInstPow___closed__3);
return v___x_6348_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHPow___closed__3(void){
_start:
{
lean_object* v___x_6355_; lean_object* v___x_6356_; lean_object* v___x_6357_; 
v___x_6355_ = ((lean_object*)(l_Lean_Nat_mkInstHPow___closed__2));
v___x_6356_ = ((lean_object*)(l_Lean_Nat_mkInstHPow___closed__1));
v___x_6357_ = l_Lean_Expr_const___override(v___x_6356_, v___x_6355_);
return v___x_6357_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHPow___closed__4(void){
_start:
{
lean_object* v___x_6358_; lean_object* v___x_6359_; lean_object* v___x_6360_; lean_object* v___x_6361_; 
v___x_6358_ = l_Lean_Nat_mkInstPow;
v___x_6359_ = l_Lean_Nat_mkType;
v___x_6360_ = lean_obj_once(&l_Lean_Nat_mkInstHPow___closed__3, &l_Lean_Nat_mkInstHPow___closed__3_once, _init_l_Lean_Nat_mkInstHPow___closed__3);
v___x_6361_ = l_Lean_mkApp3(v___x_6360_, v___x_6359_, v___x_6359_, v___x_6358_);
return v___x_6361_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHPow(void){
_start:
{
lean_object* v___x_6362_; 
v___x_6362_ = lean_obj_once(&l_Lean_Nat_mkInstHPow___closed__4, &l_Lean_Nat_mkInstHPow___closed__4_once, _init_l_Lean_Nat_mkInstHPow___closed__4);
return v___x_6362_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLT___closed__2(void){
_start:
{
lean_object* v___x_6366_; lean_object* v___x_6367_; lean_object* v___x_6368_; 
v___x_6366_ = lean_box(0);
v___x_6367_ = ((lean_object*)(l_Lean_Nat_mkInstLT___closed__1));
v___x_6368_ = l_Lean_Expr_const___override(v___x_6367_, v___x_6366_);
return v___x_6368_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLT(void){
_start:
{
lean_object* v___x_6369_; 
v___x_6369_ = lean_obj_once(&l_Lean_Nat_mkInstLT___closed__2, &l_Lean_Nat_mkInstLT___closed__2_once, _init_l_Lean_Nat_mkInstLT___closed__2);
return v___x_6369_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLE___closed__2(void){
_start:
{
lean_object* v___x_6373_; lean_object* v___x_6374_; lean_object* v___x_6375_; 
v___x_6373_ = lean_box(0);
v___x_6374_ = ((lean_object*)(l_Lean_Nat_mkInstLE___closed__1));
v___x_6375_ = l_Lean_Expr_const___override(v___x_6374_, v___x_6373_);
return v___x_6375_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLE(void){
_start:
{
lean_object* v___x_6376_; 
v___x_6376_ = lean_obj_once(&l_Lean_Nat_mkInstLE___closed__2, &l_Lean_Nat_mkInstLE___closed__2_once, _init_l_Lean_Nat_mkInstLE___closed__2);
return v___x_6376_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3(void){
_start:
{
lean_object* v___x_6382_; lean_object* v___x_6383_; 
v___x_6382_ = lean_unsigned_to_nat(0u);
v___x_6383_ = l_Lean_Level_ofNat(v___x_6382_);
return v___x_6383_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4(void){
_start:
{
lean_object* v___x_6384_; lean_object* v___x_6385_; lean_object* v___x_6386_; 
v___x_6384_ = lean_box(0);
v___x_6385_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6386_, 0, v___x_6385_);
lean_ctor_set(v___x_6386_, 1, v___x_6384_);
return v___x_6386_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__5(void){
_start:
{
lean_object* v___x_6387_; lean_object* v___x_6388_; lean_object* v___x_6389_; 
v___x_6387_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6388_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6389_, 0, v___x_6388_);
lean_ctor_set(v___x_6389_, 1, v___x_6387_);
return v___x_6389_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6(void){
_start:
{
lean_object* v___x_6390_; lean_object* v___x_6391_; lean_object* v___x_6392_; 
v___x_6390_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__5, &l___private_Lean_Expr_0__Lean_natAddFn___closed__5_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__5);
v___x_6391_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6392_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6392_, 0, v___x_6391_);
lean_ctor_set(v___x_6392_, 1, v___x_6390_);
return v___x_6392_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__7(void){
_start:
{
lean_object* v___x_6393_; lean_object* v___x_6394_; lean_object* v___x_6395_; 
v___x_6393_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6394_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natAddFn___closed__2));
v___x_6395_ = l_Lean_Expr_const___override(v___x_6394_, v___x_6393_);
return v___x_6395_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__8(void){
_start:
{
lean_object* v___x_6396_; lean_object* v___x_6397_; lean_object* v___x_6398_; lean_object* v___x_6399_; 
v___x_6396_ = l_Lean_Nat_mkInstHAdd;
v___x_6397_ = l_Lean_Nat_mkType;
v___x_6398_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__7, &l___private_Lean_Expr_0__Lean_natAddFn___closed__7_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__7);
v___x_6399_ = l_Lean_mkApp4(v___x_6398_, v___x_6397_, v___x_6397_, v___x_6397_, v___x_6396_);
return v___x_6399_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn(void){
_start:
{
lean_object* v___x_6400_; 
v___x_6400_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__8, &l___private_Lean_Expr_0__Lean_natAddFn___closed__8_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__8);
return v___x_6400_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__3(void){
_start:
{
lean_object* v___x_6406_; lean_object* v___x_6407_; lean_object* v___x_6408_; 
v___x_6406_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6407_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natSubFn___closed__2));
v___x_6408_ = l_Lean_Expr_const___override(v___x_6407_, v___x_6406_);
return v___x_6408_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__4(void){
_start:
{
lean_object* v___x_6409_; lean_object* v___x_6410_; lean_object* v___x_6411_; lean_object* v___x_6412_; 
v___x_6409_ = l_Lean_Nat_mkInstHSub;
v___x_6410_ = l_Lean_Nat_mkType;
v___x_6411_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natSubFn___closed__3, &l___private_Lean_Expr_0__Lean_natSubFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__3);
v___x_6412_ = l_Lean_mkApp4(v___x_6411_, v___x_6410_, v___x_6410_, v___x_6410_, v___x_6409_);
return v___x_6412_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natSubFn(void){
_start:
{
lean_object* v___x_6413_; 
v___x_6413_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natSubFn___closed__4, &l___private_Lean_Expr_0__Lean_natSubFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__4);
return v___x_6413_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__3(void){
_start:
{
lean_object* v___x_6419_; lean_object* v___x_6420_; lean_object* v___x_6421_; 
v___x_6419_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6420_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natMulFn___closed__2));
v___x_6421_ = l_Lean_Expr_const___override(v___x_6420_, v___x_6419_);
return v___x_6421_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__4(void){
_start:
{
lean_object* v___x_6422_; lean_object* v___x_6423_; lean_object* v___x_6424_; lean_object* v___x_6425_; 
v___x_6422_ = l_Lean_Nat_mkInstHMul;
v___x_6423_ = l_Lean_Nat_mkType;
v___x_6424_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natMulFn___closed__3, &l___private_Lean_Expr_0__Lean_natMulFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__3);
v___x_6425_ = l_Lean_mkApp4(v___x_6424_, v___x_6423_, v___x_6423_, v___x_6423_, v___x_6422_);
return v___x_6425_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natMulFn(void){
_start:
{
lean_object* v___x_6426_; 
v___x_6426_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natMulFn___closed__4, &l___private_Lean_Expr_0__Lean_natMulFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__4);
return v___x_6426_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__3(void){
_start:
{
lean_object* v___x_6432_; lean_object* v___x_6433_; lean_object* v___x_6434_; 
v___x_6432_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6433_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natPowFn___closed__2));
v___x_6434_ = l_Lean_Expr_const___override(v___x_6433_, v___x_6432_);
return v___x_6434_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__4(void){
_start:
{
lean_object* v___x_6435_; lean_object* v___x_6436_; lean_object* v___x_6437_; lean_object* v___x_6438_; 
v___x_6435_ = l_Lean_Nat_mkInstHPow;
v___x_6436_ = l_Lean_Nat_mkType;
v___x_6437_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natPowFn___closed__3, &l___private_Lean_Expr_0__Lean_natPowFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__3);
v___x_6438_ = l_Lean_mkApp4(v___x_6437_, v___x_6436_, v___x_6436_, v___x_6436_, v___x_6435_);
return v___x_6438_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natPowFn(void){
_start:
{
lean_object* v___x_6439_; 
v___x_6439_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natPowFn___closed__4, &l___private_Lean_Expr_0__Lean_natPowFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__4);
return v___x_6439_;
}
}
static lean_object* _init_l_Lean_mkNatSucc___closed__2(void){
_start:
{
lean_object* v___x_6444_; lean_object* v___x_6445_; lean_object* v___x_6446_; 
v___x_6444_ = lean_box(0);
v___x_6445_ = ((lean_object*)(l_Lean_mkNatSucc___closed__1));
v___x_6446_ = l_Lean_Expr_const___override(v___x_6445_, v___x_6444_);
return v___x_6446_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatSucc(lean_object* v_a_6447_){
_start:
{
lean_object* v___x_6448_; lean_object* v___x_6449_; 
v___x_6448_ = lean_obj_once(&l_Lean_mkNatSucc___closed__2, &l_Lean_mkNatSucc___closed__2_once, _init_l_Lean_mkNatSucc___closed__2);
v___x_6449_ = l_Lean_Expr_app___override(v___x_6448_, v_a_6447_);
return v___x_6449_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatAdd(lean_object* v_a_6450_, lean_object* v_b_6451_){
_start:
{
lean_object* v___x_6452_; lean_object* v___x_6453_; 
v___x_6452_ = l___private_Lean_Expr_0__Lean_natAddFn;
v___x_6453_ = l_Lean_mkAppB(v___x_6452_, v_a_6450_, v_b_6451_);
return v___x_6453_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatSub(lean_object* v_a_6454_, lean_object* v_b_6455_){
_start:
{
lean_object* v___x_6456_; lean_object* v___x_6457_; 
v___x_6456_ = l___private_Lean_Expr_0__Lean_natSubFn;
v___x_6457_ = l_Lean_mkAppB(v___x_6456_, v_a_6454_, v_b_6455_);
return v___x_6457_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatMul(lean_object* v_a_6458_, lean_object* v_b_6459_){
_start:
{
lean_object* v___x_6460_; lean_object* v___x_6461_; 
v___x_6460_ = l___private_Lean_Expr_0__Lean_natMulFn;
v___x_6461_ = l_Lean_mkAppB(v___x_6460_, v_a_6458_, v_b_6459_);
return v___x_6461_;
}
}
static lean_object* _init_l_Lean_mkNatDiv___closed__3(void){
_start:
{
lean_object* v___x_6467_; lean_object* v___x_6468_; lean_object* v___x_6469_; 
v___x_6467_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6468_ = ((lean_object*)(l_Lean_mkNatDiv___closed__2));
v___x_6469_ = l_Lean_Expr_const___override(v___x_6468_, v___x_6467_);
return v___x_6469_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatDiv(lean_object* v_a_6470_, lean_object* v_b_6471_){
_start:
{
lean_object* v___x_6472_; lean_object* v___x_6473_; lean_object* v___x_6474_; lean_object* v___x_6475_; 
v___x_6472_ = lean_obj_once(&l_Lean_mkNatDiv___closed__3, &l_Lean_mkNatDiv___closed__3_once, _init_l_Lean_mkNatDiv___closed__3);
v___x_6473_ = l_Lean_Nat_mkType;
v___x_6474_ = l_Lean_Nat_mkInstHDiv;
v___x_6475_ = l_Lean_mkApp6(v___x_6472_, v___x_6473_, v___x_6473_, v___x_6473_, v___x_6474_, v_a_6470_, v_b_6471_);
return v___x_6475_;
}
}
static lean_object* _init_l_Lean_mkNatMod___closed__3(void){
_start:
{
lean_object* v___x_6481_; lean_object* v___x_6482_; lean_object* v___x_6483_; 
v___x_6481_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6482_ = ((lean_object*)(l_Lean_mkNatMod___closed__2));
v___x_6483_ = l_Lean_Expr_const___override(v___x_6482_, v___x_6481_);
return v___x_6483_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatMod(lean_object* v_a_6484_, lean_object* v_b_6485_){
_start:
{
lean_object* v___x_6486_; lean_object* v___x_6487_; lean_object* v___x_6488_; lean_object* v___x_6489_; 
v___x_6486_ = lean_obj_once(&l_Lean_mkNatMod___closed__3, &l_Lean_mkNatMod___closed__3_once, _init_l_Lean_mkNatMod___closed__3);
v___x_6487_ = l_Lean_Nat_mkType;
v___x_6488_ = l_Lean_Nat_mkInstHMod;
v___x_6489_ = l_Lean_mkApp6(v___x_6486_, v___x_6487_, v___x_6487_, v___x_6487_, v___x_6488_, v_a_6484_, v_b_6485_);
return v___x_6489_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatPow(lean_object* v_a_6490_, lean_object* v_b_6491_){
_start:
{
lean_object* v___x_6492_; lean_object* v___x_6493_; 
v___x_6492_ = l___private_Lean_Expr_0__Lean_natPowFn;
v___x_6493_ = l_Lean_mkAppB(v___x_6492_, v_a_6490_, v_b_6491_);
return v___x_6493_;
}
}
LEAN_EXPORT lean_object* l_Lean_bootstrapRelationExpr(lean_object* v_e_6512_){
_start:
{
uint8_t v___x_6513_; 
v___x_6513_ = l_Lean_bootstrapUppercaseRelations;
if (v___x_6513_ == 0)
{
return v_e_6512_;
}
else
{
lean_object* v___x_6514_; 
v___x_6514_ = l_Lean_Expr_getAppFn(v_e_6512_);
if (lean_obj_tag(v___x_6514_) == 4)
{
lean_object* v_declName_6515_; lean_object* v_us_6516_; lean_object* v___y_6518_; 
v_declName_6515_ = lean_ctor_get(v___x_6514_, 0);
lean_inc(v_declName_6515_);
v_us_6516_ = lean_ctor_get(v___x_6514_, 1);
lean_inc(v_us_6516_);
lean_dec_ref_known(v___x_6514_, 2);
if (lean_obj_tag(v_declName_6515_) == 1)
{
lean_object* v_pre_6522_; 
v_pre_6522_ = lean_ctor_get(v_declName_6515_, 0);
if (lean_obj_tag(v_pre_6522_) == 1)
{
lean_object* v_pre_6523_; 
v_pre_6523_ = lean_ctor_get(v_pre_6522_, 0);
if (lean_obj_tag(v_pre_6523_) == 0)
{
lean_object* v_str_6524_; lean_object* v_str_6525_; lean_object* v___x_6526_; uint8_t v___x_6527_; 
v_str_6524_ = lean_ctor_get(v_declName_6515_, 1);
v_str_6525_ = lean_ctor_get(v_pre_6522_, 1);
v___x_6526_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__0));
v___x_6527_ = lean_string_dec_eq(v_str_6525_, v___x_6526_);
if (v___x_6527_ == 0)
{
lean_object* v___x_6528_; uint8_t v___x_6529_; 
v___x_6528_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__1));
v___x_6529_ = lean_string_dec_eq(v_str_6525_, v___x_6528_);
if (v___x_6529_ == 0)
{
lean_object* v___x_6530_; uint8_t v___x_6531_; 
v___x_6530_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__2));
v___x_6531_ = lean_string_dec_eq(v_str_6525_, v___x_6530_);
if (v___x_6531_ == 0)
{
lean_object* v___x_6532_; uint8_t v___x_6533_; 
v___x_6532_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__3));
v___x_6533_ = lean_string_dec_eq(v_str_6525_, v___x_6532_);
if (v___x_6533_ == 0)
{
lean_object* v___x_6534_; uint8_t v___x_6535_; 
v___x_6534_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__4));
v___x_6535_ = lean_string_dec_eq(v_str_6525_, v___x_6534_);
if (v___x_6535_ == 0)
{
lean_object* v___x_6536_; uint8_t v___x_6537_; 
v___x_6536_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__5));
v___x_6537_ = lean_string_dec_eq(v_str_6525_, v___x_6536_);
if (v___x_6537_ == 0)
{
lean_inc_ref(v_declName_6515_);
v___y_6518_ = v_declName_6515_;
goto v___jp_6517_;
}
else
{
lean_object* v___x_6538_; uint8_t v___x_6539_; 
v___x_6538_ = ((lean_object*)(l_Lean_bootstrapRelationName___closed__11));
v___x_6539_ = lean_string_dec_eq(v_str_6524_, v___x_6538_);
if (v___x_6539_ == 0)
{
lean_inc_ref(v_declName_6515_);
v___y_6518_ = v_declName_6515_;
goto v___jp_6517_;
}
else
{
lean_object* v___x_6540_; 
v___x_6540_ = ((lean_object*)(l_Lean_bootstrapRelationExpr___closed__0));
v___y_6518_ = v___x_6540_;
goto v___jp_6517_;
}
}
}
else
{
uint8_t v___x_6541_; 
v___x_6541_ = lean_string_dec_eq(v_str_6524_, v___x_6534_);
if (v___x_6541_ == 0)
{
lean_inc_ref(v_declName_6515_);
v___y_6518_ = v_declName_6515_;
goto v___jp_6517_;
}
else
{
lean_object* v___x_6542_; 
v___x_6542_ = ((lean_object*)(l_Lean_bootstrapRelationExpr___closed__1));
v___y_6518_ = v___x_6542_;
goto v___jp_6517_;
}
}
}
else
{
uint8_t v___x_6543_; 
v___x_6543_ = lean_string_dec_eq(v_str_6524_, v___x_6532_);
if (v___x_6543_ == 0)
{
lean_inc_ref(v_declName_6515_);
v___y_6518_ = v_declName_6515_;
goto v___jp_6517_;
}
else
{
lean_object* v___x_6544_; 
v___x_6544_ = ((lean_object*)(l_Lean_bootstrapRelationExpr___closed__2));
v___y_6518_ = v___x_6544_;
goto v___jp_6517_;
}
}
}
else
{
uint8_t v___x_6545_; 
v___x_6545_ = lean_string_dec_eq(v_str_6524_, v___x_6530_);
if (v___x_6545_ == 0)
{
lean_inc_ref(v_declName_6515_);
v___y_6518_ = v_declName_6515_;
goto v___jp_6517_;
}
else
{
lean_object* v___x_6546_; 
v___x_6546_ = ((lean_object*)(l_Lean_bootstrapRelationExpr___closed__3));
v___y_6518_ = v___x_6546_;
goto v___jp_6517_;
}
}
}
else
{
uint8_t v___x_6547_; 
v___x_6547_ = lean_string_dec_eq(v_str_6524_, v___x_6528_);
if (v___x_6547_ == 0)
{
lean_inc_ref(v_declName_6515_);
v___y_6518_ = v_declName_6515_;
goto v___jp_6517_;
}
else
{
lean_object* v___x_6548_; 
v___x_6548_ = ((lean_object*)(l_Lean_bootstrapRelationExpr___closed__4));
v___y_6518_ = v___x_6548_;
goto v___jp_6517_;
}
}
}
else
{
uint8_t v___x_6549_; 
v___x_6549_ = lean_string_dec_eq(v_str_6524_, v___x_6526_);
if (v___x_6549_ == 0)
{
lean_inc_ref(v_declName_6515_);
v___y_6518_ = v_declName_6515_;
goto v___jp_6517_;
}
else
{
lean_object* v___x_6550_; 
v___x_6550_ = ((lean_object*)(l_Lean_bootstrapRelationExpr___closed__5));
v___y_6518_ = v___x_6550_;
goto v___jp_6517_;
}
}
}
else
{
lean_inc_ref(v_declName_6515_);
v___y_6518_ = v_declName_6515_;
goto v___jp_6517_;
}
}
else
{
lean_inc_ref(v_declName_6515_);
v___y_6518_ = v_declName_6515_;
goto v___jp_6517_;
}
}
else
{
lean_inc(v_declName_6515_);
v___y_6518_ = v_declName_6515_;
goto v___jp_6517_;
}
v___jp_6517_:
{
uint8_t v___x_6519_; 
v___x_6519_ = lean_name_eq(v_declName_6515_, v___y_6518_);
lean_dec(v_declName_6515_);
if (v___x_6519_ == 0)
{
lean_object* v___x_6520_; lean_object* v___x_6521_; 
v___x_6520_ = l_Lean_Expr_const___override(v___y_6518_, v_us_6516_);
v___x_6521_ = l_Lean_Expr_updateFn(v_e_6512_, v___x_6520_);
lean_dec_ref(v___x_6520_);
return v___x_6521_;
}
else
{
lean_dec(v___y_6518_);
lean_dec(v_us_6516_);
return v_e_6512_;
}
}
}
else
{
lean_dec_ref(v___x_6514_);
return v_e_6512_;
}
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__0(void){
_start:
{
lean_object* v___x_6551_; lean_object* v___x_6552_; 
v___x_6551_ = ((lean_object*)(l_Lean_bootstrapRelationExpr___closed__5));
v___x_6552_ = l_Lean_bootstrapRelationName(v___x_6551_);
return v___x_6552_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__1(void){
_start:
{
lean_object* v___x_6553_; lean_object* v___x_6554_; lean_object* v___x_6555_; 
v___x_6553_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6554_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natLEPred___closed__0, &l___private_Lean_Expr_0__Lean_natLEPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__0);
v___x_6555_ = l_Lean_Expr_const___override(v___x_6554_, v___x_6553_);
return v___x_6555_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__2(void){
_start:
{
lean_object* v___x_6556_; lean_object* v___x_6557_; lean_object* v___x_6558_; lean_object* v___x_6559_; 
v___x_6556_ = l_Lean_Nat_mkInstLE;
v___x_6557_ = l_Lean_Nat_mkType;
v___x_6558_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natLEPred___closed__1, &l___private_Lean_Expr_0__Lean_natLEPred___closed__1_once, _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__1);
v___x_6559_ = l_Lean_mkAppB(v___x_6558_, v___x_6557_, v___x_6556_);
return v___x_6559_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natLEPred(void){
_start:
{
lean_object* v___x_6560_; 
v___x_6560_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natLEPred___closed__2, &l___private_Lean_Expr_0__Lean_natLEPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__2);
return v___x_6560_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatLE(lean_object* v_a_6561_, lean_object* v_b_6562_){
_start:
{
lean_object* v___x_6563_; lean_object* v___x_6564_; 
v___x_6563_ = l___private_Lean_Expr_0__Lean_natLEPred;
v___x_6564_ = l_Lean_mkAppB(v___x_6563_, v_a_6561_, v_b_6562_);
return v___x_6564_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__0(void){
_start:
{
lean_object* v___x_6565_; lean_object* v___x_6566_; 
v___x_6565_ = lean_unsigned_to_nat(1u);
v___x_6566_ = l_Lean_Level_ofNat(v___x_6565_);
return v___x_6566_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__1(void){
_start:
{
lean_object* v___x_6567_; lean_object* v___x_6568_; lean_object* v___x_6569_; 
v___x_6567_ = lean_box(0);
v___x_6568_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__0, &l___private_Lean_Expr_0__Lean_natEqPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__0);
v___x_6569_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6569_, 0, v___x_6568_);
lean_ctor_set(v___x_6569_, 1, v___x_6567_);
return v___x_6569_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2(void){
_start:
{
lean_object* v___x_6570_; lean_object* v___x_6571_; lean_object* v___x_6572_; 
v___x_6570_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__1, &l___private_Lean_Expr_0__Lean_natEqPred___closed__1_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__1);
v___x_6571_ = ((lean_object*)(l_Lean_isLHSGoal_x3f___closed__1));
v___x_6572_ = l_Lean_Expr_const___override(v___x_6571_, v___x_6570_);
return v___x_6572_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__3(void){
_start:
{
lean_object* v___x_6573_; lean_object* v___x_6574_; lean_object* v___x_6575_; 
v___x_6573_ = l_Lean_Nat_mkType;
v___x_6574_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6575_ = l_Lean_Expr_app___override(v___x_6574_, v___x_6573_);
return v___x_6575_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred(void){
_start:
{
lean_object* v___x_6576_; 
v___x_6576_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__3, &l___private_Lean_Expr_0__Lean_natEqPred___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__3);
return v___x_6576_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatEq(lean_object* v_a_6577_, lean_object* v_b_6578_){
_start:
{
lean_object* v___x_6579_; lean_object* v___x_6580_; 
v___x_6579_ = l___private_Lean_Expr_0__Lean_natEqPred;
v___x_6580_ = l_Lean_mkAppB(v___x_6579_, v_a_6577_, v_b_6578_);
return v___x_6580_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_propEq___closed__0(void){
_start:
{
lean_object* v___x_6581_; lean_object* v___x_6582_; 
v___x_6581_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6582_ = l_Lean_Expr_sort___override(v___x_6581_);
return v___x_6582_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_propEq___closed__1(void){
_start:
{
lean_object* v___x_6583_; lean_object* v___x_6584_; lean_object* v___x_6585_; 
v___x_6583_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_propEq___closed__0, &l___private_Lean_Expr_0__Lean_propEq___closed__0_once, _init_l___private_Lean_Expr_0__Lean_propEq___closed__0);
v___x_6584_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6585_ = l_Lean_Expr_app___override(v___x_6584_, v___x_6583_);
return v___x_6585_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_propEq(void){
_start:
{
lean_object* v___x_6586_; 
v___x_6586_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_propEq___closed__1, &l___private_Lean_Expr_0__Lean_propEq___closed__1_once, _init_l___private_Lean_Expr_0__Lean_propEq___closed__1);
return v___x_6586_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPropEq(lean_object* v_a_6587_, lean_object* v_b_6588_){
_start:
{
lean_object* v___x_6589_; lean_object* v___x_6590_; 
v___x_6589_ = l___private_Lean_Expr_0__Lean_propEq;
v___x_6590_ = l_Lean_mkAppB(v___x_6589_, v_a_6587_, v_b_6588_);
return v___x_6590_;
}
}
static lean_object* _init_l_Lean_Int_mkType___closed__2(void){
_start:
{
lean_object* v___x_6594_; lean_object* v___x_6595_; lean_object* v___x_6596_; 
v___x_6594_ = lean_box(0);
v___x_6595_ = ((lean_object*)(l_Lean_Int_mkType___closed__1));
v___x_6596_ = l_Lean_Expr_const___override(v___x_6595_, v___x_6594_);
return v___x_6596_;
}
}
static lean_object* _init_l_Lean_Int_mkType(void){
_start:
{
lean_object* v___x_6597_; 
v___x_6597_ = lean_obj_once(&l_Lean_Int_mkType___closed__2, &l_Lean_Int_mkType___closed__2_once, _init_l_Lean_Int_mkType___closed__2);
return v___x_6597_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNeg___closed__2(void){
_start:
{
lean_object* v___x_6602_; lean_object* v___x_6603_; lean_object* v___x_6604_; 
v___x_6602_ = lean_box(0);
v___x_6603_ = ((lean_object*)(l_Lean_Int_mkInstNeg___closed__1));
v___x_6604_ = l_Lean_Expr_const___override(v___x_6603_, v___x_6602_);
return v___x_6604_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNeg(void){
_start:
{
lean_object* v___x_6605_; 
v___x_6605_ = lean_obj_once(&l_Lean_Int_mkInstNeg___closed__2, &l_Lean_Int_mkInstNeg___closed__2_once, _init_l_Lean_Int_mkInstNeg___closed__2);
return v___x_6605_;
}
}
static lean_object* _init_l_Lean_Int_mkInstAdd___closed__2(void){
_start:
{
lean_object* v___x_6610_; lean_object* v___x_6611_; lean_object* v___x_6612_; 
v___x_6610_ = lean_box(0);
v___x_6611_ = ((lean_object*)(l_Lean_Int_mkInstAdd___closed__1));
v___x_6612_ = l_Lean_Expr_const___override(v___x_6611_, v___x_6610_);
return v___x_6612_;
}
}
static lean_object* _init_l_Lean_Int_mkInstAdd(void){
_start:
{
lean_object* v___x_6613_; 
v___x_6613_ = lean_obj_once(&l_Lean_Int_mkInstAdd___closed__2, &l_Lean_Int_mkInstAdd___closed__2_once, _init_l_Lean_Int_mkInstAdd___closed__2);
return v___x_6613_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHAdd___closed__0(void){
_start:
{
lean_object* v___x_6614_; lean_object* v___x_6615_; lean_object* v___x_6616_; lean_object* v___x_6617_; 
v___x_6614_ = l_Lean_Int_mkInstAdd;
v___x_6615_ = l_Lean_Int_mkType;
v___x_6616_ = lean_obj_once(&l_Lean_Nat_mkInstHAdd___closed__2, &l_Lean_Nat_mkInstHAdd___closed__2_once, _init_l_Lean_Nat_mkInstHAdd___closed__2);
v___x_6617_ = l_Lean_mkAppB(v___x_6616_, v___x_6615_, v___x_6614_);
return v___x_6617_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHAdd(void){
_start:
{
lean_object* v___x_6618_; 
v___x_6618_ = lean_obj_once(&l_Lean_Int_mkInstHAdd___closed__0, &l_Lean_Int_mkInstHAdd___closed__0_once, _init_l_Lean_Int_mkInstHAdd___closed__0);
return v___x_6618_;
}
}
static lean_object* _init_l_Lean_Int_mkInstSub___closed__2(void){
_start:
{
lean_object* v___x_6623_; lean_object* v___x_6624_; lean_object* v___x_6625_; 
v___x_6623_ = lean_box(0);
v___x_6624_ = ((lean_object*)(l_Lean_Int_mkInstSub___closed__1));
v___x_6625_ = l_Lean_Expr_const___override(v___x_6624_, v___x_6623_);
return v___x_6625_;
}
}
static lean_object* _init_l_Lean_Int_mkInstSub(void){
_start:
{
lean_object* v___x_6626_; 
v___x_6626_ = lean_obj_once(&l_Lean_Int_mkInstSub___closed__2, &l_Lean_Int_mkInstSub___closed__2_once, _init_l_Lean_Int_mkInstSub___closed__2);
return v___x_6626_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHSub___closed__0(void){
_start:
{
lean_object* v___x_6627_; lean_object* v___x_6628_; lean_object* v___x_6629_; lean_object* v___x_6630_; 
v___x_6627_ = l_Lean_Int_mkInstSub;
v___x_6628_ = l_Lean_Int_mkType;
v___x_6629_ = lean_obj_once(&l_Lean_Nat_mkInstHSub___closed__2, &l_Lean_Nat_mkInstHSub___closed__2_once, _init_l_Lean_Nat_mkInstHSub___closed__2);
v___x_6630_ = l_Lean_mkAppB(v___x_6629_, v___x_6628_, v___x_6627_);
return v___x_6630_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHSub(void){
_start:
{
lean_object* v___x_6631_; 
v___x_6631_ = lean_obj_once(&l_Lean_Int_mkInstHSub___closed__0, &l_Lean_Int_mkInstHSub___closed__0_once, _init_l_Lean_Int_mkInstHSub___closed__0);
return v___x_6631_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMul___closed__2(void){
_start:
{
lean_object* v___x_6636_; lean_object* v___x_6637_; lean_object* v___x_6638_; 
v___x_6636_ = lean_box(0);
v___x_6637_ = ((lean_object*)(l_Lean_Int_mkInstMul___closed__1));
v___x_6638_ = l_Lean_Expr_const___override(v___x_6637_, v___x_6636_);
return v___x_6638_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMul(void){
_start:
{
lean_object* v___x_6639_; 
v___x_6639_ = lean_obj_once(&l_Lean_Int_mkInstMul___closed__2, &l_Lean_Int_mkInstMul___closed__2_once, _init_l_Lean_Int_mkInstMul___closed__2);
return v___x_6639_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMul___closed__0(void){
_start:
{
lean_object* v___x_6640_; lean_object* v___x_6641_; lean_object* v___x_6642_; lean_object* v___x_6643_; 
v___x_6640_ = l_Lean_Int_mkInstMul;
v___x_6641_ = l_Lean_Int_mkType;
v___x_6642_ = lean_obj_once(&l_Lean_Nat_mkInstHMul___closed__2, &l_Lean_Nat_mkInstHMul___closed__2_once, _init_l_Lean_Nat_mkInstHMul___closed__2);
v___x_6643_ = l_Lean_mkAppB(v___x_6642_, v___x_6641_, v___x_6640_);
return v___x_6643_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMul(void){
_start:
{
lean_object* v___x_6644_; 
v___x_6644_ = lean_obj_once(&l_Lean_Int_mkInstHMul___closed__0, &l_Lean_Int_mkInstHMul___closed__0_once, _init_l_Lean_Int_mkInstHMul___closed__0);
return v___x_6644_;
}
}
static lean_object* _init_l_Lean_Int_mkInstDiv___closed__1(void){
_start:
{
lean_object* v___x_6648_; lean_object* v___x_6649_; lean_object* v___x_6650_; 
v___x_6648_ = lean_box(0);
v___x_6649_ = ((lean_object*)(l_Lean_Int_mkInstDiv___closed__0));
v___x_6650_ = l_Lean_Expr_const___override(v___x_6649_, v___x_6648_);
return v___x_6650_;
}
}
static lean_object* _init_l_Lean_Int_mkInstDiv(void){
_start:
{
lean_object* v___x_6651_; 
v___x_6651_ = lean_obj_once(&l_Lean_Int_mkInstDiv___closed__1, &l_Lean_Int_mkInstDiv___closed__1_once, _init_l_Lean_Int_mkInstDiv___closed__1);
return v___x_6651_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHDiv___closed__0(void){
_start:
{
lean_object* v___x_6652_; lean_object* v___x_6653_; lean_object* v___x_6654_; lean_object* v___x_6655_; 
v___x_6652_ = l_Lean_Int_mkInstDiv;
v___x_6653_ = l_Lean_Int_mkType;
v___x_6654_ = lean_obj_once(&l_Lean_Nat_mkInstHDiv___closed__2, &l_Lean_Nat_mkInstHDiv___closed__2_once, _init_l_Lean_Nat_mkInstHDiv___closed__2);
v___x_6655_ = l_Lean_mkAppB(v___x_6654_, v___x_6653_, v___x_6652_);
return v___x_6655_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHDiv(void){
_start:
{
lean_object* v___x_6656_; 
v___x_6656_ = lean_obj_once(&l_Lean_Int_mkInstHDiv___closed__0, &l_Lean_Int_mkInstHDiv___closed__0_once, _init_l_Lean_Int_mkInstHDiv___closed__0);
return v___x_6656_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMod___closed__1(void){
_start:
{
lean_object* v___x_6660_; lean_object* v___x_6661_; lean_object* v___x_6662_; 
v___x_6660_ = lean_box(0);
v___x_6661_ = ((lean_object*)(l_Lean_Int_mkInstMod___closed__0));
v___x_6662_ = l_Lean_Expr_const___override(v___x_6661_, v___x_6660_);
return v___x_6662_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMod(void){
_start:
{
lean_object* v___x_6663_; 
v___x_6663_ = lean_obj_once(&l_Lean_Int_mkInstMod___closed__1, &l_Lean_Int_mkInstMod___closed__1_once, _init_l_Lean_Int_mkInstMod___closed__1);
return v___x_6663_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMod___closed__0(void){
_start:
{
lean_object* v___x_6664_; lean_object* v___x_6665_; lean_object* v___x_6666_; lean_object* v___x_6667_; 
v___x_6664_ = l_Lean_Int_mkInstMod;
v___x_6665_ = l_Lean_Int_mkType;
v___x_6666_ = lean_obj_once(&l_Lean_Nat_mkInstHMod___closed__2, &l_Lean_Nat_mkInstHMod___closed__2_once, _init_l_Lean_Nat_mkInstHMod___closed__2);
v___x_6667_ = l_Lean_mkAppB(v___x_6666_, v___x_6665_, v___x_6664_);
return v___x_6667_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMod(void){
_start:
{
lean_object* v___x_6668_; 
v___x_6668_ = lean_obj_once(&l_Lean_Int_mkInstHMod___closed__0, &l_Lean_Int_mkInstHMod___closed__0_once, _init_l_Lean_Int_mkInstHMod___closed__0);
return v___x_6668_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPow___closed__2(void){
_start:
{
lean_object* v___x_6673_; lean_object* v___x_6674_; lean_object* v___x_6675_; 
v___x_6673_ = lean_box(0);
v___x_6674_ = ((lean_object*)(l_Lean_Int_mkInstPow___closed__1));
v___x_6675_ = l_Lean_Expr_const___override(v___x_6674_, v___x_6673_);
return v___x_6675_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPow(void){
_start:
{
lean_object* v___x_6676_; 
v___x_6676_ = lean_obj_once(&l_Lean_Int_mkInstPow___closed__2, &l_Lean_Int_mkInstPow___closed__2_once, _init_l_Lean_Int_mkInstPow___closed__2);
return v___x_6676_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPowNat___closed__0(void){
_start:
{
lean_object* v___x_6677_; lean_object* v___x_6678_; lean_object* v___x_6679_; lean_object* v___x_6680_; 
v___x_6677_ = l_Lean_Int_mkInstPow;
v___x_6678_ = l_Lean_Int_mkType;
v___x_6679_ = lean_obj_once(&l_Lean_Nat_mkInstPow___closed__2, &l_Lean_Nat_mkInstPow___closed__2_once, _init_l_Lean_Nat_mkInstPow___closed__2);
v___x_6680_ = l_Lean_mkAppB(v___x_6679_, v___x_6678_, v___x_6677_);
return v___x_6680_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPowNat(void){
_start:
{
lean_object* v___x_6681_; 
v___x_6681_ = lean_obj_once(&l_Lean_Int_mkInstPowNat___closed__0, &l_Lean_Int_mkInstPowNat___closed__0_once, _init_l_Lean_Int_mkInstPowNat___closed__0);
return v___x_6681_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHPow___closed__0(void){
_start:
{
lean_object* v___x_6682_; lean_object* v___x_6683_; lean_object* v___x_6684_; lean_object* v___x_6685_; lean_object* v___x_6686_; 
v___x_6682_ = l_Lean_Int_mkInstPowNat;
v___x_6683_ = l_Lean_Nat_mkType;
v___x_6684_ = l_Lean_Int_mkType;
v___x_6685_ = lean_obj_once(&l_Lean_Nat_mkInstHPow___closed__3, &l_Lean_Nat_mkInstHPow___closed__3_once, _init_l_Lean_Nat_mkInstHPow___closed__3);
v___x_6686_ = l_Lean_mkApp3(v___x_6685_, v___x_6684_, v___x_6683_, v___x_6682_);
return v___x_6686_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHPow(void){
_start:
{
lean_object* v___x_6687_; 
v___x_6687_ = lean_obj_once(&l_Lean_Int_mkInstHPow___closed__0, &l_Lean_Int_mkInstHPow___closed__0_once, _init_l_Lean_Int_mkInstHPow___closed__0);
return v___x_6687_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLT___closed__2(void){
_start:
{
lean_object* v___x_6692_; lean_object* v___x_6693_; lean_object* v___x_6694_; 
v___x_6692_ = lean_box(0);
v___x_6693_ = ((lean_object*)(l_Lean_Int_mkInstLT___closed__1));
v___x_6694_ = l_Lean_Expr_const___override(v___x_6693_, v___x_6692_);
return v___x_6694_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLT(void){
_start:
{
lean_object* v___x_6695_; 
v___x_6695_ = lean_obj_once(&l_Lean_Int_mkInstLT___closed__2, &l_Lean_Int_mkInstLT___closed__2_once, _init_l_Lean_Int_mkInstLT___closed__2);
return v___x_6695_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLE___closed__2(void){
_start:
{
lean_object* v___x_6700_; lean_object* v___x_6701_; lean_object* v___x_6702_; 
v___x_6700_ = lean_box(0);
v___x_6701_ = ((lean_object*)(l_Lean_Int_mkInstLE___closed__1));
v___x_6702_ = l_Lean_Expr_const___override(v___x_6701_, v___x_6700_);
return v___x_6702_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLE(void){
_start:
{
lean_object* v___x_6703_; 
v___x_6703_ = lean_obj_once(&l_Lean_Int_mkInstLE___closed__2, &l_Lean_Int_mkInstLE___closed__2_once, _init_l_Lean_Int_mkInstLE___closed__2);
return v___x_6703_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNatCast___closed__2(void){
_start:
{
lean_object* v___x_6707_; lean_object* v___x_6708_; lean_object* v___x_6709_; 
v___x_6707_ = lean_box(0);
v___x_6708_ = ((lean_object*)(l_Lean_Int_mkInstNatCast___closed__1));
v___x_6709_ = l_Lean_Expr_const___override(v___x_6708_, v___x_6707_);
return v___x_6709_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNatCast(void){
_start:
{
lean_object* v___x_6710_; 
v___x_6710_ = lean_obj_once(&l_Lean_Int_mkInstNatCast___closed__2, &l_Lean_Int_mkInstNatCast___closed__2_once, _init_l_Lean_Int_mkInstNatCast___closed__2);
return v___x_6710_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__0(void){
_start:
{
lean_object* v___x_6711_; lean_object* v___x_6712_; lean_object* v___x_6713_; 
v___x_6711_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6712_ = ((lean_object*)(l_Lean_Expr_int_x3f___closed__2));
v___x_6713_ = l_Lean_Expr_const___override(v___x_6712_, v___x_6711_);
return v___x_6713_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__1(void){
_start:
{
lean_object* v___x_6714_; lean_object* v___x_6715_; lean_object* v___x_6716_; lean_object* v___x_6717_; 
v___x_6714_ = l_Lean_Int_mkInstNeg;
v___x_6715_ = l_Lean_Int_mkType;
v___x_6716_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNegFn___closed__0, &l___private_Lean_Expr_0__Lean_intNegFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__0);
v___x_6717_ = l_Lean_mkAppB(v___x_6716_, v___x_6715_, v___x_6714_);
return v___x_6717_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNegFn(void){
_start:
{
lean_object* v___x_6718_; 
v___x_6718_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNegFn___closed__1, &l___private_Lean_Expr_0__Lean_intNegFn___closed__1_once, _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__1);
return v___x_6718_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intAddFn___closed__0(void){
_start:
{
lean_object* v___x_6719_; lean_object* v___x_6720_; lean_object* v___x_6721_; lean_object* v___x_6722_; 
v___x_6719_ = l_Lean_Int_mkInstHAdd;
v___x_6720_ = l_Lean_Int_mkType;
v___x_6721_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__7, &l___private_Lean_Expr_0__Lean_natAddFn___closed__7_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__7);
v___x_6722_ = l_Lean_mkApp4(v___x_6721_, v___x_6720_, v___x_6720_, v___x_6720_, v___x_6719_);
return v___x_6722_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intAddFn(void){
_start:
{
lean_object* v___x_6723_; 
v___x_6723_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intAddFn___closed__0, &l___private_Lean_Expr_0__Lean_intAddFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intAddFn___closed__0);
return v___x_6723_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intSubFn___closed__0(void){
_start:
{
lean_object* v___x_6724_; lean_object* v___x_6725_; lean_object* v___x_6726_; lean_object* v___x_6727_; 
v___x_6724_ = l_Lean_Int_mkInstHSub;
v___x_6725_ = l_Lean_Int_mkType;
v___x_6726_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natSubFn___closed__3, &l___private_Lean_Expr_0__Lean_natSubFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__3);
v___x_6727_ = l_Lean_mkApp4(v___x_6726_, v___x_6725_, v___x_6725_, v___x_6725_, v___x_6724_);
return v___x_6727_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intSubFn(void){
_start:
{
lean_object* v___x_6728_; 
v___x_6728_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intSubFn___closed__0, &l___private_Lean_Expr_0__Lean_intSubFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intSubFn___closed__0);
return v___x_6728_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intMulFn___closed__0(void){
_start:
{
lean_object* v___x_6729_; lean_object* v___x_6730_; lean_object* v___x_6731_; lean_object* v___x_6732_; 
v___x_6729_ = l_Lean_Int_mkInstHMul;
v___x_6730_ = l_Lean_Int_mkType;
v___x_6731_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natMulFn___closed__3, &l___private_Lean_Expr_0__Lean_natMulFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__3);
v___x_6732_ = l_Lean_mkApp4(v___x_6731_, v___x_6730_, v___x_6730_, v___x_6730_, v___x_6729_);
return v___x_6732_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intMulFn(void){
_start:
{
lean_object* v___x_6733_; 
v___x_6733_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intMulFn___closed__0, &l___private_Lean_Expr_0__Lean_intMulFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intMulFn___closed__0);
return v___x_6733_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intDivFn___closed__0(void){
_start:
{
lean_object* v___x_6734_; lean_object* v___x_6735_; lean_object* v___x_6736_; lean_object* v___x_6737_; 
v___x_6734_ = l_Lean_Int_mkInstHDiv;
v___x_6735_ = l_Lean_Int_mkType;
v___x_6736_ = lean_obj_once(&l_Lean_mkNatDiv___closed__3, &l_Lean_mkNatDiv___closed__3_once, _init_l_Lean_mkNatDiv___closed__3);
v___x_6737_ = l_Lean_mkApp4(v___x_6736_, v___x_6735_, v___x_6735_, v___x_6735_, v___x_6734_);
return v___x_6737_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intDivFn(void){
_start:
{
lean_object* v___x_6738_; 
v___x_6738_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intDivFn___closed__0, &l___private_Lean_Expr_0__Lean_intDivFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intDivFn___closed__0);
return v___x_6738_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intModFn___closed__0(void){
_start:
{
lean_object* v___x_6739_; lean_object* v___x_6740_; lean_object* v___x_6741_; lean_object* v___x_6742_; 
v___x_6739_ = l_Lean_Int_mkInstHMod;
v___x_6740_ = l_Lean_Int_mkType;
v___x_6741_ = lean_obj_once(&l_Lean_mkNatMod___closed__3, &l_Lean_mkNatMod___closed__3_once, _init_l_Lean_mkNatMod___closed__3);
v___x_6742_ = l_Lean_mkApp4(v___x_6741_, v___x_6740_, v___x_6740_, v___x_6740_, v___x_6739_);
return v___x_6742_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intModFn(void){
_start:
{
lean_object* v___x_6743_; 
v___x_6743_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intModFn___closed__0, &l___private_Lean_Expr_0__Lean_intModFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intModFn___closed__0);
return v___x_6743_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0(void){
_start:
{
lean_object* v___x_6744_; lean_object* v___x_6745_; lean_object* v___x_6746_; lean_object* v___x_6747_; lean_object* v___x_6748_; 
v___x_6744_ = l_Lean_Int_mkInstHPow;
v___x_6745_ = l_Lean_Nat_mkType;
v___x_6746_ = l_Lean_Int_mkType;
v___x_6747_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natPowFn___closed__3, &l___private_Lean_Expr_0__Lean_natPowFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__3);
v___x_6748_ = l_Lean_mkApp4(v___x_6747_, v___x_6746_, v___x_6745_, v___x_6746_, v___x_6744_);
return v___x_6748_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intPowNatFn(void){
_start:
{
lean_object* v___x_6749_; 
v___x_6749_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0, &l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0);
return v___x_6749_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3(void){
_start:
{
lean_object* v___x_6755_; lean_object* v___x_6756_; lean_object* v___x_6757_; 
v___x_6755_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6756_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2));
v___x_6757_ = l_Lean_Expr_const___override(v___x_6756_, v___x_6755_);
return v___x_6757_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4(void){
_start:
{
lean_object* v___x_6758_; lean_object* v___x_6759_; lean_object* v___x_6760_; lean_object* v___x_6761_; 
v___x_6758_ = l_Lean_Int_mkInstNatCast;
v___x_6759_ = l_Lean_Int_mkType;
v___x_6760_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3, &l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3);
v___x_6761_ = l_Lean_mkAppB(v___x_6760_, v___x_6759_, v___x_6758_);
return v___x_6761_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNatCastFn(void){
_start:
{
lean_object* v___x_6762_; 
v___x_6762_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4, &l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4);
return v___x_6762_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntNeg(lean_object* v_a_6763_){
_start:
{
lean_object* v___x_6764_; lean_object* v___x_6765_; 
v___x_6764_ = l___private_Lean_Expr_0__Lean_intNegFn;
v___x_6765_ = l_Lean_Expr_app___override(v___x_6764_, v_a_6763_);
return v___x_6765_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntAdd(lean_object* v_a_6766_, lean_object* v_b_6767_){
_start:
{
lean_object* v___x_6768_; lean_object* v___x_6769_; 
v___x_6768_ = l___private_Lean_Expr_0__Lean_intAddFn;
v___x_6769_ = l_Lean_mkAppB(v___x_6768_, v_a_6766_, v_b_6767_);
return v___x_6769_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntSub(lean_object* v_a_6770_, lean_object* v_b_6771_){
_start:
{
lean_object* v___x_6772_; lean_object* v___x_6773_; 
v___x_6772_ = l___private_Lean_Expr_0__Lean_intSubFn;
v___x_6773_ = l_Lean_mkAppB(v___x_6772_, v_a_6770_, v_b_6771_);
return v___x_6773_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntMul(lean_object* v_a_6774_, lean_object* v_b_6775_){
_start:
{
lean_object* v___x_6776_; lean_object* v___x_6777_; 
v___x_6776_ = l___private_Lean_Expr_0__Lean_intMulFn;
v___x_6777_ = l_Lean_mkAppB(v___x_6776_, v_a_6774_, v_b_6775_);
return v___x_6777_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntDiv(lean_object* v_a_6778_, lean_object* v_b_6779_){
_start:
{
lean_object* v___x_6780_; lean_object* v___x_6781_; 
v___x_6780_ = l___private_Lean_Expr_0__Lean_intDivFn;
v___x_6781_ = l_Lean_mkAppB(v___x_6780_, v_a_6778_, v_b_6779_);
return v___x_6781_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntMod(lean_object* v_a_6782_, lean_object* v_b_6783_){
_start:
{
lean_object* v___x_6784_; lean_object* v___x_6785_; 
v___x_6784_ = l___private_Lean_Expr_0__Lean_intModFn;
v___x_6785_ = l_Lean_mkAppB(v___x_6784_, v_a_6782_, v_b_6783_);
return v___x_6785_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntNatCast(lean_object* v_a_6786_){
_start:
{
lean_object* v___x_6787_; lean_object* v___x_6788_; 
v___x_6787_ = l___private_Lean_Expr_0__Lean_intNatCastFn;
v___x_6788_ = l_Lean_Expr_app___override(v___x_6787_, v_a_6786_);
return v___x_6788_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntPowNat(lean_object* v_a_6789_, lean_object* v_b_6790_){
_start:
{
lean_object* v___x_6791_; lean_object* v___x_6792_; 
v___x_6791_ = l___private_Lean_Expr_0__Lean_intPowNatFn;
v___x_6792_ = l_Lean_mkAppB(v___x_6791_, v_a_6789_, v_b_6790_);
return v___x_6792_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLEPred___closed__0(void){
_start:
{
lean_object* v___x_6793_; lean_object* v___x_6794_; lean_object* v___x_6795_; lean_object* v___x_6796_; 
v___x_6793_ = l_Lean_Int_mkInstLE;
v___x_6794_ = l_Lean_Int_mkType;
v___x_6795_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natLEPred___closed__1, &l___private_Lean_Expr_0__Lean_natLEPred___closed__1_once, _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__1);
v___x_6796_ = l_Lean_mkAppB(v___x_6795_, v___x_6794_, v___x_6793_);
return v___x_6796_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLEPred(void){
_start:
{
lean_object* v___x_6797_; 
v___x_6797_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intLEPred___closed__0, &l___private_Lean_Expr_0__Lean_intLEPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intLEPred___closed__0);
return v___x_6797_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLE(lean_object* v_a_6798_, lean_object* v_b_6799_){
_start:
{
lean_object* v___x_6800_; lean_object* v___x_6801_; 
v___x_6800_ = l___private_Lean_Expr_0__Lean_intLEPred;
v___x_6801_ = l_Lean_mkAppB(v___x_6800_, v_a_6798_, v_b_6799_);
return v___x_6801_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__0(void){
_start:
{
lean_object* v___x_6802_; lean_object* v___x_6803_; 
v___x_6802_ = ((lean_object*)(l_Lean_bootstrapRelationExpr___closed__4));
v___x_6803_ = l_Lean_bootstrapRelationName(v___x_6802_);
return v___x_6803_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__1(void){
_start:
{
lean_object* v___x_6804_; lean_object* v___x_6805_; lean_object* v___x_6806_; 
v___x_6804_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6805_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intLTPred___closed__0, &l___private_Lean_Expr_0__Lean_intLTPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__0);
v___x_6806_ = l_Lean_Expr_const___override(v___x_6805_, v___x_6804_);
return v___x_6806_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__2(void){
_start:
{
lean_object* v___x_6807_; lean_object* v___x_6808_; lean_object* v___x_6809_; lean_object* v___x_6810_; 
v___x_6807_ = l_Lean_Int_mkInstLT;
v___x_6808_ = l_Lean_Int_mkType;
v___x_6809_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intLTPred___closed__1, &l___private_Lean_Expr_0__Lean_intLTPred___closed__1_once, _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__1);
v___x_6810_ = l_Lean_mkAppB(v___x_6809_, v___x_6808_, v___x_6807_);
return v___x_6810_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLTPred(void){
_start:
{
lean_object* v___x_6811_; 
v___x_6811_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intLTPred___closed__2, &l___private_Lean_Expr_0__Lean_intLTPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__2);
return v___x_6811_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLT(lean_object* v_a_6812_, lean_object* v_b_6813_){
_start:
{
lean_object* v___x_6814_; lean_object* v___x_6815_; 
v___x_6814_ = l___private_Lean_Expr_0__Lean_intLTPred;
v___x_6815_ = l_Lean_mkAppB(v___x_6814_, v_a_6812_, v_b_6813_);
return v___x_6815_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intEqPred___closed__0(void){
_start:
{
lean_object* v___x_6816_; lean_object* v___x_6817_; lean_object* v___x_6818_; 
v___x_6816_ = l_Lean_Int_mkType;
v___x_6817_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6818_ = l_Lean_Expr_app___override(v___x_6817_, v___x_6816_);
return v___x_6818_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intEqPred(void){
_start:
{
lean_object* v___x_6819_; 
v___x_6819_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intEqPred___closed__0, &l___private_Lean_Expr_0__Lean_intEqPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intEqPred___closed__0);
return v___x_6819_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntEq(lean_object* v_a_6820_, lean_object* v_b_6821_){
_start:
{
lean_object* v___x_6822_; lean_object* v___x_6823_; 
v___x_6822_ = l___private_Lean_Expr_0__Lean_intEqPred;
v___x_6823_ = l_Lean_mkAppB(v___x_6822_, v_a_6820_, v_b_6821_);
return v___x_6823_;
}
}
static lean_object* _init_l_Lean_mkIntDvd___closed__0(void){
_start:
{
lean_object* v___x_6824_; lean_object* v___x_6825_; 
v___x_6824_ = ((lean_object*)(l_Lean_bootstrapRelationExpr___closed__1));
v___x_6825_ = l_Lean_bootstrapRelationName(v___x_6824_);
return v___x_6825_;
}
}
static lean_object* _init_l_Lean_mkIntDvd___closed__1(void){
_start:
{
lean_object* v___x_6826_; lean_object* v___x_6827_; lean_object* v___x_6828_; 
v___x_6826_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6827_ = lean_obj_once(&l_Lean_mkIntDvd___closed__0, &l_Lean_mkIntDvd___closed__0_once, _init_l_Lean_mkIntDvd___closed__0);
v___x_6828_ = l_Lean_Expr_const___override(v___x_6827_, v___x_6826_);
return v___x_6828_;
}
}
static lean_object* _init_l_Lean_mkIntDvd___closed__4(void){
_start:
{
lean_object* v___x_6833_; lean_object* v___x_6834_; lean_object* v___x_6835_; 
v___x_6833_ = lean_box(0);
v___x_6834_ = ((lean_object*)(l_Lean_mkIntDvd___closed__3));
v___x_6835_ = l_Lean_Expr_const___override(v___x_6834_, v___x_6833_);
return v___x_6835_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntDvd(lean_object* v_a_6836_, lean_object* v_b_6837_){
_start:
{
lean_object* v___x_6838_; lean_object* v___x_6839_; lean_object* v___x_6840_; lean_object* v___x_6841_; 
v___x_6838_ = lean_obj_once(&l_Lean_mkIntDvd___closed__1, &l_Lean_mkIntDvd___closed__1_once, _init_l_Lean_mkIntDvd___closed__1);
v___x_6839_ = l_Lean_Int_mkType;
v___x_6840_ = lean_obj_once(&l_Lean_mkIntDvd___closed__4, &l_Lean_mkIntDvd___closed__4_once, _init_l_Lean_mkIntDvd___closed__4);
v___x_6841_ = l_Lean_mkApp4(v___x_6838_, v___x_6839_, v___x_6840_, v_a_6836_, v_b_6837_);
return v___x_6841_;
}
}
static lean_object* _init_l_Lean_mkIntLit___closed__2(void){
_start:
{
lean_object* v___x_6845_; lean_object* v___x_6846_; lean_object* v___x_6847_; 
v___x_6845_ = lean_box(0);
v___x_6846_ = ((lean_object*)(l_Lean_mkIntLit___closed__1));
v___x_6847_ = l_Lean_Expr_const___override(v___x_6846_, v___x_6845_);
return v___x_6847_;
}
}
static lean_object* _init_l_Lean_mkIntLit___closed__3(void){
_start:
{
lean_object* v___x_6848_; lean_object* v___x_6849_; 
v___x_6848_ = lean_unsigned_to_nat(0u);
v___x_6849_ = lean_nat_to_int(v___x_6848_);
return v___x_6849_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLit(lean_object* v_n_6850_){
_start:
{
lean_object* v___x_6851_; lean_object* v_r_6852_; lean_object* v___x_6853_; lean_object* v___x_6854_; lean_object* v___x_6855_; lean_object* v___x_6856_; lean_object* v_r_6857_; lean_object* v___x_6858_; uint8_t v___x_6859_; 
v___x_6851_ = lean_nat_abs(v_n_6850_);
v_r_6852_ = l_Lean_mkRawNatLit(v___x_6851_);
v___x_6853_ = lean_obj_once(&l_Lean_mkNatLitCore___closed__4, &l_Lean_mkNatLitCore___closed__4_once, _init_l_Lean_mkNatLitCore___closed__4);
v___x_6854_ = l_Lean_Int_mkType;
v___x_6855_ = lean_obj_once(&l_Lean_mkIntLit___closed__2, &l_Lean_mkIntLit___closed__2_once, _init_l_Lean_mkIntLit___closed__2);
lean_inc_ref(v_r_6852_);
v___x_6856_ = l_Lean_Expr_app___override(v___x_6855_, v_r_6852_);
v_r_6857_ = l_Lean_mkApp3(v___x_6853_, v___x_6854_, v_r_6852_, v___x_6856_);
v___x_6858_ = lean_obj_once(&l_Lean_mkIntLit___closed__3, &l_Lean_mkIntLit___closed__3_once, _init_l_Lean_mkIntLit___closed__3);
v___x_6859_ = lean_int_dec_lt(v_n_6850_, v___x_6858_);
if (v___x_6859_ == 0)
{
return v_r_6857_;
}
else
{
lean_object* v___x_6860_; 
v___x_6860_ = l_Lean_mkIntNeg(v_r_6857_);
return v___x_6860_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLit___boxed(lean_object* v_n_6861_){
_start:
{
lean_object* v_res_6862_; 
v_res_6862_ = l_Lean_mkIntLit(v_n_6861_);
lean_dec(v_n_6861_);
return v_res_6862_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__2(void){
_start:
{
lean_object* v___x_6867_; lean_object* v___x_6868_; 
v___x_6867_ = lean_box(0);
v___x_6868_ = l_Lean_Level_succ___override(v___x_6867_);
return v___x_6868_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__3(void){
_start:
{
lean_object* v___x_6869_; lean_object* v___x_6870_; lean_object* v___x_6871_; 
v___x_6869_ = lean_box(0);
v___x_6870_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__2, &l_Lean_reflBoolTrue___closed__2_once, _init_l_Lean_reflBoolTrue___closed__2);
v___x_6871_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6871_, 0, v___x_6870_);
lean_ctor_set(v___x_6871_, 1, v___x_6869_);
return v___x_6871_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__4(void){
_start:
{
lean_object* v___x_6872_; lean_object* v___x_6873_; lean_object* v___x_6874_; 
v___x_6872_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__3, &l_Lean_reflBoolTrue___closed__3_once, _init_l_Lean_reflBoolTrue___closed__3);
v___x_6873_ = ((lean_object*)(l_Lean_reflBoolTrue___closed__1));
v___x_6874_ = l_Lean_Expr_const___override(v___x_6873_, v___x_6872_);
return v___x_6874_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__6(void){
_start:
{
lean_object* v___x_6877_; lean_object* v___x_6878_; lean_object* v___x_6879_; 
v___x_6877_ = lean_box(0);
v___x_6878_ = ((lean_object*)(l_Lean_reflBoolTrue___closed__5));
v___x_6879_ = l_Lean_Expr_const___override(v___x_6878_, v___x_6877_);
return v___x_6879_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__7(void){
_start:
{
lean_object* v___x_6880_; lean_object* v___x_6881_; lean_object* v___x_6882_; 
v___x_6880_ = lean_box(0);
v___x_6881_ = ((lean_object*)(l_Lean_Expr_isBoolTrue___closed__0));
v___x_6882_ = l_Lean_Expr_const___override(v___x_6881_, v___x_6880_);
return v___x_6882_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__8(void){
_start:
{
lean_object* v___x_6883_; lean_object* v___x_6884_; lean_object* v___x_6885_; lean_object* v___x_6886_; 
v___x_6883_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__7, &l_Lean_reflBoolTrue___closed__7_once, _init_l_Lean_reflBoolTrue___closed__7);
v___x_6884_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6885_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__4, &l_Lean_reflBoolTrue___closed__4_once, _init_l_Lean_reflBoolTrue___closed__4);
v___x_6886_ = l_Lean_mkAppB(v___x_6885_, v___x_6884_, v___x_6883_);
return v___x_6886_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue(void){
_start:
{
lean_object* v___x_6887_; 
v___x_6887_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__8, &l_Lean_reflBoolTrue___closed__8_once, _init_l_Lean_reflBoolTrue___closed__8);
return v___x_6887_;
}
}
static lean_object* _init_l_Lean_reflBoolFalse___closed__0(void){
_start:
{
lean_object* v___x_6888_; lean_object* v___x_6889_; lean_object* v___x_6890_; 
v___x_6888_ = lean_box(0);
v___x_6889_ = ((lean_object*)(l_Lean_Expr_isBoolFalse___closed__2));
v___x_6890_ = l_Lean_Expr_const___override(v___x_6889_, v___x_6888_);
return v___x_6890_;
}
}
static lean_object* _init_l_Lean_reflBoolFalse___closed__1(void){
_start:
{
lean_object* v___x_6891_; lean_object* v___x_6892_; lean_object* v___x_6893_; lean_object* v___x_6894_; 
v___x_6891_ = lean_obj_once(&l_Lean_reflBoolFalse___closed__0, &l_Lean_reflBoolFalse___closed__0_once, _init_l_Lean_reflBoolFalse___closed__0);
v___x_6892_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6893_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__4, &l_Lean_reflBoolTrue___closed__4_once, _init_l_Lean_reflBoolTrue___closed__4);
v___x_6894_ = l_Lean_mkAppB(v___x_6893_, v___x_6892_, v___x_6891_);
return v___x_6894_;
}
}
static lean_object* _init_l_Lean_reflBoolFalse(void){
_start:
{
lean_object* v___x_6895_; 
v___x_6895_ = lean_obj_once(&l_Lean_reflBoolFalse___closed__1, &l_Lean_reflBoolFalse___closed__1_once, _init_l_Lean_reflBoolFalse___closed__1);
return v___x_6895_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue___closed__2(void){
_start:
{
lean_object* v___x_6899_; lean_object* v___x_6900_; lean_object* v___x_6901_; 
v___x_6899_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6900_ = ((lean_object*)(l_Lean_eagerReflBoolTrue___closed__1));
v___x_6901_ = l_Lean_Expr_const___override(v___x_6900_, v___x_6899_);
return v___x_6901_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue___closed__3(void){
_start:
{
lean_object* v___x_6902_; lean_object* v___x_6903_; lean_object* v___x_6904_; lean_object* v___x_6905_; 
v___x_6902_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__7, &l_Lean_reflBoolTrue___closed__7_once, _init_l_Lean_reflBoolTrue___closed__7);
v___x_6903_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6904_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6905_ = l_Lean_mkApp3(v___x_6904_, v___x_6903_, v___x_6902_, v___x_6902_);
return v___x_6905_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue___closed__4(void){
_start:
{
lean_object* v___x_6906_; lean_object* v___x_6907_; lean_object* v___x_6908_; lean_object* v___x_6909_; 
v___x_6906_ = l_Lean_reflBoolTrue;
v___x_6907_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__3, &l_Lean_eagerReflBoolTrue___closed__3_once, _init_l_Lean_eagerReflBoolTrue___closed__3);
v___x_6908_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__2, &l_Lean_eagerReflBoolTrue___closed__2_once, _init_l_Lean_eagerReflBoolTrue___closed__2);
v___x_6909_ = l_Lean_mkAppB(v___x_6908_, v___x_6907_, v___x_6906_);
return v___x_6909_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue(void){
_start:
{
lean_object* v___x_6910_; 
v___x_6910_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__4, &l_Lean_eagerReflBoolTrue___closed__4_once, _init_l_Lean_eagerReflBoolTrue___closed__4);
return v___x_6910_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolFalse___closed__0(void){
_start:
{
lean_object* v___x_6911_; lean_object* v___x_6912_; lean_object* v___x_6913_; lean_object* v___x_6914_; 
v___x_6911_ = lean_obj_once(&l_Lean_reflBoolFalse___closed__0, &l_Lean_reflBoolFalse___closed__0_once, _init_l_Lean_reflBoolFalse___closed__0);
v___x_6912_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6913_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6914_ = l_Lean_mkApp3(v___x_6913_, v___x_6912_, v___x_6911_, v___x_6911_);
return v___x_6914_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolFalse___closed__1(void){
_start:
{
lean_object* v___x_6915_; lean_object* v___x_6916_; lean_object* v___x_6917_; lean_object* v___x_6918_; 
v___x_6915_ = l_Lean_reflBoolFalse;
v___x_6916_ = lean_obj_once(&l_Lean_eagerReflBoolFalse___closed__0, &l_Lean_eagerReflBoolFalse___closed__0_once, _init_l_Lean_eagerReflBoolFalse___closed__0);
v___x_6917_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__2, &l_Lean_eagerReflBoolTrue___closed__2_once, _init_l_Lean_eagerReflBoolTrue___closed__2);
v___x_6918_ = l_Lean_mkAppB(v___x_6917_, v___x_6916_, v___x_6915_);
return v___x_6918_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolFalse(void){
_start:
{
lean_object* v___x_6919_; 
v___x_6919_ = lean_obj_once(&l_Lean_eagerReflBoolFalse___closed__1, &l_Lean_eagerReflBoolFalse___closed__1_once, _init_l_Lean_eagerReflBoolFalse___closed__1);
return v___x_6919_;
}
}
static lean_object* _init_l_Lean_Expr_replaceFn___closed__2(void){
_start:
{
lean_object* v___x_6922_; lean_object* v___x_6923_; lean_object* v___x_6924_; lean_object* v___x_6925_; lean_object* v___x_6926_; lean_object* v___x_6927_; 
v___x_6922_ = ((lean_object*)(l_Lean_Expr_replaceFn___closed__1));
v___x_6923_ = lean_unsigned_to_nat(9u);
v___x_6924_ = lean_unsigned_to_nat(2594u);
v___x_6925_ = ((lean_object*)(l_Lean_Expr_replaceFn___closed__0));
v___x_6926_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_6927_ = l_mkPanicMessageWithDecl(v___x_6926_, v___x_6925_, v___x_6924_, v___x_6923_, v___x_6922_);
return v___x_6927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFn(lean_object* v_e_6928_, lean_object* v_declName_6929_){
_start:
{
switch(lean_obj_tag(v_e_6928_))
{
case 5:
{
lean_object* v_fn_6930_; lean_object* v_arg_6931_; lean_object* v___x_6932_; lean_object* v___x_6933_; 
v_fn_6930_ = lean_ctor_get(v_e_6928_, 0);
lean_inc_ref(v_fn_6930_);
v_arg_6931_ = lean_ctor_get(v_e_6928_, 1);
lean_inc_ref(v_arg_6931_);
lean_dec_ref_known(v_e_6928_, 2);
v___x_6932_ = l_Lean_Expr_replaceFn(v_fn_6930_, v_declName_6929_);
v___x_6933_ = l_Lean_Expr_app___override(v___x_6932_, v_arg_6931_);
return v___x_6933_;
}
case 4:
{
lean_object* v_us_6934_; lean_object* v___x_6935_; 
v_us_6934_ = lean_ctor_get(v_e_6928_, 1);
lean_inc(v_us_6934_);
lean_dec_ref_known(v_e_6928_, 2);
v___x_6935_ = l_Lean_Expr_const___override(v_declName_6929_, v_us_6934_);
return v___x_6935_;
}
default: 
{
lean_object* v___x_6936_; lean_object* v___x_6937_; 
lean_dec(v_declName_6929_);
lean_dec_ref(v_e_6928_);
v___x_6936_ = lean_obj_once(&l_Lean_Expr_replaceFn___closed__2, &l_Lean_Expr_replaceFn___closed__2_once, _init_l_Lean_Expr_replaceFn___closed__2);
v___x_6937_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_6936_);
return v___x_6937_;
}
}
}
}
lean_object* runtime_initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_LBool(uint8_t builtin);
lean_object* runtime_initialize_Lean_Level(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Expr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_LBool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Level(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Expr_0__Lean_initFn_00___x40_Lean_Expr_2151846018____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_bootstrapUppercaseRelations = lean_unbox(lean_io_result_get_value(res));
lean_dec_ref(res);
l_Lean_instLTLiteral = _init_l_Lean_instLTLiteral();
lean_mark_persistent(l_Lean_instLTLiteral);
l_Lean_instInhabitedBinderInfo_default = _init_l_Lean_instInhabitedBinderInfo_default();
l_Lean_instInhabitedBinderInfo = _init_l_Lean_instInhabitedBinderInfo();
l_Lean_MData_empty = _init_l_Lean_MData_empty();
lean_mark_persistent(l_Lean_MData_empty);
l_Lean_instInhabitedData__1___aux__1 = _init_l_Lean_instInhabitedData__1___aux__1();
l_Lean_instInhabitedData__1 = _init_l_Lean_instInhabitedData__1();
l_Lean_instInhabitedFVarId_default = _init_l_Lean_instInhabitedFVarId_default();
lean_mark_persistent(l_Lean_instInhabitedFVarId_default);
l_Lean_instInhabitedFVarId = _init_l_Lean_instInhabitedFVarId();
lean_mark_persistent(l_Lean_instInhabitedFVarId);
l_Lean_instInhabitedFVarIdSet___aux__1 = _init_l_Lean_instInhabitedFVarIdSet___aux__1();
lean_mark_persistent(l_Lean_instInhabitedFVarIdSet___aux__1);
l_Lean_instInhabitedFVarIdSet = _init_l_Lean_instInhabitedFVarIdSet();
lean_mark_persistent(l_Lean_instInhabitedFVarIdSet);
l_Lean_instEmptyCollectionFVarIdSet___aux__1 = _init_l_Lean_instEmptyCollectionFVarIdSet___aux__1();
lean_mark_persistent(l_Lean_instEmptyCollectionFVarIdSet___aux__1);
l_Lean_instEmptyCollectionFVarIdSet = _init_l_Lean_instEmptyCollectionFVarIdSet();
lean_mark_persistent(l_Lean_instEmptyCollectionFVarIdSet);
l_Lean_instInhabitedFVarIdHashSet___aux__1 = _init_l_Lean_instInhabitedFVarIdHashSet___aux__1();
lean_mark_persistent(l_Lean_instInhabitedFVarIdHashSet___aux__1);
l_Lean_instInhabitedFVarIdHashSet = _init_l_Lean_instInhabitedFVarIdHashSet();
lean_mark_persistent(l_Lean_instInhabitedFVarIdHashSet);
l_Lean_instEmptyCollectionFVarIdHashSet___aux__1 = _init_l_Lean_instEmptyCollectionFVarIdHashSet___aux__1();
lean_mark_persistent(l_Lean_instEmptyCollectionFVarIdHashSet___aux__1);
l_Lean_instEmptyCollectionFVarIdHashSet = _init_l_Lean_instEmptyCollectionFVarIdHashSet();
lean_mark_persistent(l_Lean_instEmptyCollectionFVarIdHashSet);
l_Lean_instInhabitedMVarId_default = _init_l_Lean_instInhabitedMVarId_default();
lean_mark_persistent(l_Lean_instInhabitedMVarId_default);
l_Lean_instInhabitedMVarId = _init_l_Lean_instInhabitedMVarId();
lean_mark_persistent(l_Lean_instInhabitedMVarId);
l_Lean_instInhabitedMVarIdSet___aux__1 = _init_l_Lean_instInhabitedMVarIdSet___aux__1();
lean_mark_persistent(l_Lean_instInhabitedMVarIdSet___aux__1);
l_Lean_instInhabitedMVarIdSet = _init_l_Lean_instInhabitedMVarIdSet();
lean_mark_persistent(l_Lean_instInhabitedMVarIdSet);
l_Lean_instEmptyCollectionMVarIdSet___aux__1 = _init_l_Lean_instEmptyCollectionMVarIdSet___aux__1();
lean_mark_persistent(l_Lean_instEmptyCollectionMVarIdSet___aux__1);
l_Lean_instEmptyCollectionMVarIdSet = _init_l_Lean_instEmptyCollectionMVarIdSet();
lean_mark_persistent(l_Lean_instEmptyCollectionMVarIdSet);
l_Lean_instInhabitedExpr = _init_l_Lean_instInhabitedExpr();
lean_mark_persistent(l_Lean_instInhabitedExpr);
l_Lean_instInhabitedExprStructEq_default = _init_l_Lean_instInhabitedExprStructEq_default();
lean_mark_persistent(l_Lean_instInhabitedExprStructEq_default);
l_Lean_instInhabitedExprStructEq = _init_l_Lean_instInhabitedExprStructEq();
lean_mark_persistent(l_Lean_instInhabitedExprStructEq);
l_Lean_Nat_mkType = _init_l_Lean_Nat_mkType();
lean_mark_persistent(l_Lean_Nat_mkType);
l_Lean_Nat_mkInstAdd = _init_l_Lean_Nat_mkInstAdd();
lean_mark_persistent(l_Lean_Nat_mkInstAdd);
l_Lean_Nat_mkInstHAdd = _init_l_Lean_Nat_mkInstHAdd();
lean_mark_persistent(l_Lean_Nat_mkInstHAdd);
l_Lean_Nat_mkInstSub = _init_l_Lean_Nat_mkInstSub();
lean_mark_persistent(l_Lean_Nat_mkInstSub);
l_Lean_Nat_mkInstHSub = _init_l_Lean_Nat_mkInstHSub();
lean_mark_persistent(l_Lean_Nat_mkInstHSub);
l_Lean_Nat_mkInstMul = _init_l_Lean_Nat_mkInstMul();
lean_mark_persistent(l_Lean_Nat_mkInstMul);
l_Lean_Nat_mkInstHMul = _init_l_Lean_Nat_mkInstHMul();
lean_mark_persistent(l_Lean_Nat_mkInstHMul);
l_Lean_Nat_mkInstDiv = _init_l_Lean_Nat_mkInstDiv();
lean_mark_persistent(l_Lean_Nat_mkInstDiv);
l_Lean_Nat_mkInstHDiv = _init_l_Lean_Nat_mkInstHDiv();
lean_mark_persistent(l_Lean_Nat_mkInstHDiv);
l_Lean_Nat_mkInstMod = _init_l_Lean_Nat_mkInstMod();
lean_mark_persistent(l_Lean_Nat_mkInstMod);
l_Lean_Nat_mkInstHMod = _init_l_Lean_Nat_mkInstHMod();
lean_mark_persistent(l_Lean_Nat_mkInstHMod);
l_Lean_Nat_mkInstNatPow = _init_l_Lean_Nat_mkInstNatPow();
lean_mark_persistent(l_Lean_Nat_mkInstNatPow);
l_Lean_Nat_mkInstPow = _init_l_Lean_Nat_mkInstPow();
lean_mark_persistent(l_Lean_Nat_mkInstPow);
l_Lean_Nat_mkInstHPow = _init_l_Lean_Nat_mkInstHPow();
lean_mark_persistent(l_Lean_Nat_mkInstHPow);
l_Lean_Nat_mkInstLT = _init_l_Lean_Nat_mkInstLT();
lean_mark_persistent(l_Lean_Nat_mkInstLT);
l_Lean_Nat_mkInstLE = _init_l_Lean_Nat_mkInstLE();
lean_mark_persistent(l_Lean_Nat_mkInstLE);
l___private_Lean_Expr_0__Lean_natAddFn = _init_l___private_Lean_Expr_0__Lean_natAddFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_natAddFn);
l___private_Lean_Expr_0__Lean_natSubFn = _init_l___private_Lean_Expr_0__Lean_natSubFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_natSubFn);
l___private_Lean_Expr_0__Lean_natMulFn = _init_l___private_Lean_Expr_0__Lean_natMulFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_natMulFn);
l___private_Lean_Expr_0__Lean_natPowFn = _init_l___private_Lean_Expr_0__Lean_natPowFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_natPowFn);
l___private_Lean_Expr_0__Lean_natLEPred = _init_l___private_Lean_Expr_0__Lean_natLEPred();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_natLEPred);
l___private_Lean_Expr_0__Lean_natEqPred = _init_l___private_Lean_Expr_0__Lean_natEqPred();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_natEqPred);
l___private_Lean_Expr_0__Lean_propEq = _init_l___private_Lean_Expr_0__Lean_propEq();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_propEq);
l_Lean_Int_mkType = _init_l_Lean_Int_mkType();
lean_mark_persistent(l_Lean_Int_mkType);
l_Lean_Int_mkInstNeg = _init_l_Lean_Int_mkInstNeg();
lean_mark_persistent(l_Lean_Int_mkInstNeg);
l_Lean_Int_mkInstAdd = _init_l_Lean_Int_mkInstAdd();
lean_mark_persistent(l_Lean_Int_mkInstAdd);
l_Lean_Int_mkInstHAdd = _init_l_Lean_Int_mkInstHAdd();
lean_mark_persistent(l_Lean_Int_mkInstHAdd);
l_Lean_Int_mkInstSub = _init_l_Lean_Int_mkInstSub();
lean_mark_persistent(l_Lean_Int_mkInstSub);
l_Lean_Int_mkInstHSub = _init_l_Lean_Int_mkInstHSub();
lean_mark_persistent(l_Lean_Int_mkInstHSub);
l_Lean_Int_mkInstMul = _init_l_Lean_Int_mkInstMul();
lean_mark_persistent(l_Lean_Int_mkInstMul);
l_Lean_Int_mkInstHMul = _init_l_Lean_Int_mkInstHMul();
lean_mark_persistent(l_Lean_Int_mkInstHMul);
l_Lean_Int_mkInstDiv = _init_l_Lean_Int_mkInstDiv();
lean_mark_persistent(l_Lean_Int_mkInstDiv);
l_Lean_Int_mkInstHDiv = _init_l_Lean_Int_mkInstHDiv();
lean_mark_persistent(l_Lean_Int_mkInstHDiv);
l_Lean_Int_mkInstMod = _init_l_Lean_Int_mkInstMod();
lean_mark_persistent(l_Lean_Int_mkInstMod);
l_Lean_Int_mkInstHMod = _init_l_Lean_Int_mkInstHMod();
lean_mark_persistent(l_Lean_Int_mkInstHMod);
l_Lean_Int_mkInstPow = _init_l_Lean_Int_mkInstPow();
lean_mark_persistent(l_Lean_Int_mkInstPow);
l_Lean_Int_mkInstPowNat = _init_l_Lean_Int_mkInstPowNat();
lean_mark_persistent(l_Lean_Int_mkInstPowNat);
l_Lean_Int_mkInstHPow = _init_l_Lean_Int_mkInstHPow();
lean_mark_persistent(l_Lean_Int_mkInstHPow);
l_Lean_Int_mkInstLT = _init_l_Lean_Int_mkInstLT();
lean_mark_persistent(l_Lean_Int_mkInstLT);
l_Lean_Int_mkInstLE = _init_l_Lean_Int_mkInstLE();
lean_mark_persistent(l_Lean_Int_mkInstLE);
l_Lean_Int_mkInstNatCast = _init_l_Lean_Int_mkInstNatCast();
lean_mark_persistent(l_Lean_Int_mkInstNatCast);
l___private_Lean_Expr_0__Lean_intNegFn = _init_l___private_Lean_Expr_0__Lean_intNegFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intNegFn);
l___private_Lean_Expr_0__Lean_intAddFn = _init_l___private_Lean_Expr_0__Lean_intAddFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intAddFn);
l___private_Lean_Expr_0__Lean_intSubFn = _init_l___private_Lean_Expr_0__Lean_intSubFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intSubFn);
l___private_Lean_Expr_0__Lean_intMulFn = _init_l___private_Lean_Expr_0__Lean_intMulFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intMulFn);
l___private_Lean_Expr_0__Lean_intDivFn = _init_l___private_Lean_Expr_0__Lean_intDivFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intDivFn);
l___private_Lean_Expr_0__Lean_intModFn = _init_l___private_Lean_Expr_0__Lean_intModFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intModFn);
l___private_Lean_Expr_0__Lean_intPowNatFn = _init_l___private_Lean_Expr_0__Lean_intPowNatFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intPowNatFn);
l___private_Lean_Expr_0__Lean_intNatCastFn = _init_l___private_Lean_Expr_0__Lean_intNatCastFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intNatCastFn);
l___private_Lean_Expr_0__Lean_intLEPred = _init_l___private_Lean_Expr_0__Lean_intLEPred();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intLEPred);
l___private_Lean_Expr_0__Lean_intLTPred = _init_l___private_Lean_Expr_0__Lean_intLTPred();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intLTPred);
l___private_Lean_Expr_0__Lean_intEqPred = _init_l___private_Lean_Expr_0__Lean_intEqPred();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intEqPred);
l_Lean_reflBoolTrue = _init_l_Lean_reflBoolTrue();
lean_mark_persistent(l_Lean_reflBoolTrue);
l_Lean_reflBoolFalse = _init_l_Lean_reflBoolFalse();
lean_mark_persistent(l_Lean_reflBoolFalse);
l_Lean_eagerReflBoolTrue = _init_l_Lean_eagerReflBoolTrue();
lean_mark_persistent(l_Lean_eagerReflBoolTrue);
l_Lean_eagerReflBoolFalse = _init_l_Lean_eagerReflBoolFalse();
lean_mark_persistent(l_Lean_eagerReflBoolFalse);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Expr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* initialize_Init_System_IO(uint8_t builtin);
lean_object* initialize_Lean_Data_LBool(uint8_t builtin);
lean_object* initialize_Lean_Level(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Expr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_LBool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Level(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Expr(builtin);
}
#ifdef __cplusplus
}
#endif
