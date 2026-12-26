// Lean compiler output
// Module: Lean.ResolveName
// Imports: public import Lean.Modifiers public import Lean.Exception public import Lean.Namespace public import Lean.Log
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
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_List_filterTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_throwUnknownConstantAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_dbgToString___boxed(lean_object*);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_List_toString___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_extractMacroScopes(lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* l_Lean_MacroScopesView_review(lean_object*);
uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l_Lean_MacroScopesView_isSuffixOf(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName_x3f(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t l_List_any___redArg(lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
uint8_t l_Lean_Name_isAtomic(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_array(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
lean_object* l_Lean_SMap_instInhabited___redArg();
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t l_Lean_isProtected(lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Environment_containsOnBranch(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_mkPrivateNameCore(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_replacePrefix(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_beq___boxed(lean_object*, lean_object*);
lean_object* l_List_eraseDupsBy___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_rootNamespace;
lean_object* l_List_find_x3f___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_KVMap_instValueBool;
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_logWarning___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Option_getM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
uint8_t l_Lean_Environment_isNamespace(lean_object*, lean_object*);
uint8_t l_Lean_initializing();
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName(lean_object*);
lean_object* l_Lean_Name_revIter(lean_object*);
lean_object* l_Lean_Name_appendCore(lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_pure(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_lift(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadEnvOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_lift___redArg___lam__0(lean_object*, lean_object*);
lean_object* l_Lean_instMonadOptionsOfMonadLift___redArg(lean_object*, lean_object*);
lean_object* l_Lean_instMonadLogOfMonadLift___redArg(lean_object*, lean_object*);
lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Name_instToString___lam__0(lean_object*);
lean_object* l_List_filterMapTR_go___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instAlternative___redArg(lean_object*);
lean_object* l_Option_isNone___boxed(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwReservedNameNotAvailable___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "failed to declare `"};
static const lean_object* l_Lean_throwReservedNameNotAvailable___redArg___closed__0 = (const lean_object*)&l_Lean_throwReservedNameNotAvailable___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwReservedNameNotAvailable___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwReservedNameNotAvailable___redArg___closed__1;
static const lean_string_object l_Lean_throwReservedNameNotAvailable___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "` because `"};
static const lean_object* l_Lean_throwReservedNameNotAvailable___redArg___closed__2 = (const lean_object*)&l_Lean_throwReservedNameNotAvailable___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwReservedNameNotAvailable___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwReservedNameNotAvailable___redArg___closed__3;
static const lean_string_object l_Lean_throwReservedNameNotAvailable___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "` has already been declared"};
static const lean_object* l_Lean_throwReservedNameNotAvailable___redArg___closed__4 = (const lean_object*)&l_Lean_throwReservedNameNotAvailable___redArg___closed__4_value;
static lean_once_cell_t l_Lean_throwReservedNameNotAvailable___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwReservedNameNotAvailable___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_throwReservedNameNotAvailable___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwReservedNameNotAvailable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef;
static const lean_string_object l_Lean_registerReservedNamePredicate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 110, .m_capacity = 110, .m_length = 109, .m_data = "failed to register reserved name suffix predicate, this operation can only be performed during initialization"};
static const lean_object* l_Lean_registerReservedNamePredicate___closed__0 = (const lean_object*)&l_Lean_registerReservedNamePredicate___closed__0_value;
static lean_once_cell_t l_Lean_registerReservedNamePredicate___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerReservedNamePredicate___closed__1;
LEAN_EXPORT lean_object* l_Lean_registerReservedNamePredicate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerReservedNamePredicate___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ResolveName"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__6_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(33, 177, 204, 170, 165, 172, 163, 11)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__6_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__6_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__7_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__6_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(196, 116, 196, 114, 71, 43, 230, 17)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__7_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__7_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__8_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__7_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(165, 182, 208, 129, 167, 183, 199, 41)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__8_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__8_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_initFn___closed__9_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "reservedNamePredsExt"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__9_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__9_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__10_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__8_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__9_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(234, 95, 79, 214, 117, 203, 5, 233)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__10_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__10_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_isReservedNameCandidate___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isReservedNameCandidate___closed__0;
LEAN_EXPORT uint8_t l_Lean_isReservedNameCandidate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isReservedNameCandidate___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_is_reserved_name(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isReservedName___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_addAliasEntry_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_addAliasEntry_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addAliasEntry(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed(lean_object*);
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "aliasExtension"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(255, 78, 120, 122, 20, 252, 110, 252)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_addAliasEntry, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_aliasExtension;
LEAN_EXPORT lean_object* l_Lean_addAlias___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addAlias(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_getAliasState___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getAliasState___closed__0;
static lean_once_cell_t l_Lean_getAliasState___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getAliasState___closed__1;
static lean_once_cell_t l_Lean_getAliasState___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getAliasState___closed__2;
static lean_once_cell_t l_Lean_getAliasState___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getAliasState___closed__3;
LEAN_EXPORT lean_object* l_Lean_getAliasState(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAliasState___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_getAliases_spec__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_getAliases_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAliases(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_getAliases___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRevAliases___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRevAliases___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRevAliases(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRevAliases___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "backward"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "privateInPublic"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 137, 140, 74, 72, 128, 49, 11)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 227, .m_capacity = 227, .m_length = 226, .m_data = "(module system) Export `private` declarations, allowing for arbitrary access to them while code is being ported to the module system. Such accesses will generate warnings\n    unless `backward.privateInPublic.warn` is disabled."};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(213, 127, 67, 6, 186, 49, 191, 64)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(131, 161, 136, 183, 131, 203, 158, 84)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(94, 154, 217, 244, 61, 155, 3, 144)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_backward_privateInPublic;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "warn"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 137, 140, 74, 72, 128, 49, 11)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(44, 52, 68, 203, 224, 27, 156, 169)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 126, .m_capacity = 126, .m_length = 125, .m_data = "(module system) Warn on accesses to `private` declarations that are allowed only by `backward.privateInPublic` being enabled."};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(213, 127, 67, 6, 186, 49, 191, 64)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(131, 161, 136, 183, 131, 203, 158, 84)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(94, 154, 217, 244, 61, 155, 3, 144)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(50, 1, 203, 3, 164, 240, 100, 244)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_backward_privateInPublic_warn;
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0___closed__0 = (const lean_object*)&l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveGlobalName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_ResolveName_resolveNamespaceUsingScope_x3f_spec__0(lean_object*);
static const lean_string_object l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.ResolveName"};
static const lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0 = (const lean_object*)&l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0_value;
static const lean_string_object l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "Lean.ResolveName.resolveNamespaceUsingScope\?"};
static const lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__1 = (const lean_object*)&l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__1_value;
static const lean_string_object l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2 = (const lean_object*)&l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2_value;
static lean_once_cell_t l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3;
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingOpenDecls___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespace(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespace___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadResolveNameOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadResolveNameOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_checkPrivateInPublic___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Private declaration `"};
static const lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_checkPrivateInPublic___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1;
static const lean_string_object l_Lean_checkPrivateInPublic___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 167, .m_capacity = 167, .m_length = 166, .m_data = "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning."};
static const lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_checkPrivateInPublic___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_resolveGlobalName___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_resolveGlobalName___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_resolveGlobalName___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveGlobalName___redArg___closed__0 = (const lean_object*)&l_Lean_resolveGlobalName___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_resolveNamespaceCore___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "unknown namespace `"};
static const lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_resolveNamespaceCore___redArg___lam__1___closed__0_value;
static const lean_string_object l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_resolveNamespace___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_resolveNamespace___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveNamespace___redArg___closed__0 = (const lean_object*)&l_Lean_resolveNamespace___redArg___closed__0_value;
static const lean_array_object l_Lean_resolveNamespace___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_resolveNamespace___redArg___closed__1 = (const lean_object*)&l_Lean_resolveNamespace___redArg___closed__1_value;
static const lean_string_object l_Lean_resolveNamespace___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "expected identifier"};
static const lean_object* l_Lean_resolveNamespace___redArg___closed__2 = (const lean_object*)&l_Lean_resolveNamespace___redArg___closed__2_value;
static const lean_ctor_object l_Lean_resolveNamespace___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_resolveNamespace___redArg___closed__2_value)}};
static const lean_object* l_Lean_resolveNamespace___redArg___closed__3 = (const lean_object*)&l_Lean_resolveNamespace___redArg___closed__3_value;
static lean_once_cell_t l_Lean_resolveNamespace___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_resolveNamespace___redArg___closed__4;
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "ambiguous namespace `"};
static const lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "`, possible interpretations: `"};
static const lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_resolveUniqueNamespace___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_instToString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveUniqueNamespace___redArg___closed__0 = (const lean_object*)&l_Lean_resolveUniqueNamespace___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_filterFieldList___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_filterFieldList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_filterFieldList___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_filterFieldList___redArg___closed__0 = (const lean_object*)&l_Lean_filterFieldList___redArg___closed__0_value;
static const lean_closure_object l_Lean_filterFieldList___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_filterFieldList___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_filterFieldList___redArg___closed__1 = (const lean_object*)&l_Lean_filterFieldList___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___redArg___lam__0(lean_object*);
static const lean_closure_object l_Lean_ensureNoOverload___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ensureNoOverload___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ensureNoOverload___redArg___closed__0 = (const lean_object*)&l_Lean_ensureNoOverload___redArg___closed__0_value;
static const lean_string_object l_Lean_ensureNoOverload___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Ambiguous identifier `"};
static const lean_object* l_Lean_ensureNoOverload___redArg___closed__1 = (const lean_object*)&l_Lean_ensureNoOverload___redArg___closed__1_value;
static lean_once_cell_t l_Lean_ensureNoOverload___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ensureNoOverload___redArg___closed__2;
static const lean_string_object l_Lean_ensureNoOverload___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "`; possible interpretations: "};
static const lean_object* l_Lean_ensureNoOverload___redArg___closed__3 = (const lean_object*)&l_Lean_ensureNoOverload___redArg___closed__3_value;
static lean_once_cell_t l_Lean_ensureNoOverload___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ensureNoOverload___redArg___closed__4;
static const lean_closure_object l_Lean_ensureNoOverload___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_ofExpr, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ensureNoOverload___redArg___closed__5 = (const lean_object*)&l_Lean_ensureNoOverload___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_preprocessSyntaxAndResolve___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_preprocessSyntaxAndResolve___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___closed__0 = (const lean_object*)&l_Lean_preprocessSyntaxAndResolve___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ensureNonAmbiguous___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.ensureNonAmbiguous"};
static const lean_object* l_Lean_ensureNonAmbiguous___redArg___closed__0 = (const lean_object*)&l_Lean_ensureNonAmbiguous___redArg___closed__0_value;
static lean_once_cell_t l_Lean_ensureNonAmbiguous___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ensureNonAmbiguous___redArg___closed__1;
static const lean_closure_object l_Lean_ensureNonAmbiguous___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_dbgToString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ensureNonAmbiguous___redArg___closed__2 = (const lean_object*)&l_Lean_ensureNonAmbiguous___redArg___closed__2_value;
static const lean_string_object l_Lean_ensureNonAmbiguous___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ambiguous identifier `"};
static const lean_object* l_Lean_ensureNonAmbiguous___redArg___closed__3 = (const lean_object*)&l_Lean_ensureNonAmbiguous___redArg___closed__3_value;
static const lean_string_object l_Lean_ensureNonAmbiguous___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "`, possible interpretations: "};
static const lean_object* l_Lean_ensureNonAmbiguous___redArg___closed__4 = (const lean_object*)&l_Lean_ensureNonAmbiguous___redArg___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__0_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__1 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__1_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__2 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__2_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__3 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__3_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__4 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__4_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__5 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__5_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__6 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__6_value;
static const lean_ctor_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__0_value),((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__1_value)}};
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__7 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__7_value;
static const lean_ctor_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__7_value),((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__2_value),((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__3_value),((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__4_value),((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__5_value)}};
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__8 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__8_value;
static const lean_ctor_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__8_value),((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__6_value)}};
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___closed__0 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___closed__0_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_resolveLocalNameCore___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___closed__1 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__0(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__0_value)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__1 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6___boxed(lean_object**);
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Option_isNone___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = ((lean_object*)(l_Lean_throwReservedNameNotAvailable___redArg___closed__0));
v___x_3_ = l_Lean_stringToMessageData(v___x_2_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__3(void){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = ((lean_object*)(l_Lean_throwReservedNameNotAvailable___redArg___closed__2));
v___x_6_ = l_Lean_stringToMessageData(v___x_5_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__5(void){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_8_ = ((lean_object*)(l_Lean_throwReservedNameNotAvailable___redArg___closed__4));
v___x_9_ = l_Lean_stringToMessageData(v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwReservedNameNotAvailable___redArg(lean_object* v_inst_10_, lean_object* v_inst_11_, lean_object* v_declName_12_, lean_object* v_reservedName_13_){
_start:
{
lean_object* v___x_14_; uint8_t v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; uint8_t v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_14_ = lean_obj_once(&l_Lean_throwReservedNameNotAvailable___redArg___closed__1, &l_Lean_throwReservedNameNotAvailable___redArg___closed__1_once, _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__1);
v___x_15_ = 0;
v___x_16_ = l_Lean_MessageData_ofConstName(v_declName_12_, v___x_15_);
v___x_17_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_14_);
lean_ctor_set(v___x_17_, 1, v___x_16_);
v___x_18_ = lean_obj_once(&l_Lean_throwReservedNameNotAvailable___redArg___closed__3, &l_Lean_throwReservedNameNotAvailable___redArg___closed__3_once, _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__3);
v___x_19_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_19_, 0, v___x_17_);
lean_ctor_set(v___x_19_, 1, v___x_18_);
v___x_20_ = 1;
v___x_21_ = l_Lean_MessageData_ofConstName(v_reservedName_13_, v___x_20_);
v___x_22_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_22_, 0, v___x_19_);
lean_ctor_set(v___x_22_, 1, v___x_21_);
v___x_23_ = lean_obj_once(&l_Lean_throwReservedNameNotAvailable___redArg___closed__5, &l_Lean_throwReservedNameNotAvailable___redArg___closed__5_once, _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__5);
v___x_24_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_24_, 0, v___x_22_);
lean_ctor_set(v___x_24_, 1, v___x_23_);
v___x_25_ = l_Lean_throwError___redArg(v_inst_10_, v_inst_11_, v___x_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwReservedNameNotAvailable(lean_object* v_m_26_, lean_object* v_inst_27_, lean_object* v_inst_28_, lean_object* v_declName_29_, lean_object* v_reservedName_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_throwReservedNameNotAvailable___redArg(v_inst_27_, v_inst_28_, v_declName_29_, v_reservedName_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___redArg___lam__0(lean_object* v_reservedName_32_, lean_object* v_toPure_33_, lean_object* v_inst_34_, lean_object* v_inst_35_, lean_object* v_declName_36_, lean_object* v_____do__lift_37_){
_start:
{
uint8_t v___x_38_; uint8_t v___x_39_; 
v___x_38_ = 1;
v___x_39_ = l_Lean_Environment_contains(v_____do__lift_37_, v_reservedName_32_, v___x_38_);
if (v___x_39_ == 0)
{
lean_object* v___x_40_; lean_object* v___x_41_; 
lean_dec(v_declName_36_);
lean_dec_ref(v_inst_35_);
lean_dec_ref(v_inst_34_);
lean_dec(v_reservedName_32_);
v___x_40_ = lean_box(0);
v___x_41_ = lean_apply_2(v_toPure_33_, lean_box(0), v___x_40_);
return v___x_41_;
}
else
{
lean_object* v___x_42_; 
lean_dec(v_toPure_33_);
v___x_42_ = l_Lean_throwReservedNameNotAvailable___redArg(v_inst_34_, v_inst_35_, v_declName_36_, v_reservedName_32_);
return v___x_42_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___redArg___lam__0___boxed(lean_object* v_reservedName_43_, lean_object* v_toPure_44_, lean_object* v_inst_45_, lean_object* v_inst_46_, lean_object* v_declName_47_, lean_object* v_____do__lift_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l_Lean_ensureReservedNameAvailable___redArg___lam__0(v_reservedName_43_, v_toPure_44_, v_inst_45_, v_inst_46_, v_declName_47_, v_____do__lift_48_);
lean_dec_ref(v_____do__lift_48_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___redArg(lean_object* v_inst_50_, lean_object* v_inst_51_, lean_object* v_inst_52_, lean_object* v_declName_53_, lean_object* v_suffix_54_){
_start:
{
lean_object* v_toApplicative_55_; lean_object* v_toBind_56_; lean_object* v_getEnv_57_; lean_object* v_toPure_58_; lean_object* v_reservedName_59_; lean_object* v___f_60_; lean_object* v___x_61_; 
v_toApplicative_55_ = lean_ctor_get(v_inst_50_, 0);
v_toBind_56_ = lean_ctor_get(v_inst_50_, 1);
lean_inc(v_toBind_56_);
v_getEnv_57_ = lean_ctor_get(v_inst_51_, 0);
lean_inc(v_getEnv_57_);
lean_dec_ref(v_inst_51_);
v_toPure_58_ = lean_ctor_get(v_toApplicative_55_, 1);
lean_inc(v_toPure_58_);
lean_inc(v_declName_53_);
v_reservedName_59_ = l_Lean_Name_str___override(v_declName_53_, v_suffix_54_);
v___f_60_ = lean_alloc_closure((void*)(l_Lean_ensureReservedNameAvailable___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_60_, 0, v_reservedName_59_);
lean_closure_set(v___f_60_, 1, v_toPure_58_);
lean_closure_set(v___f_60_, 2, v_inst_50_);
lean_closure_set(v___f_60_, 3, v_inst_52_);
lean_closure_set(v___f_60_, 4, v_declName_53_);
v___x_61_ = lean_apply_4(v_toBind_56_, lean_box(0), lean_box(0), v_getEnv_57_, v___f_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable(lean_object* v_m_62_, lean_object* v_inst_63_, lean_object* v_inst_64_, lean_object* v_inst_65_, lean_object* v_declName_66_, lean_object* v_suffix_67_){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = l_Lean_ensureReservedNameAvailable___redArg(v_inst_63_, v_inst_64_, v_inst_65_, v_declName_66_, v_suffix_67_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_72_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_));
v___x_73_ = lean_st_mk_ref(v___x_72_);
v___x_74_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_74_, 0, v___x_73_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2____boxed(lean_object* v_a_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_();
return v_res_76_;
}
}
static lean_object* _init_l_Lean_registerReservedNamePredicate___closed__1(void){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_78_ = ((lean_object*)(l_Lean_registerReservedNamePredicate___closed__0));
v___x_79_ = lean_mk_io_user_error(v___x_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerReservedNamePredicate(lean_object* v_isCandidate_80_, lean_object* v_isReserved_81_){
_start:
{
uint8_t v___x_83_; 
v___x_83_ = l_Lean_initializing();
if (v___x_83_ == 0)
{
lean_object* v___x_84_; lean_object* v___x_85_; 
lean_dec_ref(v_isReserved_81_);
lean_dec_ref(v_isCandidate_80_);
v___x_84_ = lean_obj_once(&l_Lean_registerReservedNamePredicate___closed__1, &l_Lean_registerReservedNamePredicate___closed__1_once, _init_l_Lean_registerReservedNamePredicate___closed__1);
v___x_85_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
return v___x_85_;
}
else
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_86_ = l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef;
v___x_87_ = lean_st_ref_take(v___x_86_);
v___x_88_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_88_, 0, v_isCandidate_80_);
lean_ctor_set(v___x_88_, 1, v_isReserved_81_);
v___x_89_ = lean_array_push(v___x_87_, v___x_88_);
v___x_90_ = lean_st_ref_put(v___x_86_, v___x_89_);
v___x_91_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_91_, 0, v___x_90_);
return v___x_91_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerReservedNamePredicate___boxed(lean_object* v_isCandidate_92_, lean_object* v_isReserved_93_, lean_object* v_a_94_){
_start:
{
lean_object* v_res_95_; 
v_res_95_ = l_Lean_registerReservedNamePredicate(v_isCandidate_92_, v_isReserved_93_);
return v_res_95_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(lean_object* v___x_96_){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_98_ = lean_st_ref_get(v___x_96_);
v___x_99_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed(lean_object* v___x_100_, lean_object* v___y_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(v___x_100_);
lean_dec(v___x_100_);
return v_res_102_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_103_; lean_object* v___f_104_; 
v___x_103_ = l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef;
v___f_104_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_104_, 0, v___x_103_);
return v___f_104_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; uint8_t v___x_132_; uint8_t v___x_133_; lean_object* v___x_134_; 
v___f_128_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_);
v___x_129_ = lean_box(0);
v___x_130_ = lean_box(2);
v___x_131_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_initFn___closed__10_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_));
v___x_132_ = 0;
v___x_133_ = 1;
v___x_134_ = l_Lean_registerEnvExtension___redArg(v___f_128_, v___x_129_, v___x_130_, v___x_131_, v___x_132_, v___x_133_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed(lean_object* v_a_135_){
_start:
{
lean_object* v_res_136_; 
v_res_136_ = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_();
return v_res_136_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0(lean_object* v_s_137_, lean_object* v_as_138_, size_t v_i_139_, size_t v_stop_140_){
_start:
{
uint8_t v___x_141_; 
v___x_141_ = lean_usize_dec_eq(v_i_139_, v_stop_140_);
if (v___x_141_ == 0)
{
lean_object* v___x_142_; lean_object* v_isCandidate_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_142_ = lean_array_uget_borrowed(v_as_138_, v_i_139_);
v_isCandidate_143_ = lean_ctor_get(v___x_142_, 0);
lean_inc_ref(v_isCandidate_143_);
lean_inc_ref(v_s_137_);
v___x_144_ = lean_apply_1(v_isCandidate_143_, v_s_137_);
v___x_145_ = lean_unbox(v___x_144_);
if (v___x_145_ == 0)
{
size_t v___x_146_; size_t v___x_147_; 
v___x_146_ = ((size_t)1ULL);
v___x_147_ = lean_usize_add(v_i_139_, v___x_146_);
v_i_139_ = v___x_147_;
goto _start;
}
else
{
uint8_t v___x_149_; 
lean_dec_ref(v_s_137_);
v___x_149_ = lean_unbox(v___x_144_);
return v___x_149_;
}
}
else
{
uint8_t v___x_150_; 
lean_dec_ref(v_s_137_);
v___x_150_ = 0;
return v___x_150_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0___boxed(lean_object* v_s_151_, lean_object* v_as_152_, lean_object* v_i_153_, lean_object* v_stop_154_){
_start:
{
size_t v_i_boxed_155_; size_t v_stop_boxed_156_; uint8_t v_res_157_; lean_object* v_r_158_; 
v_i_boxed_155_ = lean_unbox_usize(v_i_153_);
lean_dec(v_i_153_);
v_stop_boxed_156_ = lean_unbox_usize(v_stop_154_);
lean_dec(v_stop_154_);
v_res_157_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0(v_s_151_, v_as_152_, v_i_boxed_155_, v_stop_boxed_156_);
lean_dec_ref(v_as_152_);
v_r_158_ = lean_box(v_res_157_);
return v_r_158_;
}
}
static lean_object* _init_l_Lean_isReservedNameCandidate___closed__0(void){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = l_Array_instInhabited___redArg();
return v___x_159_;
}
}
LEAN_EXPORT uint8_t l_Lean_isReservedNameCandidate(lean_object* v_env_160_, lean_object* v_s_161_){
_start:
{
lean_object* v___x_162_; lean_object* v_asyncMode_163_; lean_object* v___x_164_; lean_object* v___x_165_; uint8_t v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; 
v___x_162_ = l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt;
v_asyncMode_163_ = lean_ctor_get(v___x_162_, 2);
v___x_164_ = lean_obj_once(&l_Lean_isReservedNameCandidate___closed__0, &l_Lean_isReservedNameCandidate___closed__0_once, _init_l_Lean_isReservedNameCandidate___closed__0);
v___x_165_ = lean_box(0);
v___x_166_ = 0;
v___x_167_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_164_, v___x_162_, v_env_160_, v_asyncMode_163_, v___x_165_, v___x_166_);
v___x_168_ = lean_unsigned_to_nat(0u);
v___x_169_ = lean_array_get_size(v___x_167_);
v___x_170_ = lean_nat_dec_lt(v___x_168_, v___x_169_);
if (v___x_170_ == 0)
{
lean_dec(v___x_167_);
lean_dec_ref(v_s_161_);
return v___x_170_;
}
else
{
if (v___x_170_ == 0)
{
lean_dec(v___x_167_);
lean_dec_ref(v_s_161_);
return v___x_170_;
}
else
{
size_t v___x_171_; size_t v___x_172_; uint8_t v___x_173_; 
v___x_171_ = ((size_t)0ULL);
v___x_172_ = lean_usize_of_nat(v___x_169_);
v___x_173_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0(v_s_161_, v___x_167_, v___x_171_, v___x_172_);
lean_dec(v___x_167_);
return v___x_173_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isReservedNameCandidate___boxed(lean_object* v_env_174_, lean_object* v_s_175_){
_start:
{
uint8_t v_res_176_; lean_object* v_r_177_; 
v_res_176_ = l_Lean_isReservedNameCandidate(v_env_174_, v_s_175_);
lean_dec_ref(v_env_174_);
v_r_177_ = lean_box(v_res_176_);
return v_r_177_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0(lean_object* v_str_178_, lean_object* v_env_179_, lean_object* v_name_180_, lean_object* v_as_181_, size_t v_i_182_, size_t v_stop_183_){
_start:
{
uint8_t v___x_188_; 
v___x_188_ = lean_usize_dec_eq(v_i_182_, v_stop_183_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; lean_object* v_isCandidate_190_; lean_object* v_isReserved_191_; lean_object* v___x_192_; uint8_t v___x_193_; 
v___x_189_ = lean_array_uget_borrowed(v_as_181_, v_i_182_);
v_isCandidate_190_ = lean_ctor_get(v___x_189_, 0);
v_isReserved_191_ = lean_ctor_get(v___x_189_, 1);
lean_inc_ref(v_isCandidate_190_);
lean_inc_ref(v_str_178_);
v___x_192_ = lean_apply_1(v_isCandidate_190_, v_str_178_);
v___x_193_ = lean_unbox(v___x_192_);
if (v___x_193_ == 0)
{
goto v___jp_184_;
}
else
{
lean_object* v___x_194_; uint8_t v___x_195_; 
lean_inc_ref(v_isReserved_191_);
lean_inc(v_name_180_);
lean_inc_ref(v_env_179_);
v___x_194_ = lean_apply_2(v_isReserved_191_, v_env_179_, v_name_180_);
v___x_195_ = lean_unbox(v___x_194_);
if (v___x_195_ == 0)
{
goto v___jp_184_;
}
else
{
uint8_t v___x_196_; 
lean_dec_ref(v_str_178_);
v___x_196_ = lean_unbox(v___x_194_);
return v___x_196_;
}
}
}
else
{
uint8_t v___x_197_; 
lean_dec_ref(v_str_178_);
v___x_197_ = 0;
return v___x_197_;
}
v___jp_184_:
{
size_t v___x_185_; size_t v___x_186_; 
v___x_185_ = ((size_t)1ULL);
v___x_186_ = lean_usize_add(v_i_182_, v___x_185_);
v_i_182_ = v___x_186_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0___boxed(lean_object* v_str_198_, lean_object* v_env_199_, lean_object* v_name_200_, lean_object* v_as_201_, lean_object* v_i_202_, lean_object* v_stop_203_){
_start:
{
size_t v_i_boxed_204_; size_t v_stop_boxed_205_; uint8_t v_res_206_; lean_object* v_r_207_; 
v_i_boxed_204_ = lean_unbox_usize(v_i_202_);
lean_dec(v_i_202_);
v_stop_boxed_205_ = lean_unbox_usize(v_stop_203_);
lean_dec(v_stop_203_);
v_res_206_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0(v_str_198_, v_env_199_, v_name_200_, v_as_201_, v_i_boxed_204_, v_stop_boxed_205_);
lean_dec_ref(v_as_201_);
lean_dec(v_name_200_);
lean_dec_ref(v_env_199_);
v_r_207_ = lean_box(v_res_206_);
return v_r_207_;
}
}
LEAN_EXPORT uint8_t lean_is_reserved_name(lean_object* v_env_208_, lean_object* v_name_209_){
_start:
{
if (lean_obj_tag(v_name_209_) == 1)
{
lean_object* v_str_210_; lean_object* v___x_211_; lean_object* v_asyncMode_212_; lean_object* v___x_213_; lean_object* v___x_214_; uint8_t v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; uint8_t v___x_219_; 
v_str_210_ = lean_ctor_get(v_name_209_, 1);
v___x_211_ = l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt;
v_asyncMode_212_ = lean_ctor_get(v___x_211_, 2);
v___x_213_ = lean_obj_once(&l_Lean_isReservedNameCandidate___closed__0, &l_Lean_isReservedNameCandidate___closed__0_once, _init_l_Lean_isReservedNameCandidate___closed__0);
v___x_214_ = lean_box(0);
v___x_215_ = 0;
v___x_216_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_213_, v___x_211_, v_env_208_, v_asyncMode_212_, v___x_214_, v___x_215_);
v___x_217_ = lean_unsigned_to_nat(0u);
v___x_218_ = lean_array_get_size(v___x_216_);
v___x_219_ = lean_nat_dec_lt(v___x_217_, v___x_218_);
if (v___x_219_ == 0)
{
lean_dec(v___x_216_);
return v___x_219_;
}
else
{
if (v___x_219_ == 0)
{
lean_dec(v___x_216_);
return v___x_219_;
}
else
{
size_t v___x_220_; size_t v___x_221_; uint8_t v___x_222_; 
v___x_220_ = ((size_t)0ULL);
v___x_221_ = lean_usize_of_nat(v___x_218_);
lean_inc_ref(v_str_210_);
v___x_222_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0(v_str_210_, v_env_208_, v_name_209_, v___x_216_, v___x_220_, v___x_221_);
lean_dec(v___x_216_);
return v___x_222_;
}
}
}
else
{
uint8_t v___x_223_; 
v___x_223_ = 0;
return v___x_223_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isReservedName___boxed(lean_object* v_env_224_, lean_object* v_name_225_){
_start:
{
uint8_t v_res_226_; lean_object* v_r_227_; 
v_res_226_ = lean_is_reserved_name(v_env_224_, v_name_225_);
lean_dec(v_name_225_);
lean_dec_ref(v_env_224_);
v_r_227_ = lean_box(v_res_226_);
return v_r_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11___redArg(lean_object* v_x_228_, lean_object* v_x_229_, lean_object* v_x_230_, lean_object* v_x_231_){
_start:
{
lean_object* v_ks_232_; lean_object* v_vs_233_; lean_object* v___x_235_; uint8_t v_isShared_236_; uint8_t v_isSharedCheck_257_; 
v_ks_232_ = lean_ctor_get(v_x_228_, 0);
v_vs_233_ = lean_ctor_get(v_x_228_, 1);
v_isSharedCheck_257_ = !lean_is_exclusive(v_x_228_);
if (v_isSharedCheck_257_ == 0)
{
v___x_235_ = v_x_228_;
v_isShared_236_ = v_isSharedCheck_257_;
goto v_resetjp_234_;
}
else
{
lean_inc(v_vs_233_);
lean_inc(v_ks_232_);
lean_dec(v_x_228_);
v___x_235_ = lean_box(0);
v_isShared_236_ = v_isSharedCheck_257_;
goto v_resetjp_234_;
}
v_resetjp_234_:
{
lean_object* v___x_237_; uint8_t v___x_238_; 
v___x_237_ = lean_array_get_size(v_ks_232_);
v___x_238_ = lean_nat_dec_lt(v_x_229_, v___x_237_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_242_; 
lean_dec(v_x_229_);
v___x_239_ = lean_array_push(v_ks_232_, v_x_230_);
v___x_240_ = lean_array_push(v_vs_233_, v_x_231_);
if (v_isShared_236_ == 0)
{
lean_ctor_set(v___x_235_, 1, v___x_240_);
lean_ctor_set(v___x_235_, 0, v___x_239_);
v___x_242_ = v___x_235_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v___x_239_);
lean_ctor_set(v_reuseFailAlloc_243_, 1, v___x_240_);
v___x_242_ = v_reuseFailAlloc_243_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
return v___x_242_;
}
}
else
{
lean_object* v_k_x27_244_; uint8_t v___x_245_; 
v_k_x27_244_ = lean_array_fget_borrowed(v_ks_232_, v_x_229_);
v___x_245_ = lean_name_eq(v_x_230_, v_k_x27_244_);
if (v___x_245_ == 0)
{
lean_object* v___x_247_; 
if (v_isShared_236_ == 0)
{
v___x_247_ = v___x_235_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v_ks_232_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v_vs_233_);
v___x_247_ = v_reuseFailAlloc_251_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_248_ = lean_unsigned_to_nat(1u);
v___x_249_ = lean_nat_add(v_x_229_, v___x_248_);
lean_dec(v_x_229_);
v_x_228_ = v___x_247_;
v_x_229_ = v___x_249_;
goto _start;
}
}
else
{
lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_255_; 
v___x_252_ = lean_array_fset(v_ks_232_, v_x_229_, v_x_230_);
v___x_253_ = lean_array_fset(v_vs_233_, v_x_229_, v_x_231_);
lean_dec(v_x_229_);
if (v_isShared_236_ == 0)
{
lean_ctor_set(v___x_235_, 1, v___x_253_);
lean_ctor_set(v___x_235_, 0, v___x_252_);
v___x_255_ = v___x_235_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v___x_252_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v___x_253_);
v___x_255_ = v_reuseFailAlloc_256_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
return v___x_255_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9___redArg(lean_object* v_n_258_, lean_object* v_k_259_, lean_object* v_v_260_){
_start:
{
lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_261_ = lean_unsigned_to_nat(0u);
v___x_262_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11___redArg(v_n_258_, v___x_261_, v_k_259_, v_v_260_);
return v___x_262_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_263_; 
v___x_263_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(lean_object* v_x_264_, size_t v_x_265_, size_t v_x_266_, lean_object* v_x_267_, lean_object* v_x_268_){
_start:
{
if (lean_obj_tag(v_x_264_) == 0)
{
lean_object* v_es_269_; size_t v___x_270_; size_t v___x_271_; lean_object* v_j_272_; lean_object* v___x_273_; uint8_t v___x_274_; 
v_es_269_ = lean_ctor_get(v_x_264_, 0);
v___x_270_ = ((size_t)31ULL);
v___x_271_ = lean_usize_land(v_x_265_, v___x_270_);
v_j_272_ = lean_usize_to_nat(v___x_271_);
v___x_273_ = lean_array_get_size(v_es_269_);
v___x_274_ = lean_nat_dec_lt(v_j_272_, v___x_273_);
if (v___x_274_ == 0)
{
lean_dec(v_j_272_);
lean_dec(v_x_268_);
lean_dec(v_x_267_);
return v_x_264_;
}
else
{
lean_object* v___x_276_; uint8_t v_isShared_277_; uint8_t v_isSharedCheck_313_; 
lean_inc_ref(v_es_269_);
v_isSharedCheck_313_ = !lean_is_exclusive(v_x_264_);
if (v_isSharedCheck_313_ == 0)
{
lean_object* v_unused_314_; 
v_unused_314_ = lean_ctor_get(v_x_264_, 0);
lean_dec(v_unused_314_);
v___x_276_ = v_x_264_;
v_isShared_277_ = v_isSharedCheck_313_;
goto v_resetjp_275_;
}
else
{
lean_dec(v_x_264_);
v___x_276_ = lean_box(0);
v_isShared_277_ = v_isSharedCheck_313_;
goto v_resetjp_275_;
}
v_resetjp_275_:
{
lean_object* v_v_278_; lean_object* v___x_279_; lean_object* v_xs_x27_280_; lean_object* v___y_282_; 
v_v_278_ = lean_array_fget(v_es_269_, v_j_272_);
v___x_279_ = lean_box(0);
v_xs_x27_280_ = lean_array_fset(v_es_269_, v_j_272_, v___x_279_);
switch(lean_obj_tag(v_v_278_))
{
case 0:
{
lean_object* v_key_287_; lean_object* v_val_288_; lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_298_; 
v_key_287_ = lean_ctor_get(v_v_278_, 0);
v_val_288_ = lean_ctor_get(v_v_278_, 1);
v_isSharedCheck_298_ = !lean_is_exclusive(v_v_278_);
if (v_isSharedCheck_298_ == 0)
{
v___x_290_ = v_v_278_;
v_isShared_291_ = v_isSharedCheck_298_;
goto v_resetjp_289_;
}
else
{
lean_inc(v_val_288_);
lean_inc(v_key_287_);
lean_dec(v_v_278_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_298_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
uint8_t v___x_292_; 
v___x_292_ = lean_name_eq(v_x_267_, v_key_287_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; lean_object* v___x_294_; 
lean_del_object(v___x_290_);
v___x_293_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_287_, v_val_288_, v_x_267_, v_x_268_);
v___x_294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_294_, 0, v___x_293_);
v___y_282_ = v___x_294_;
goto v___jp_281_;
}
else
{
lean_object* v___x_296_; 
lean_dec(v_val_288_);
lean_dec(v_key_287_);
if (v_isShared_291_ == 0)
{
lean_ctor_set(v___x_290_, 1, v_x_268_);
lean_ctor_set(v___x_290_, 0, v_x_267_);
v___x_296_ = v___x_290_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_x_267_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v_x_268_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
v___y_282_ = v___x_296_;
goto v___jp_281_;
}
}
}
}
case 1:
{
lean_object* v_node_299_; lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_311_; 
v_node_299_ = lean_ctor_get(v_v_278_, 0);
v_isSharedCheck_311_ = !lean_is_exclusive(v_v_278_);
if (v_isSharedCheck_311_ == 0)
{
v___x_301_ = v_v_278_;
v_isShared_302_ = v_isSharedCheck_311_;
goto v_resetjp_300_;
}
else
{
lean_inc(v_node_299_);
lean_dec(v_v_278_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_311_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
size_t v___x_303_; size_t v___x_304_; size_t v___x_305_; size_t v___x_306_; lean_object* v___x_307_; lean_object* v___x_309_; 
v___x_303_ = ((size_t)5ULL);
v___x_304_ = lean_usize_shift_right(v_x_265_, v___x_303_);
v___x_305_ = ((size_t)1ULL);
v___x_306_ = lean_usize_add(v_x_266_, v___x_305_);
v___x_307_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_node_299_, v___x_304_, v___x_306_, v_x_267_, v_x_268_);
if (v_isShared_302_ == 0)
{
lean_ctor_set(v___x_301_, 0, v___x_307_);
v___x_309_ = v___x_301_;
goto v_reusejp_308_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v___x_307_);
v___x_309_ = v_reuseFailAlloc_310_;
goto v_reusejp_308_;
}
v_reusejp_308_:
{
v___y_282_ = v___x_309_;
goto v___jp_281_;
}
}
}
default: 
{
lean_object* v___x_312_; 
v___x_312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_312_, 0, v_x_267_);
lean_ctor_set(v___x_312_, 1, v_x_268_);
v___y_282_ = v___x_312_;
goto v___jp_281_;
}
}
v___jp_281_:
{
lean_object* v___x_283_; lean_object* v___x_285_; 
v___x_283_ = lean_array_fset(v_xs_x27_280_, v_j_272_, v___y_282_);
lean_dec(v_j_272_);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 0, v___x_283_);
v___x_285_ = v___x_276_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v___x_283_);
v___x_285_ = v_reuseFailAlloc_286_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
return v___x_285_;
}
}
}
}
}
else
{
lean_object* v_ks_315_; lean_object* v_vs_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_334_; 
v_ks_315_ = lean_ctor_get(v_x_264_, 0);
v_vs_316_ = lean_ctor_get(v_x_264_, 1);
v_isSharedCheck_334_ = !lean_is_exclusive(v_x_264_);
if (v_isSharedCheck_334_ == 0)
{
v___x_318_ = v_x_264_;
v_isShared_319_ = v_isSharedCheck_334_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_vs_316_);
lean_inc(v_ks_315_);
lean_dec(v_x_264_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_334_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_321_; 
if (v_isShared_319_ == 0)
{
v___x_321_ = v___x_318_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_ks_315_);
lean_ctor_set(v_reuseFailAlloc_333_, 1, v_vs_316_);
v___x_321_ = v_reuseFailAlloc_333_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
lean_object* v_newNode_322_; size_t v___x_323_; uint8_t v___x_324_; 
v_newNode_322_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9___redArg(v___x_321_, v_x_267_, v_x_268_);
v___x_323_ = ((size_t)7ULL);
v___x_324_ = lean_usize_dec_le(v___x_323_, v_x_266_);
if (v___x_324_ == 0)
{
lean_object* v___x_325_; lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_325_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_322_);
v___x_326_ = lean_unsigned_to_nat(4u);
v___x_327_ = lean_nat_dec_lt(v___x_325_, v___x_326_);
lean_dec(v___x_325_);
if (v___x_327_ == 0)
{
lean_object* v_ks_328_; lean_object* v_vs_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v_ks_328_ = lean_ctor_get(v_newNode_322_, 0);
lean_inc_ref(v_ks_328_);
v_vs_329_ = lean_ctor_get(v_newNode_322_, 1);
lean_inc_ref(v_vs_329_);
lean_dec_ref(v_newNode_322_);
v___x_330_ = lean_unsigned_to_nat(0u);
v___x_331_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0);
v___x_332_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(v_x_266_, v_ks_328_, v_vs_329_, v___x_330_, v___x_331_);
lean_dec_ref(v_vs_329_);
lean_dec_ref(v_ks_328_);
return v___x_332_;
}
else
{
return v_newNode_322_;
}
}
else
{
return v_newNode_322_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(size_t v_depth_335_, lean_object* v_keys_336_, lean_object* v_vals_337_, lean_object* v_i_338_, lean_object* v_entries_339_){
_start:
{
lean_object* v___x_340_; uint8_t v___x_341_; 
v___x_340_ = lean_array_get_size(v_keys_336_);
v___x_341_ = lean_nat_dec_lt(v_i_338_, v___x_340_);
if (v___x_341_ == 0)
{
lean_dec(v_i_338_);
return v_entries_339_;
}
else
{
lean_object* v_k_342_; lean_object* v_v_343_; uint64_t v___y_345_; 
v_k_342_ = lean_array_fget_borrowed(v_keys_336_, v_i_338_);
v_v_343_ = lean_array_fget_borrowed(v_vals_337_, v_i_338_);
if (lean_obj_tag(v_k_342_) == 0)
{
uint64_t v___x_356_; 
v___x_356_ = 1723ULL;
v___y_345_ = v___x_356_;
goto v___jp_344_;
}
else
{
uint64_t v_hash_357_; 
v_hash_357_ = lean_ctor_get_uint64(v_k_342_, sizeof(void*)*2);
v___y_345_ = v_hash_357_;
goto v___jp_344_;
}
v___jp_344_:
{
size_t v_h_346_; size_t v___x_347_; lean_object* v___x_348_; size_t v___x_349_; size_t v___x_350_; size_t v___x_351_; size_t v_h_352_; lean_object* v___x_353_; lean_object* v___x_354_; 
v_h_346_ = lean_uint64_to_usize(v___y_345_);
v___x_347_ = ((size_t)5ULL);
v___x_348_ = lean_unsigned_to_nat(1u);
v___x_349_ = ((size_t)1ULL);
v___x_350_ = lean_usize_sub(v_depth_335_, v___x_349_);
v___x_351_ = lean_usize_mul(v___x_347_, v___x_350_);
v_h_352_ = lean_usize_shift_right(v_h_346_, v___x_351_);
v___x_353_ = lean_nat_add(v_i_338_, v___x_348_);
lean_dec(v_i_338_);
lean_inc(v_v_343_);
lean_inc(v_k_342_);
v___x_354_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_entries_339_, v_h_352_, v_depth_335_, v_k_342_, v_v_343_);
v_i_338_ = v___x_353_;
v_entries_339_ = v___x_354_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg___boxed(lean_object* v_depth_358_, lean_object* v_keys_359_, lean_object* v_vals_360_, lean_object* v_i_361_, lean_object* v_entries_362_){
_start:
{
size_t v_depth_boxed_363_; lean_object* v_res_364_; 
v_depth_boxed_363_ = lean_unbox_usize(v_depth_358_);
lean_dec(v_depth_358_);
v_res_364_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(v_depth_boxed_363_, v_keys_359_, v_vals_360_, v_i_361_, v_entries_362_);
lean_dec_ref(v_vals_360_);
lean_dec_ref(v_keys_359_);
return v_res_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_x_365_, lean_object* v_x_366_, lean_object* v_x_367_, lean_object* v_x_368_, lean_object* v_x_369_){
_start:
{
size_t v_x_1075__boxed_370_; size_t v_x_1076__boxed_371_; lean_object* v_res_372_; 
v_x_1075__boxed_370_ = lean_unbox_usize(v_x_366_);
lean_dec(v_x_366_);
v_x_1076__boxed_371_ = lean_unbox_usize(v_x_367_);
lean_dec(v_x_367_);
v_res_372_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_x_365_, v_x_1075__boxed_370_, v_x_1076__boxed_371_, v_x_368_, v_x_369_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(lean_object* v_x_373_, lean_object* v_x_374_, lean_object* v_x_375_){
_start:
{
uint64_t v___y_377_; 
if (lean_obj_tag(v_x_374_) == 0)
{
uint64_t v___x_381_; 
v___x_381_ = 1723ULL;
v___y_377_ = v___x_381_;
goto v___jp_376_;
}
else
{
uint64_t v_hash_382_; 
v_hash_382_ = lean_ctor_get_uint64(v_x_374_, sizeof(void*)*2);
v___y_377_ = v_hash_382_;
goto v___jp_376_;
}
v___jp_376_:
{
size_t v___x_378_; size_t v___x_379_; lean_object* v___x_380_; 
v___x_378_ = lean_uint64_to_usize(v___y_377_);
v___x_379_ = ((size_t)1ULL);
v___x_380_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_x_373_, v___x_378_, v___x_379_, v_x_374_, v_x_375_);
return v___x_380_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(lean_object* v_x_383_, lean_object* v_x_384_){
_start:
{
if (lean_obj_tag(v_x_384_) == 0)
{
return v_x_383_;
}
else
{
lean_object* v_key_385_; lean_object* v_value_386_; lean_object* v_tail_387_; lean_object* v___x_389_; uint8_t v_isShared_390_; uint8_t v_isSharedCheck_413_; 
v_key_385_ = lean_ctor_get(v_x_384_, 0);
v_value_386_ = lean_ctor_get(v_x_384_, 1);
v_tail_387_ = lean_ctor_get(v_x_384_, 2);
v_isSharedCheck_413_ = !lean_is_exclusive(v_x_384_);
if (v_isSharedCheck_413_ == 0)
{
v___x_389_ = v_x_384_;
v_isShared_390_ = v_isSharedCheck_413_;
goto v_resetjp_388_;
}
else
{
lean_inc(v_tail_387_);
lean_inc(v_value_386_);
lean_inc(v_key_385_);
lean_dec(v_x_384_);
v___x_389_ = lean_box(0);
v_isShared_390_ = v_isSharedCheck_413_;
goto v_resetjp_388_;
}
v_resetjp_388_:
{
lean_object* v___x_391_; uint64_t v___y_393_; 
v___x_391_ = lean_array_get_size(v_x_383_);
if (lean_obj_tag(v_key_385_) == 0)
{
uint64_t v___x_411_; 
v___x_411_ = 1723ULL;
v___y_393_ = v___x_411_;
goto v___jp_392_;
}
else
{
uint64_t v_hash_412_; 
v_hash_412_ = lean_ctor_get_uint64(v_key_385_, sizeof(void*)*2);
v___y_393_ = v_hash_412_;
goto v___jp_392_;
}
v___jp_392_:
{
uint64_t v___x_394_; uint64_t v___x_395_; uint64_t v_fold_396_; uint64_t v___x_397_; uint64_t v___x_398_; uint64_t v___x_399_; size_t v___x_400_; size_t v___x_401_; size_t v___x_402_; size_t v___x_403_; size_t v___x_404_; lean_object* v___x_405_; lean_object* v___x_407_; 
v___x_394_ = 32ULL;
v___x_395_ = lean_uint64_shift_right(v___y_393_, v___x_394_);
v_fold_396_ = lean_uint64_xor(v___y_393_, v___x_395_);
v___x_397_ = 16ULL;
v___x_398_ = lean_uint64_shift_right(v_fold_396_, v___x_397_);
v___x_399_ = lean_uint64_xor(v_fold_396_, v___x_398_);
v___x_400_ = lean_uint64_to_usize(v___x_399_);
v___x_401_ = lean_usize_of_nat(v___x_391_);
v___x_402_ = ((size_t)1ULL);
v___x_403_ = lean_usize_sub(v___x_401_, v___x_402_);
v___x_404_ = lean_usize_land(v___x_400_, v___x_403_);
v___x_405_ = lean_array_uget_borrowed(v_x_383_, v___x_404_);
lean_inc(v___x_405_);
if (v_isShared_390_ == 0)
{
lean_ctor_set(v___x_389_, 2, v___x_405_);
v___x_407_ = v___x_389_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v_key_385_);
lean_ctor_set(v_reuseFailAlloc_410_, 1, v_value_386_);
lean_ctor_set(v_reuseFailAlloc_410_, 2, v___x_405_);
v___x_407_ = v_reuseFailAlloc_410_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
lean_object* v___x_408_; 
v___x_408_ = lean_array_uset(v_x_383_, v___x_404_, v___x_407_);
v_x_383_ = v___x_408_;
v_x_384_ = v_tail_387_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(lean_object* v_i_414_, lean_object* v_source_415_, lean_object* v_target_416_){
_start:
{
lean_object* v___x_417_; uint8_t v___x_418_; 
v___x_417_ = lean_array_get_size(v_source_415_);
v___x_418_ = lean_nat_dec_lt(v_i_414_, v___x_417_);
if (v___x_418_ == 0)
{
lean_dec_ref(v_source_415_);
lean_dec(v_i_414_);
return v_target_416_;
}
else
{
lean_object* v_es_419_; lean_object* v___x_420_; lean_object* v_source_421_; lean_object* v_target_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v_es_419_ = lean_array_fget(v_source_415_, v_i_414_);
v___x_420_ = lean_box(0);
v_source_421_ = lean_array_fset(v_source_415_, v_i_414_, v___x_420_);
v_target_422_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(v_target_416_, v_es_419_);
v___x_423_ = lean_unsigned_to_nat(1u);
v___x_424_ = lean_nat_add(v_i_414_, v___x_423_);
lean_dec(v_i_414_);
v_i_414_ = v___x_424_;
v_source_415_ = v_source_421_;
v_target_416_ = v_target_422_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(lean_object* v_data_426_){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v_nbuckets_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_427_ = lean_array_get_size(v_data_426_);
v___x_428_ = lean_unsigned_to_nat(2u);
v_nbuckets_429_ = lean_nat_mul(v___x_427_, v___x_428_);
v___x_430_ = lean_unsigned_to_nat(0u);
v___x_431_ = lean_box(0);
v___x_432_ = lean_mk_array(v_nbuckets_429_, v___x_431_);
v___x_433_ = lean_array_propagate_mark(v_data_426_, v___x_432_);
v___x_434_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(v___x_430_, v_data_426_, v___x_433_);
return v___x_434_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(lean_object* v_a_435_, lean_object* v_x_436_){
_start:
{
if (lean_obj_tag(v_x_436_) == 0)
{
uint8_t v___x_437_; 
v___x_437_ = 0;
return v___x_437_;
}
else
{
lean_object* v_key_438_; lean_object* v_tail_439_; uint8_t v___x_440_; 
v_key_438_ = lean_ctor_get(v_x_436_, 0);
v_tail_439_ = lean_ctor_get(v_x_436_, 2);
v___x_440_ = lean_name_eq(v_key_438_, v_a_435_);
if (v___x_440_ == 0)
{
v_x_436_ = v_tail_439_;
goto _start;
}
else
{
return v___x_440_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg___boxed(lean_object* v_a_442_, lean_object* v_x_443_){
_start:
{
uint8_t v_res_444_; lean_object* v_r_445_; 
v_res_444_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(v_a_442_, v_x_443_);
lean_dec(v_x_443_);
lean_dec(v_a_442_);
v_r_445_ = lean_box(v_res_444_);
return v_r_445_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(lean_object* v_a_446_, lean_object* v_b_447_, lean_object* v_x_448_){
_start:
{
if (lean_obj_tag(v_x_448_) == 0)
{
lean_dec(v_b_447_);
lean_dec(v_a_446_);
return v_x_448_;
}
else
{
lean_object* v_key_449_; lean_object* v_value_450_; lean_object* v_tail_451_; lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_463_; 
v_key_449_ = lean_ctor_get(v_x_448_, 0);
v_value_450_ = lean_ctor_get(v_x_448_, 1);
v_tail_451_ = lean_ctor_get(v_x_448_, 2);
v_isSharedCheck_463_ = !lean_is_exclusive(v_x_448_);
if (v_isSharedCheck_463_ == 0)
{
v___x_453_ = v_x_448_;
v_isShared_454_ = v_isSharedCheck_463_;
goto v_resetjp_452_;
}
else
{
lean_inc(v_tail_451_);
lean_inc(v_value_450_);
lean_inc(v_key_449_);
lean_dec(v_x_448_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_463_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
uint8_t v___x_455_; 
v___x_455_ = lean_name_eq(v_key_449_, v_a_446_);
if (v___x_455_ == 0)
{
lean_object* v___x_456_; lean_object* v___x_458_; 
v___x_456_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(v_a_446_, v_b_447_, v_tail_451_);
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 2, v___x_456_);
v___x_458_ = v___x_453_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v_key_449_);
lean_ctor_set(v_reuseFailAlloc_459_, 1, v_value_450_);
lean_ctor_set(v_reuseFailAlloc_459_, 2, v___x_456_);
v___x_458_ = v_reuseFailAlloc_459_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
return v___x_458_;
}
}
else
{
lean_object* v___x_461_; 
lean_dec(v_value_450_);
lean_dec(v_key_449_);
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 1, v_b_447_);
lean_ctor_set(v___x_453_, 0, v_a_446_);
v___x_461_ = v___x_453_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_a_446_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v_b_447_);
lean_ctor_set(v_reuseFailAlloc_462_, 2, v_tail_451_);
v___x_461_ = v_reuseFailAlloc_462_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
return v___x_461_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(lean_object* v_m_464_, lean_object* v_a_465_, lean_object* v_b_466_){
_start:
{
lean_object* v_size_467_; lean_object* v_buckets_468_; lean_object* v___x_470_; uint8_t v_isShared_471_; uint8_t v_isSharedCheck_514_; 
v_size_467_ = lean_ctor_get(v_m_464_, 0);
v_buckets_468_ = lean_ctor_get(v_m_464_, 1);
v_isSharedCheck_514_ = !lean_is_exclusive(v_m_464_);
if (v_isSharedCheck_514_ == 0)
{
v___x_470_ = v_m_464_;
v_isShared_471_ = v_isSharedCheck_514_;
goto v_resetjp_469_;
}
else
{
lean_inc(v_buckets_468_);
lean_inc(v_size_467_);
lean_dec(v_m_464_);
v___x_470_ = lean_box(0);
v_isShared_471_ = v_isSharedCheck_514_;
goto v_resetjp_469_;
}
v_resetjp_469_:
{
lean_object* v___x_472_; uint64_t v___y_474_; 
v___x_472_ = lean_array_get_size(v_buckets_468_);
if (lean_obj_tag(v_a_465_) == 0)
{
uint64_t v___x_512_; 
v___x_512_ = 1723ULL;
v___y_474_ = v___x_512_;
goto v___jp_473_;
}
else
{
uint64_t v_hash_513_; 
v_hash_513_ = lean_ctor_get_uint64(v_a_465_, sizeof(void*)*2);
v___y_474_ = v_hash_513_;
goto v___jp_473_;
}
v___jp_473_:
{
uint64_t v___x_475_; uint64_t v___x_476_; uint64_t v_fold_477_; uint64_t v___x_478_; uint64_t v___x_479_; uint64_t v___x_480_; size_t v___x_481_; size_t v___x_482_; size_t v___x_483_; size_t v___x_484_; size_t v___x_485_; lean_object* v_bkt_486_; uint8_t v___x_487_; 
v___x_475_ = 32ULL;
v___x_476_ = lean_uint64_shift_right(v___y_474_, v___x_475_);
v_fold_477_ = lean_uint64_xor(v___y_474_, v___x_476_);
v___x_478_ = 16ULL;
v___x_479_ = lean_uint64_shift_right(v_fold_477_, v___x_478_);
v___x_480_ = lean_uint64_xor(v_fold_477_, v___x_479_);
v___x_481_ = lean_uint64_to_usize(v___x_480_);
v___x_482_ = lean_usize_of_nat(v___x_472_);
v___x_483_ = ((size_t)1ULL);
v___x_484_ = lean_usize_sub(v___x_482_, v___x_483_);
v___x_485_ = lean_usize_land(v___x_481_, v___x_484_);
v_bkt_486_ = lean_array_uget_borrowed(v_buckets_468_, v___x_485_);
v___x_487_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(v_a_465_, v_bkt_486_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; lean_object* v_size_x27_489_; lean_object* v___x_490_; lean_object* v_buckets_x27_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; uint8_t v___x_497_; 
v___x_488_ = lean_unsigned_to_nat(1u);
v_size_x27_489_ = lean_nat_add(v_size_467_, v___x_488_);
lean_dec(v_size_467_);
lean_inc(v_bkt_486_);
v___x_490_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_490_, 0, v_a_465_);
lean_ctor_set(v___x_490_, 1, v_b_466_);
lean_ctor_set(v___x_490_, 2, v_bkt_486_);
v_buckets_x27_491_ = lean_array_uset(v_buckets_468_, v___x_485_, v___x_490_);
v___x_492_ = lean_unsigned_to_nat(4u);
v___x_493_ = lean_nat_mul(v_size_x27_489_, v___x_492_);
v___x_494_ = lean_unsigned_to_nat(3u);
v___x_495_ = lean_nat_div(v___x_493_, v___x_494_);
lean_dec(v___x_493_);
v___x_496_ = lean_array_get_size(v_buckets_x27_491_);
v___x_497_ = lean_nat_dec_le(v___x_495_, v___x_496_);
lean_dec(v___x_495_);
if (v___x_497_ == 0)
{
lean_object* v_val_498_; lean_object* v___x_500_; 
v_val_498_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(v_buckets_x27_491_);
if (v_isShared_471_ == 0)
{
lean_ctor_set(v___x_470_, 1, v_val_498_);
lean_ctor_set(v___x_470_, 0, v_size_x27_489_);
v___x_500_ = v___x_470_;
goto v_reusejp_499_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v_size_x27_489_);
lean_ctor_set(v_reuseFailAlloc_501_, 1, v_val_498_);
v___x_500_ = v_reuseFailAlloc_501_;
goto v_reusejp_499_;
}
v_reusejp_499_:
{
return v___x_500_;
}
}
else
{
lean_object* v___x_503_; 
if (v_isShared_471_ == 0)
{
lean_ctor_set(v___x_470_, 1, v_buckets_x27_491_);
lean_ctor_set(v___x_470_, 0, v_size_x27_489_);
v___x_503_ = v___x_470_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_size_x27_489_);
lean_ctor_set(v_reuseFailAlloc_504_, 1, v_buckets_x27_491_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
return v___x_503_;
}
}
}
else
{
lean_object* v___x_505_; lean_object* v_buckets_x27_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_510_; 
lean_inc(v_bkt_486_);
v___x_505_ = lean_box(0);
v_buckets_x27_506_ = lean_array_uset(v_buckets_468_, v___x_485_, v___x_505_);
v___x_507_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(v_a_465_, v_b_466_, v_bkt_486_);
v___x_508_ = lean_array_uset(v_buckets_x27_506_, v___x_485_, v___x_507_);
if (v_isShared_471_ == 0)
{
lean_ctor_set(v___x_470_, 1, v___x_508_);
v___x_510_ = v___x_470_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v_size_467_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v___x_508_);
v___x_510_ = v_reuseFailAlloc_511_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
return v___x_510_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(lean_object* v_x_515_, lean_object* v_x_516_, lean_object* v_x_517_){
_start:
{
uint8_t v_stage_u2081_518_; 
v_stage_u2081_518_ = lean_ctor_get_uint8(v_x_515_, sizeof(void*)*2);
if (v_stage_u2081_518_ == 0)
{
lean_object* v_map_u2081_519_; lean_object* v_map_u2082_520_; lean_object* v___x_522_; uint8_t v_isShared_523_; uint8_t v_isSharedCheck_528_; 
v_map_u2081_519_ = lean_ctor_get(v_x_515_, 0);
v_map_u2082_520_ = lean_ctor_get(v_x_515_, 1);
v_isSharedCheck_528_ = !lean_is_exclusive(v_x_515_);
if (v_isSharedCheck_528_ == 0)
{
v___x_522_ = v_x_515_;
v_isShared_523_ = v_isSharedCheck_528_;
goto v_resetjp_521_;
}
else
{
lean_inc(v_map_u2082_520_);
lean_inc(v_map_u2081_519_);
lean_dec(v_x_515_);
v___x_522_ = lean_box(0);
v_isShared_523_ = v_isSharedCheck_528_;
goto v_resetjp_521_;
}
v_resetjp_521_:
{
lean_object* v___x_524_; lean_object* v___x_526_; 
v___x_524_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(v_map_u2082_520_, v_x_516_, v_x_517_);
if (v_isShared_523_ == 0)
{
lean_ctor_set(v___x_522_, 1, v___x_524_);
v___x_526_ = v___x_522_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_map_u2081_519_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v___x_524_);
lean_ctor_set_uint8(v_reuseFailAlloc_527_, sizeof(void*)*2, v_stage_u2081_518_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
}
else
{
lean_object* v_map_u2081_529_; lean_object* v_map_u2082_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_538_; 
v_map_u2081_529_ = lean_ctor_get(v_x_515_, 0);
v_map_u2082_530_ = lean_ctor_get(v_x_515_, 1);
v_isSharedCheck_538_ = !lean_is_exclusive(v_x_515_);
if (v_isSharedCheck_538_ == 0)
{
v___x_532_ = v_x_515_;
v_isShared_533_ = v_isSharedCheck_538_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_map_u2082_530_);
lean_inc(v_map_u2081_529_);
lean_dec(v_x_515_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_538_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v___x_534_; lean_object* v___x_536_; 
v___x_534_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(v_map_u2081_529_, v_x_516_, v_x_517_);
if (v_isShared_533_ == 0)
{
lean_ctor_set(v___x_532_, 0, v___x_534_);
v___x_536_ = v___x_532_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_537_; 
v_reuseFailAlloc_537_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_537_, 0, v___x_534_);
lean_ctor_set(v_reuseFailAlloc_537_, 1, v_map_u2082_530_);
lean_ctor_set_uint8(v_reuseFailAlloc_537_, sizeof(void*)*2, v_stage_u2081_518_);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(lean_object* v_a_539_, lean_object* v_x_540_){
_start:
{
if (lean_obj_tag(v_x_540_) == 0)
{
lean_object* v___x_541_; 
v___x_541_ = lean_box(0);
return v___x_541_;
}
else
{
lean_object* v_key_542_; lean_object* v_value_543_; lean_object* v_tail_544_; uint8_t v___x_545_; 
v_key_542_ = lean_ctor_get(v_x_540_, 0);
v_value_543_ = lean_ctor_get(v_x_540_, 1);
v_tail_544_ = lean_ctor_get(v_x_540_, 2);
v___x_545_ = lean_name_eq(v_key_542_, v_a_539_);
if (v___x_545_ == 0)
{
v_x_540_ = v_tail_544_;
goto _start;
}
else
{
lean_object* v___x_547_; 
lean_inc(v_value_543_);
v___x_547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_547_, 0, v_value_543_);
return v___x_547_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_a_548_, lean_object* v_x_549_){
_start:
{
lean_object* v_res_550_; 
v_res_550_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(v_a_548_, v_x_549_);
lean_dec(v_x_549_);
lean_dec(v_a_548_);
return v_res_550_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(lean_object* v_m_551_, lean_object* v_a_552_){
_start:
{
lean_object* v_buckets_553_; lean_object* v___x_554_; uint64_t v___y_556_; 
v_buckets_553_ = lean_ctor_get(v_m_551_, 1);
v___x_554_ = lean_array_get_size(v_buckets_553_);
if (lean_obj_tag(v_a_552_) == 0)
{
uint64_t v___x_570_; 
v___x_570_ = 1723ULL;
v___y_556_ = v___x_570_;
goto v___jp_555_;
}
else
{
uint64_t v_hash_571_; 
v_hash_571_ = lean_ctor_get_uint64(v_a_552_, sizeof(void*)*2);
v___y_556_ = v_hash_571_;
goto v___jp_555_;
}
v___jp_555_:
{
uint64_t v___x_557_; uint64_t v___x_558_; uint64_t v_fold_559_; uint64_t v___x_560_; uint64_t v___x_561_; uint64_t v___x_562_; size_t v___x_563_; size_t v___x_564_; size_t v___x_565_; size_t v___x_566_; size_t v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_557_ = 32ULL;
v___x_558_ = lean_uint64_shift_right(v___y_556_, v___x_557_);
v_fold_559_ = lean_uint64_xor(v___y_556_, v___x_558_);
v___x_560_ = 16ULL;
v___x_561_ = lean_uint64_shift_right(v_fold_559_, v___x_560_);
v___x_562_ = lean_uint64_xor(v_fold_559_, v___x_561_);
v___x_563_ = lean_uint64_to_usize(v___x_562_);
v___x_564_ = lean_usize_of_nat(v___x_554_);
v___x_565_ = ((size_t)1ULL);
v___x_566_ = lean_usize_sub(v___x_564_, v___x_565_);
v___x_567_ = lean_usize_land(v___x_563_, v___x_566_);
v___x_568_ = lean_array_uget_borrowed(v_buckets_553_, v___x_567_);
v___x_569_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(v_a_552_, v___x_568_);
return v___x_569_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg___boxed(lean_object* v_m_572_, lean_object* v_a_573_){
_start:
{
lean_object* v_res_574_; 
v_res_574_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_m_572_, v_a_573_);
lean_dec(v_a_573_);
lean_dec_ref(v_m_572_);
return v_res_574_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_keys_575_, lean_object* v_vals_576_, lean_object* v_i_577_, lean_object* v_k_578_){
_start:
{
lean_object* v___x_579_; uint8_t v___x_580_; 
v___x_579_ = lean_array_get_size(v_keys_575_);
v___x_580_ = lean_nat_dec_lt(v_i_577_, v___x_579_);
if (v___x_580_ == 0)
{
lean_object* v___x_581_; 
lean_dec(v_i_577_);
v___x_581_ = lean_box(0);
return v___x_581_;
}
else
{
lean_object* v_k_x27_582_; uint8_t v___x_583_; 
v_k_x27_582_ = lean_array_fget_borrowed(v_keys_575_, v_i_577_);
v___x_583_ = lean_name_eq(v_k_578_, v_k_x27_582_);
if (v___x_583_ == 0)
{
lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_584_ = lean_unsigned_to_nat(1u);
v___x_585_ = lean_nat_add(v_i_577_, v___x_584_);
lean_dec(v_i_577_);
v_i_577_ = v___x_585_;
goto _start;
}
else
{
lean_object* v___x_587_; lean_object* v___x_588_; 
v___x_587_ = lean_array_fget_borrowed(v_vals_576_, v_i_577_);
lean_dec(v_i_577_);
lean_inc(v___x_587_);
v___x_588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_588_, 0, v___x_587_);
return v___x_588_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_keys_589_, lean_object* v_vals_590_, lean_object* v_i_591_, lean_object* v_k_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_589_, v_vals_590_, v_i_591_, v_k_592_);
lean_dec(v_k_592_);
lean_dec_ref(v_vals_590_);
lean_dec_ref(v_keys_589_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(lean_object* v_x_594_, size_t v_x_595_, lean_object* v_x_596_){
_start:
{
if (lean_obj_tag(v_x_594_) == 0)
{
lean_object* v_es_597_; lean_object* v___x_598_; size_t v___x_599_; size_t v___x_600_; lean_object* v_j_601_; lean_object* v___x_602_; 
v_es_597_ = lean_ctor_get(v_x_594_, 0);
v___x_598_ = lean_box(2);
v___x_599_ = ((size_t)31ULL);
v___x_600_ = lean_usize_land(v_x_595_, v___x_599_);
v_j_601_ = lean_usize_to_nat(v___x_600_);
v___x_602_ = lean_array_get_borrowed(v___x_598_, v_es_597_, v_j_601_);
lean_dec(v_j_601_);
switch(lean_obj_tag(v___x_602_))
{
case 0:
{
lean_object* v_key_603_; lean_object* v_val_604_; uint8_t v___x_605_; 
v_key_603_ = lean_ctor_get(v___x_602_, 0);
v_val_604_ = lean_ctor_get(v___x_602_, 1);
v___x_605_ = lean_name_eq(v_x_596_, v_key_603_);
if (v___x_605_ == 0)
{
lean_object* v___x_606_; 
v___x_606_ = lean_box(0);
return v___x_606_;
}
else
{
lean_object* v___x_607_; 
lean_inc(v_val_604_);
v___x_607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_607_, 0, v_val_604_);
return v___x_607_;
}
}
case 1:
{
lean_object* v_node_608_; size_t v___x_609_; size_t v___x_610_; 
v_node_608_ = lean_ctor_get(v___x_602_, 0);
v___x_609_ = ((size_t)5ULL);
v___x_610_ = lean_usize_shift_right(v_x_595_, v___x_609_);
v_x_594_ = v_node_608_;
v_x_595_ = v___x_610_;
goto _start;
}
default: 
{
lean_object* v___x_612_; 
v___x_612_ = lean_box(0);
return v___x_612_;
}
}
}
else
{
lean_object* v_ks_613_; lean_object* v_vs_614_; lean_object* v___x_615_; lean_object* v___x_616_; 
v_ks_613_ = lean_ctor_get(v_x_594_, 0);
v_vs_614_ = lean_ctor_get(v_x_594_, 1);
v___x_615_ = lean_unsigned_to_nat(0u);
v___x_616_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(v_ks_613_, v_vs_614_, v___x_615_, v_x_596_);
return v___x_616_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_617_, lean_object* v_x_618_, lean_object* v_x_619_){
_start:
{
size_t v_x_1579__boxed_620_; lean_object* v_res_621_; 
v_x_1579__boxed_620_ = lean_unbox_usize(v_x_618_);
lean_dec(v_x_618_);
v_res_621_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(v_x_617_, v_x_1579__boxed_620_, v_x_619_);
lean_dec(v_x_619_);
lean_dec_ref(v_x_617_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(lean_object* v_x_622_, lean_object* v_x_623_){
_start:
{
uint64_t v___y_625_; 
if (lean_obj_tag(v_x_623_) == 0)
{
uint64_t v___x_628_; 
v___x_628_ = 1723ULL;
v___y_625_ = v___x_628_;
goto v___jp_624_;
}
else
{
uint64_t v_hash_629_; 
v_hash_629_ = lean_ctor_get_uint64(v_x_623_, sizeof(void*)*2);
v___y_625_ = v_hash_629_;
goto v___jp_624_;
}
v___jp_624_:
{
size_t v___x_626_; lean_object* v___x_627_; 
v___x_626_ = lean_uint64_to_usize(v___y_625_);
v___x_627_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(v_x_622_, v___x_626_, v_x_623_);
return v___x_627_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg___boxed(lean_object* v_x_630_, lean_object* v_x_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(v_x_630_, v_x_631_);
lean_dec(v_x_631_);
lean_dec_ref(v_x_630_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(lean_object* v_x_633_, lean_object* v_x_634_){
_start:
{
uint8_t v_stage_u2081_635_; 
v_stage_u2081_635_ = lean_ctor_get_uint8(v_x_633_, sizeof(void*)*2);
if (v_stage_u2081_635_ == 0)
{
lean_object* v_map_u2081_636_; lean_object* v_map_u2082_637_; lean_object* v___x_638_; 
v_map_u2081_636_ = lean_ctor_get(v_x_633_, 0);
v_map_u2082_637_ = lean_ctor_get(v_x_633_, 1);
v___x_638_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(v_map_u2082_637_, v_x_634_);
if (lean_obj_tag(v___x_638_) == 0)
{
lean_object* v___x_639_; 
v___x_639_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_map_u2081_636_, v_x_634_);
return v___x_639_;
}
else
{
return v___x_638_;
}
}
else
{
lean_object* v_map_u2081_640_; lean_object* v___x_641_; 
v_map_u2081_640_ = lean_ctor_get(v_x_633_, 0);
v___x_641_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_map_u2081_640_, v_x_634_);
return v___x_641_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg___boxed(lean_object* v_x_642_, lean_object* v_x_643_){
_start:
{
lean_object* v_res_644_; 
v_res_644_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v_x_642_, v_x_643_);
lean_dec(v_x_643_);
lean_dec_ref(v_x_642_);
return v_res_644_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_addAliasEntry_spec__2(lean_object* v_a_645_, lean_object* v_x_646_){
_start:
{
if (lean_obj_tag(v_x_646_) == 0)
{
uint8_t v___x_647_; 
v___x_647_ = 0;
return v___x_647_;
}
else
{
lean_object* v_head_648_; lean_object* v_tail_649_; uint8_t v___x_650_; 
v_head_648_ = lean_ctor_get(v_x_646_, 0);
v_tail_649_ = lean_ctor_get(v_x_646_, 1);
v___x_650_ = lean_name_eq(v_a_645_, v_head_648_);
if (v___x_650_ == 0)
{
v_x_646_ = v_tail_649_;
goto _start;
}
else
{
return v___x_650_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_addAliasEntry_spec__2___boxed(lean_object* v_a_652_, lean_object* v_x_653_){
_start:
{
uint8_t v_res_654_; lean_object* v_r_655_; 
v_res_654_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_a_652_, v_x_653_);
lean_dec(v_x_653_);
lean_dec(v_a_652_);
v_r_655_ = lean_box(v_res_654_);
return v_r_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_addAliasEntry(lean_object* v_s_656_, lean_object* v_e_657_){
_start:
{
lean_object* v_fst_658_; lean_object* v_snd_659_; lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_675_; 
v_fst_658_ = lean_ctor_get(v_e_657_, 0);
v_snd_659_ = lean_ctor_get(v_e_657_, 1);
v_isSharedCheck_675_ = !lean_is_exclusive(v_e_657_);
if (v_isSharedCheck_675_ == 0)
{
v___x_661_ = v_e_657_;
v_isShared_662_ = v_isSharedCheck_675_;
goto v_resetjp_660_;
}
else
{
lean_inc(v_snd_659_);
lean_inc(v_fst_658_);
lean_dec(v_e_657_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_675_;
goto v_resetjp_660_;
}
v_resetjp_660_:
{
lean_object* v___x_663_; 
v___x_663_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v_s_656_, v_fst_658_);
if (lean_obj_tag(v___x_663_) == 0)
{
lean_object* v___x_664_; lean_object* v___x_666_; 
v___x_664_ = lean_box(0);
if (v_isShared_662_ == 0)
{
lean_ctor_set_tag(v___x_661_, 1);
lean_ctor_set(v___x_661_, 1, v___x_664_);
lean_ctor_set(v___x_661_, 0, v_snd_659_);
v___x_666_ = v___x_661_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v_snd_659_);
lean_ctor_set(v_reuseFailAlloc_668_, 1, v___x_664_);
v___x_666_ = v_reuseFailAlloc_668_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
lean_object* v___x_667_; 
v___x_667_ = l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(v_s_656_, v_fst_658_, v___x_666_);
return v___x_667_;
}
}
else
{
lean_object* v_val_669_; uint8_t v___x_670_; 
v_val_669_ = lean_ctor_get(v___x_663_, 0);
lean_inc(v_val_669_);
lean_dec_ref_known(v___x_663_, 1);
v___x_670_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_snd_659_, v_val_669_);
if (v___x_670_ == 0)
{
lean_object* v___x_672_; 
if (v_isShared_662_ == 0)
{
lean_ctor_set_tag(v___x_661_, 1);
lean_ctor_set(v___x_661_, 1, v_val_669_);
lean_ctor_set(v___x_661_, 0, v_snd_659_);
v___x_672_ = v___x_661_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_snd_659_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v_val_669_);
v___x_672_ = v_reuseFailAlloc_674_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
lean_object* v___x_673_; 
v___x_673_ = l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(v_s_656_, v_fst_658_, v___x_672_);
return v___x_673_;
}
}
else
{
lean_dec(v_val_669_);
lean_del_object(v___x_661_);
lean_dec(v_snd_659_);
lean_dec(v_fst_658_);
return v_s_656_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0(lean_object* v_00_u03b2_676_, lean_object* v_x_677_, lean_object* v_x_678_){
_start:
{
lean_object* v___x_679_; 
v___x_679_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v_x_677_, v_x_678_);
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___boxed(lean_object* v_00_u03b2_680_, lean_object* v_x_681_, lean_object* v_x_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0(v_00_u03b2_680_, v_x_681_, v_x_682_);
lean_dec(v_x_682_);
lean_dec_ref(v_x_681_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1(lean_object* v_00_u03b2_684_, lean_object* v_x_685_, lean_object* v_x_686_, lean_object* v_x_687_){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(v_x_685_, v_x_686_, v_x_687_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0(lean_object* v_00_u03b2_689_, lean_object* v_x_690_, lean_object* v_x_691_){
_start:
{
lean_object* v___x_692_; 
v___x_692_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(v_x_690_, v_x_691_);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___boxed(lean_object* v_00_u03b2_693_, lean_object* v_x_694_, lean_object* v_x_695_){
_start:
{
lean_object* v_res_696_; 
v_res_696_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0(v_00_u03b2_693_, v_x_694_, v_x_695_);
lean_dec(v_x_695_);
lean_dec_ref(v_x_694_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1(lean_object* v_00_u03b2_697_, lean_object* v_m_698_, lean_object* v_a_699_){
_start:
{
lean_object* v___x_700_; 
v___x_700_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_m_698_, v_a_699_);
return v___x_700_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___boxed(lean_object* v_00_u03b2_701_, lean_object* v_m_702_, lean_object* v_a_703_){
_start:
{
lean_object* v_res_704_; 
v_res_704_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1(v_00_u03b2_701_, v_m_702_, v_a_703_);
lean_dec(v_a_703_);
lean_dec_ref(v_m_702_);
return v_res_704_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3(lean_object* v_00_u03b2_705_, lean_object* v_x_706_, lean_object* v_x_707_, lean_object* v_x_708_){
_start:
{
lean_object* v___x_709_; 
v___x_709_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(v_x_706_, v_x_707_, v_x_708_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4(lean_object* v_00_u03b2_710_, lean_object* v_m_711_, lean_object* v_a_712_, lean_object* v_b_713_){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(v_m_711_, v_a_712_, v_b_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_715_, lean_object* v_x_716_, size_t v_x_717_, lean_object* v_x_718_){
_start:
{
lean_object* v___x_719_; 
v___x_719_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(v_x_716_, v_x_717_, v_x_718_);
return v___x_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_720_, lean_object* v_x_721_, lean_object* v_x_722_, lean_object* v_x_723_){
_start:
{
size_t v_x_1744__boxed_724_; lean_object* v_res_725_; 
v_x_1744__boxed_724_ = lean_unbox_usize(v_x_722_);
lean_dec(v_x_722_);
v_res_725_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1(v_00_u03b2_720_, v_x_721_, v_x_1744__boxed_724_, v_x_723_);
lean_dec(v_x_723_);
lean_dec_ref(v_x_721_);
return v_res_725_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_726_, lean_object* v_a_727_, lean_object* v_x_728_){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(v_a_727_, v_x_728_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_730_, lean_object* v_a_731_, lean_object* v_x_732_){
_start:
{
lean_object* v_res_733_; 
v_res_733_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3(v_00_u03b2_730_, v_a_731_, v_x_732_);
lean_dec(v_x_732_);
lean_dec(v_a_731_);
return v_res_733_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_734_, lean_object* v_x_735_, size_t v_x_736_, size_t v_x_737_, lean_object* v_x_738_, lean_object* v_x_739_){
_start:
{
lean_object* v___x_740_; 
v___x_740_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_x_735_, v_x_736_, v_x_737_, v_x_738_, v_x_739_);
return v___x_740_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b2_741_, lean_object* v_x_742_, lean_object* v_x_743_, lean_object* v_x_744_, lean_object* v_x_745_, lean_object* v_x_746_){
_start:
{
size_t v_x_1760__boxed_747_; size_t v_x_1761__boxed_748_; lean_object* v_res_749_; 
v_x_1760__boxed_747_ = lean_unbox_usize(v_x_743_);
lean_dec(v_x_743_);
v_x_1761__boxed_748_ = lean_unbox_usize(v_x_744_);
lean_dec(v_x_744_);
v_res_749_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6(v_00_u03b2_741_, v_x_742_, v_x_1760__boxed_747_, v_x_1761__boxed_748_, v_x_745_, v_x_746_);
return v_res_749_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8(lean_object* v_00_u03b2_750_, lean_object* v_a_751_, lean_object* v_x_752_){
_start:
{
uint8_t v___x_753_; 
v___x_753_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(v_a_751_, v_x_752_);
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___boxed(lean_object* v_00_u03b2_754_, lean_object* v_a_755_, lean_object* v_x_756_){
_start:
{
uint8_t v_res_757_; lean_object* v_r_758_; 
v_res_757_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8(v_00_u03b2_754_, v_a_755_, v_x_756_);
lean_dec(v_x_756_);
lean_dec(v_a_755_);
v_r_758_ = lean_box(v_res_757_);
return v_r_758_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9(lean_object* v_00_u03b2_759_, lean_object* v_data_760_){
_start:
{
lean_object* v___x_761_; 
v___x_761_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(v_data_760_);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10(lean_object* v_00_u03b2_762_, lean_object* v_a_763_, lean_object* v_b_764_, lean_object* v_x_765_){
_start:
{
lean_object* v___x_766_; 
v___x_766_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(v_a_763_, v_b_764_, v_x_765_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_767_, lean_object* v_keys_768_, lean_object* v_vals_769_, lean_object* v_heq_770_, lean_object* v_i_771_, lean_object* v_k_772_){
_start:
{
lean_object* v___x_773_; 
v___x_773_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_768_, v_vals_769_, v_i_771_, v_k_772_);
return v___x_773_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b2_774_, lean_object* v_keys_775_, lean_object* v_vals_776_, lean_object* v_heq_777_, lean_object* v_i_778_, lean_object* v_k_779_){
_start:
{
lean_object* v_res_780_; 
v_res_780_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4(v_00_u03b2_774_, v_keys_775_, v_vals_776_, v_heq_777_, v_i_778_, v_k_779_);
lean_dec(v_k_779_);
lean_dec_ref(v_vals_776_);
lean_dec_ref(v_keys_775_);
return v_res_780_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9(lean_object* v_00_u03b2_781_, lean_object* v_n_782_, lean_object* v_k_783_, lean_object* v_v_784_){
_start:
{
lean_object* v___x_785_; 
v___x_785_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9___redArg(v_n_782_, v_k_783_, v_v_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10(lean_object* v_00_u03b2_786_, size_t v_depth_787_, lean_object* v_keys_788_, lean_object* v_vals_789_, lean_object* v_heq_790_, lean_object* v_i_791_, lean_object* v_entries_792_){
_start:
{
lean_object* v___x_793_; 
v___x_793_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(v_depth_787_, v_keys_788_, v_vals_789_, v_i_791_, v_entries_792_);
return v___x_793_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___boxed(lean_object* v_00_u03b2_794_, lean_object* v_depth_795_, lean_object* v_keys_796_, lean_object* v_vals_797_, lean_object* v_heq_798_, lean_object* v_i_799_, lean_object* v_entries_800_){
_start:
{
size_t v_depth_boxed_801_; lean_object* v_res_802_; 
v_depth_boxed_801_ = lean_unbox_usize(v_depth_795_);
lean_dec(v_depth_795_);
v_res_802_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10(v_00_u03b2_794_, v_depth_boxed_801_, v_keys_796_, v_vals_797_, v_heq_798_, v_i_799_, v_entries_800_);
lean_dec_ref(v_vals_797_);
lean_dec_ref(v_keys_796_);
return v_res_802_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14(lean_object* v_00_u03b2_803_, lean_object* v_i_804_, lean_object* v_source_805_, lean_object* v_target_806_){
_start:
{
lean_object* v___x_807_; 
v___x_807_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(v_i_804_, v_source_805_, v_target_806_);
return v___x_807_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11(lean_object* v_00_u03b2_808_, lean_object* v_x_809_, lean_object* v_x_810_, lean_object* v_x_811_, lean_object* v_x_812_){
_start:
{
lean_object* v___x_813_; 
v___x_813_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11___redArg(v_x_809_, v_x_810_, v_x_811_, v_x_812_);
return v___x_813_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16(lean_object* v_00_u03b2_814_, lean_object* v_x_815_, lean_object* v_x_816_){
_start:
{
lean_object* v___x_817_; 
v___x_817_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(v_x_815_, v_x_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(lean_object* v_m_818_){
_start:
{
uint8_t v_stage_u2081_819_; 
v_stage_u2081_819_ = lean_ctor_get_uint8(v_m_818_, sizeof(void*)*2);
if (v_stage_u2081_819_ == 0)
{
return v_m_818_;
}
else
{
lean_object* v_map_u2081_820_; lean_object* v_map_u2082_821_; lean_object* v___x_823_; uint8_t v_isShared_824_; uint8_t v_isSharedCheck_829_; 
v_map_u2081_820_ = lean_ctor_get(v_m_818_, 0);
v_map_u2082_821_ = lean_ctor_get(v_m_818_, 1);
v_isSharedCheck_829_ = !lean_is_exclusive(v_m_818_);
if (v_isSharedCheck_829_ == 0)
{
v___x_823_ = v_m_818_;
v_isShared_824_ = v_isSharedCheck_829_;
goto v_resetjp_822_;
}
else
{
lean_inc(v_map_u2082_821_);
lean_inc(v_map_u2081_820_);
lean_dec(v_m_818_);
v___x_823_ = lean_box(0);
v_isShared_824_ = v_isSharedCheck_829_;
goto v_resetjp_822_;
}
v_resetjp_822_:
{
uint8_t v___x_825_; lean_object* v___x_827_; 
v___x_825_ = 0;
if (v_isShared_824_ == 0)
{
v___x_827_ = v___x_823_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v_map_u2081_820_);
lean_ctor_set(v_reuseFailAlloc_828_, 1, v_map_u2082_821_);
v___x_827_ = v_reuseFailAlloc_828_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
lean_ctor_set_uint8(v___x_827_, sizeof(void*)*2, v___x_825_);
return v___x_827_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1(lean_object* v_00_u03b2_830_, lean_object* v_m_831_){
_start:
{
lean_object* v___x_832_; 
v___x_832_ = l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(v_m_831_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(lean_object* v_es_833_){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = lean_array_mk(v_es_833_);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_as_835_, size_t v_i_836_, size_t v_stop_837_, lean_object* v_b_838_){
_start:
{
uint8_t v___x_839_; 
v___x_839_ = lean_usize_dec_eq(v_i_836_, v_stop_837_);
if (v___x_839_ == 0)
{
lean_object* v___x_840_; lean_object* v___x_841_; size_t v___x_842_; size_t v___x_843_; 
v___x_840_ = lean_array_uget_borrowed(v_as_835_, v_i_836_);
lean_inc(v___x_840_);
v___x_841_ = l_Lean_addAliasEntry(v_b_838_, v___x_840_);
v___x_842_ = ((size_t)1ULL);
v___x_843_ = lean_usize_add(v_i_836_, v___x_842_);
v_i_836_ = v___x_843_;
v_b_838_ = v___x_841_;
goto _start;
}
else
{
return v_b_838_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_as_845_, lean_object* v_i_846_, lean_object* v_stop_847_, lean_object* v_b_848_){
_start:
{
size_t v_i_boxed_849_; size_t v_stop_boxed_850_; lean_object* v_res_851_; 
v_i_boxed_849_ = lean_unbox_usize(v_i_846_);
lean_dec(v_i_846_);
v_stop_boxed_850_ = lean_unbox_usize(v_stop_847_);
lean_dec(v_stop_847_);
v_res_851_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(v_as_845_, v_i_boxed_849_, v_stop_boxed_850_, v_b_848_);
lean_dec_ref(v_as_845_);
return v_res_851_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(lean_object* v_as_852_, size_t v_i_853_, size_t v_stop_854_, lean_object* v_b_855_){
_start:
{
lean_object* v___y_857_; uint8_t v___x_861_; 
v___x_861_ = lean_usize_dec_eq(v_i_853_, v_stop_854_);
if (v___x_861_ == 0)
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; uint8_t v___x_865_; 
v___x_862_ = lean_array_uget_borrowed(v_as_852_, v_i_853_);
v___x_863_ = lean_unsigned_to_nat(0u);
v___x_864_ = lean_array_get_size(v___x_862_);
v___x_865_ = lean_nat_dec_lt(v___x_863_, v___x_864_);
if (v___x_865_ == 0)
{
v___y_857_ = v_b_855_;
goto v___jp_856_;
}
else
{
size_t v___x_866_; size_t v___x_867_; lean_object* v___x_868_; 
v___x_866_ = ((size_t)0ULL);
v___x_867_ = lean_usize_of_nat(v___x_864_);
v___x_868_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(v___x_862_, v___x_866_, v___x_867_, v_b_855_);
v___y_857_ = v___x_868_;
goto v___jp_856_;
}
}
else
{
return v_b_855_;
}
v___jp_856_:
{
size_t v___x_858_; size_t v___x_859_; 
v___x_858_ = ((size_t)1ULL);
v___x_859_ = lean_usize_add(v_i_853_, v___x_858_);
v_i_853_ = v___x_859_;
v_b_855_ = v___y_857_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object* v_as_869_, lean_object* v_i_870_, lean_object* v_stop_871_, lean_object* v_b_872_){
_start:
{
size_t v_i_boxed_873_; size_t v_stop_boxed_874_; lean_object* v_res_875_; 
v_i_boxed_873_ = lean_unbox_usize(v_i_870_);
lean_dec(v_i_870_);
v_stop_boxed_874_ = lean_unbox_usize(v_stop_871_);
lean_dec(v_stop_871_);
v_res_875_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(v_as_869_, v_i_boxed_873_, v_stop_boxed_874_, v_b_872_);
lean_dec_ref(v_as_869_);
return v_res_875_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(lean_object* v_initState_876_, lean_object* v_as_877_){
_start:
{
lean_object* v___x_878_; lean_object* v___x_879_; uint8_t v___x_880_; 
v___x_878_ = lean_unsigned_to_nat(0u);
v___x_879_ = lean_array_get_size(v_as_877_);
v___x_880_ = lean_nat_dec_lt(v___x_878_, v___x_879_);
if (v___x_880_ == 0)
{
return v_initState_876_;
}
else
{
size_t v___x_881_; size_t v___x_882_; lean_object* v___x_883_; 
v___x_881_ = ((size_t)0ULL);
v___x_882_ = lean_usize_of_nat(v___x_879_);
v___x_883_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(v_as_877_, v___x_881_, v___x_882_, v_initState_876_);
return v___x_883_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0___boxed(lean_object* v_initState_884_, lean_object* v_as_885_){
_start:
{
lean_object* v_res_886_; 
v_res_886_ = l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(v_initState_884_, v_as_885_);
lean_dec_ref(v_as_885_);
return v_res_886_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_887_ = lean_box(0);
v___x_888_ = lean_unsigned_to_nat(16u);
v___x_889_ = lean_mk_array(v___x_888_, v___x_887_);
return v___x_889_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_890_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_891_ = lean_unsigned_to_nat(0u);
v___x_892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_892_, 0, v___x_891_);
lean_ctor_set(v___x_892_, 1, v___x_890_);
return v___x_892_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_893_; 
v___x_893_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_893_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_894_; lean_object* v___x_895_; 
v___x_894_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_895_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_895_, 0, v___x_894_);
return v___x_895_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_896_; lean_object* v___x_897_; uint8_t v___x_898_; lean_object* v___x_899_; 
v___x_896_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_897_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_898_ = 1;
v___x_899_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_899_, 0, v___x_897_);
lean_ctor_set(v___x_899_, 1, v___x_896_);
lean_ctor_set_uint8(v___x_899_, sizeof(void*)*2, v___x_898_);
return v___x_899_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(lean_object* v_es_900_){
_start:
{
lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_901_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_902_ = l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(v___x_901_, v_es_900_);
v___x_903_ = l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(v___x_902_);
return v___x_903_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed(lean_object* v_es_904_){
_start:
{
lean_object* v_res_905_; 
v_res_905_ = l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(v_es_904_);
lean_dec_ref(v_es_904_);
return v_res_905_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; 
v___x_922_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_));
v___x_923_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_922_);
return v___x_923_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed(lean_object* v_a_924_){
_start:
{
lean_object* v_res_925_; 
v_res_925_ = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_();
return v_res_925_;
}
}
LEAN_EXPORT lean_object* l_Lean_addAlias___lam__0(lean_object* v_addEntryFn_926_, lean_object* v___x_927_, lean_object* v_s_928_){
_start:
{
lean_object* v_importedEntries_929_; lean_object* v_state_930_; lean_object* v___x_932_; uint8_t v_isShared_933_; uint8_t v_isSharedCheck_938_; 
v_importedEntries_929_ = lean_ctor_get(v_s_928_, 0);
v_state_930_ = lean_ctor_get(v_s_928_, 1);
v_isSharedCheck_938_ = !lean_is_exclusive(v_s_928_);
if (v_isSharedCheck_938_ == 0)
{
v___x_932_ = v_s_928_;
v_isShared_933_ = v_isSharedCheck_938_;
goto v_resetjp_931_;
}
else
{
lean_inc(v_state_930_);
lean_inc(v_importedEntries_929_);
lean_dec(v_s_928_);
v___x_932_ = lean_box(0);
v_isShared_933_ = v_isSharedCheck_938_;
goto v_resetjp_931_;
}
v_resetjp_931_:
{
lean_object* v_state_934_; lean_object* v___x_936_; 
v_state_934_ = lean_apply_2(v_addEntryFn_926_, v_state_930_, v___x_927_);
if (v_isShared_933_ == 0)
{
lean_ctor_set(v___x_932_, 1, v_state_934_);
v___x_936_ = v___x_932_;
goto v_reusejp_935_;
}
else
{
lean_object* v_reuseFailAlloc_937_; 
v_reuseFailAlloc_937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_937_, 0, v_importedEntries_929_);
lean_ctor_set(v_reuseFailAlloc_937_, 1, v_state_934_);
v___x_936_ = v_reuseFailAlloc_937_;
goto v_reusejp_935_;
}
v_reusejp_935_:
{
return v___x_936_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addAlias(lean_object* v_env_939_, lean_object* v_a_940_, lean_object* v_e_941_){
_start:
{
lean_object* v___x_942_; lean_object* v_toEnvExtension_943_; lean_object* v_addEntryFn_944_; lean_object* v_asyncMode_945_; uint8_t v_logWrites_946_; lean_object* v___x_947_; lean_object* v___f_948_; lean_object* v___x_949_; uint8_t v___x_950_; 
v___x_942_ = l_Lean_aliasExtension;
v_toEnvExtension_943_ = lean_ctor_get(v___x_942_, 0);
v_addEntryFn_944_ = lean_ctor_get(v___x_942_, 3);
v_asyncMode_945_ = lean_ctor_get(v_toEnvExtension_943_, 2);
v_logWrites_946_ = lean_ctor_get_uint8(v_toEnvExtension_943_, sizeof(void*)*6);
v___x_947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_947_, 0, v_a_940_);
lean_ctor_set(v___x_947_, 1, v_e_941_);
lean_inc(v_addEntryFn_944_);
v___f_948_ = lean_alloc_closure((void*)(l_Lean_addAlias___lam__0), 3, 2);
lean_closure_set(v___f_948_, 0, v_addEntryFn_944_);
lean_closure_set(v___f_948_, 1, v___x_947_);
v___x_949_ = lean_box(0);
v___x_950_ = 1;
if (v_logWrites_946_ == 0)
{
lean_object* v___x_951_; 
lean_inc_ref(v_toEnvExtension_943_);
v___x_951_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_943_, v_env_939_, v___f_948_, v_asyncMode_945_, v___x_949_, v___x_950_);
return v___x_951_;
}
else
{
lean_object* v___x_952_; lean_object* v___x_953_; 
lean_inc_ref_n(v_toEnvExtension_943_, 2);
v___x_952_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_943_, v_env_939_);
lean_dec_ref(v_env_939_);
v___x_953_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_943_, v___x_952_, v___f_948_, v_asyncMode_945_, v___x_949_, v___x_950_);
return v___x_953_;
}
}
}
static lean_object* _init_l_Lean_getAliasState___closed__0(void){
_start:
{
lean_object* v___x_954_; 
v___x_954_ = l_Lean_SMap_instInhabited___redArg();
return v___x_954_;
}
}
static lean_object* _init_l_Lean_getAliasState___closed__1(void){
_start:
{
lean_object* v___x_955_; lean_object* v___x_956_; 
v___x_955_ = lean_obj_once(&l_Lean_getAliasState___closed__0, &l_Lean_getAliasState___closed__0_once, _init_l_Lean_getAliasState___closed__0);
v___x_956_ = lean_thunk_pure(v___x_955_);
return v___x_956_;
}
}
static lean_object* _init_l_Lean_getAliasState___closed__2(void){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; 
v___x_957_ = lean_obj_once(&l_Lean_getAliasState___closed__1, &l_Lean_getAliasState___closed__1_once, _init_l_Lean_getAliasState___closed__1);
v___x_958_ = lean_box(0);
v___x_959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_959_, 0, v___x_958_);
lean_ctor_set(v___x_959_, 1, v___x_957_);
return v___x_959_;
}
}
static lean_object* _init_l_Lean_getAliasState___closed__3(void){
_start:
{
lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_960_ = lean_obj_once(&l_Lean_getAliasState___closed__2, &l_Lean_getAliasState___closed__2_once, _init_l_Lean_getAliasState___closed__2);
v___x_961_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_960_);
return v___x_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAliasState(lean_object* v_env_962_){
_start:
{
lean_object* v___x_963_; lean_object* v_toEnvExtension_964_; lean_object* v_asyncMode_965_; lean_object* v___x_966_; uint8_t v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v_state_970_; lean_object* v_snd_971_; lean_object* v___x_972_; 
v___x_963_ = l_Lean_aliasExtension;
v_toEnvExtension_964_ = lean_ctor_get(v___x_963_, 0);
v_asyncMode_965_ = lean_ctor_get(v_toEnvExtension_964_, 2);
v___x_966_ = lean_box(0);
v___x_967_ = 0;
v___x_968_ = lean_obj_once(&l_Lean_getAliasState___closed__3, &l_Lean_getAliasState___closed__3_once, _init_l_Lean_getAliasState___closed__3);
v___x_969_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_968_, v_toEnvExtension_964_, v_env_962_, v_asyncMode_965_, v___x_966_, v___x_967_);
v_state_970_ = lean_ctor_get(v___x_969_, 1);
lean_inc(v_state_970_);
lean_dec(v___x_969_);
v_snd_971_ = lean_ctor_get(v_state_970_, 1);
lean_inc(v_snd_971_);
lean_dec(v_state_970_);
v___x_972_ = lean_thunk_get_own(v_snd_971_);
lean_dec(v_snd_971_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAliasState___boxed(lean_object* v_env_973_){
_start:
{
lean_object* v_res_974_; 
v_res_974_ = l_Lean_getAliasState(v_env_973_);
lean_dec_ref(v_env_973_);
return v_res_974_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_getAliases_spec__0(lean_object* v_env_975_, uint8_t v_skipProtected_976_, lean_object* v_a_977_, lean_object* v_a_978_){
_start:
{
if (lean_obj_tag(v_a_977_) == 0)
{
lean_object* v___x_979_; 
v___x_979_ = l_List_reverse___redArg(v_a_978_);
return v___x_979_;
}
else
{
lean_object* v_head_980_; lean_object* v_tail_981_; lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_992_; 
v_head_980_ = lean_ctor_get(v_a_977_, 0);
v_tail_981_ = lean_ctor_get(v_a_977_, 1);
v_isSharedCheck_992_ = !lean_is_exclusive(v_a_977_);
if (v_isSharedCheck_992_ == 0)
{
v___x_983_ = v_a_977_;
v_isShared_984_ = v_isSharedCheck_992_;
goto v_resetjp_982_;
}
else
{
lean_inc(v_tail_981_);
lean_inc(v_head_980_);
lean_dec(v_a_977_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_992_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
uint8_t v___x_985_; 
lean_inc(v_head_980_);
v___x_985_ = l_Lean_isProtected(v_env_975_, v_head_980_);
if (v___x_985_ == 0)
{
if (v_skipProtected_976_ == 0)
{
lean_del_object(v___x_983_);
lean_dec(v_head_980_);
v_a_977_ = v_tail_981_;
goto _start;
}
else
{
lean_object* v___x_988_; 
if (v_isShared_984_ == 0)
{
lean_ctor_set(v___x_983_, 1, v_a_978_);
v___x_988_ = v___x_983_;
goto v_reusejp_987_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v_head_980_);
lean_ctor_set(v_reuseFailAlloc_990_, 1, v_a_978_);
v___x_988_ = v_reuseFailAlloc_990_;
goto v_reusejp_987_;
}
v_reusejp_987_:
{
v_a_977_ = v_tail_981_;
v_a_978_ = v___x_988_;
goto _start;
}
}
}
else
{
lean_del_object(v___x_983_);
lean_dec(v_head_980_);
v_a_977_ = v_tail_981_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_getAliases_spec__0___boxed(lean_object* v_env_993_, lean_object* v_skipProtected_994_, lean_object* v_a_995_, lean_object* v_a_996_){
_start:
{
uint8_t v_skipProtected_boxed_997_; lean_object* v_res_998_; 
v_skipProtected_boxed_997_ = lean_unbox(v_skipProtected_994_);
v_res_998_ = l_List_filterTR_loop___at___00Lean_getAliases_spec__0(v_env_993_, v_skipProtected_boxed_997_, v_a_995_, v_a_996_);
lean_dec_ref(v_env_993_);
return v_res_998_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAliases(lean_object* v_env_999_, lean_object* v_a_1000_, uint8_t v_skipProtected_1001_){
_start:
{
lean_object* v___x_1002_; lean_object* v_toEnvExtension_1003_; lean_object* v_asyncMode_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; uint8_t v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v_state_1010_; lean_object* v_snd_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; 
v___x_1002_ = l_Lean_aliasExtension;
v_toEnvExtension_1003_ = lean_ctor_get(v___x_1002_, 0);
v_asyncMode_1004_ = lean_ctor_get(v_toEnvExtension_1003_, 2);
v___x_1005_ = lean_box(0);
v___x_1006_ = lean_box(0);
v___x_1007_ = 0;
v___x_1008_ = lean_obj_once(&l_Lean_getAliasState___closed__3, &l_Lean_getAliasState___closed__3_once, _init_l_Lean_getAliasState___closed__3);
v___x_1009_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1008_, v_toEnvExtension_1003_, v_env_999_, v_asyncMode_1004_, v___x_1005_, v___x_1007_);
v_state_1010_ = lean_ctor_get(v___x_1009_, 1);
lean_inc(v_state_1010_);
lean_dec(v___x_1009_);
v_snd_1011_ = lean_ctor_get(v_state_1010_, 1);
lean_inc(v_snd_1011_);
lean_dec(v_state_1010_);
v___x_1012_ = lean_thunk_get_own(v_snd_1011_);
lean_dec(v_snd_1011_);
v___x_1013_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v___x_1012_, v_a_1000_);
lean_dec(v___x_1012_);
if (lean_obj_tag(v___x_1013_) == 0)
{
return v___x_1006_;
}
else
{
if (v_skipProtected_1001_ == 0)
{
lean_object* v_val_1014_; 
v_val_1014_ = lean_ctor_get(v___x_1013_, 0);
lean_inc(v_val_1014_);
lean_dec_ref_known(v___x_1013_, 1);
return v_val_1014_;
}
else
{
lean_object* v_val_1015_; lean_object* v___x_1016_; 
v_val_1015_ = lean_ctor_get(v___x_1013_, 0);
lean_inc(v_val_1015_);
lean_dec_ref_known(v___x_1013_, 1);
v___x_1016_ = l_List_filterTR_loop___at___00Lean_getAliases_spec__0(v_env_999_, v_skipProtected_1001_, v_val_1015_, v___x_1006_);
return v___x_1016_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAliases___boxed(lean_object* v_env_1017_, lean_object* v_a_1018_, lean_object* v_skipProtected_1019_){
_start:
{
uint8_t v_skipProtected_boxed_1020_; lean_object* v_res_1021_; 
v_skipProtected_boxed_1020_ = lean_unbox(v_skipProtected_1019_);
v_res_1021_ = l_Lean_getAliases(v_env_1017_, v_a_1018_, v_skipProtected_boxed_1020_);
lean_dec(v_a_1018_);
lean_dec_ref(v_env_1017_);
return v_res_1021_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases___lam__0(lean_object* v_e_1022_, lean_object* v_as_1023_, lean_object* v_a_1024_, lean_object* v_es_1025_){
_start:
{
uint8_t v___x_1026_; 
v___x_1026_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_e_1022_, v_es_1025_);
if (v___x_1026_ == 0)
{
lean_dec(v_a_1024_);
return v_as_1023_;
}
else
{
lean_object* v___x_1027_; 
v___x_1027_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1027_, 0, v_a_1024_);
lean_ctor_set(v___x_1027_, 1, v_as_1023_);
return v___x_1027_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases___lam__0___boxed(lean_object* v_e_1028_, lean_object* v_as_1029_, lean_object* v_a_1030_, lean_object* v_es_1031_){
_start:
{
lean_object* v_res_1032_; 
v_res_1032_ = l_Lean_getRevAliases___lam__0(v_e_1028_, v_as_1029_, v_a_1030_, v_es_1031_);
lean_dec(v_es_1031_);
lean_dec(v_e_1028_);
return v_res_1032_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(lean_object* v_f_1033_, lean_object* v_keys_1034_, lean_object* v_vals_1035_, lean_object* v_i_1036_, lean_object* v_acc_1037_){
_start:
{
lean_object* v___x_1038_; uint8_t v___x_1039_; 
v___x_1038_ = lean_array_get_size(v_keys_1034_);
v___x_1039_ = lean_nat_dec_lt(v_i_1036_, v___x_1038_);
if (v___x_1039_ == 0)
{
lean_dec(v_i_1036_);
lean_dec(v_f_1033_);
return v_acc_1037_;
}
else
{
lean_object* v_k_1040_; lean_object* v_v_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; 
v_k_1040_ = lean_array_fget_borrowed(v_keys_1034_, v_i_1036_);
v_v_1041_ = lean_array_fget_borrowed(v_vals_1035_, v_i_1036_);
lean_inc(v_f_1033_);
lean_inc(v_v_1041_);
lean_inc(v_k_1040_);
v___x_1042_ = lean_apply_3(v_f_1033_, v_acc_1037_, v_k_1040_, v_v_1041_);
v___x_1043_ = lean_unsigned_to_nat(1u);
v___x_1044_ = lean_nat_add(v_i_1036_, v___x_1043_);
lean_dec(v_i_1036_);
v_i_1036_ = v___x_1044_;
v_acc_1037_ = v___x_1042_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_f_1046_, lean_object* v_keys_1047_, lean_object* v_vals_1048_, lean_object* v_i_1049_, lean_object* v_acc_1050_){
_start:
{
lean_object* v_res_1051_; 
v_res_1051_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1046_, v_keys_1047_, v_vals_1048_, v_i_1049_, v_acc_1050_);
lean_dec_ref(v_vals_1048_);
lean_dec_ref(v_keys_1047_);
return v_res_1051_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_f_1052_, lean_object* v_as_1053_, size_t v_i_1054_, size_t v_stop_1055_, lean_object* v_b_1056_){
_start:
{
lean_object* v___y_1058_; uint8_t v___x_1062_; 
v___x_1062_ = lean_usize_dec_eq(v_i_1054_, v_stop_1055_);
if (v___x_1062_ == 0)
{
lean_object* v___x_1063_; 
v___x_1063_ = lean_array_uget_borrowed(v_as_1053_, v_i_1054_);
switch(lean_obj_tag(v___x_1063_))
{
case 0:
{
lean_object* v_key_1064_; lean_object* v_val_1065_; lean_object* v___x_1066_; 
v_key_1064_ = lean_ctor_get(v___x_1063_, 0);
v_val_1065_ = lean_ctor_get(v___x_1063_, 1);
lean_inc(v_f_1052_);
lean_inc(v_val_1065_);
lean_inc(v_key_1064_);
v___x_1066_ = lean_apply_3(v_f_1052_, v_b_1056_, v_key_1064_, v_val_1065_);
v___y_1058_ = v___x_1066_;
goto v___jp_1057_;
}
case 1:
{
lean_object* v_node_1067_; lean_object* v___x_1068_; 
v_node_1067_ = lean_ctor_get(v___x_1063_, 0);
lean_inc(v_f_1052_);
v___x_1068_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1052_, v_node_1067_, v_b_1056_);
v___y_1058_ = v___x_1068_;
goto v___jp_1057_;
}
default: 
{
v___y_1058_ = v_b_1056_;
goto v___jp_1057_;
}
}
}
else
{
lean_dec(v_f_1052_);
return v_b_1056_;
}
v___jp_1057_:
{
size_t v___x_1059_; size_t v___x_1060_; 
v___x_1059_ = ((size_t)1ULL);
v___x_1060_ = lean_usize_add(v_i_1054_, v___x_1059_);
v_i_1054_ = v___x_1060_;
v_b_1056_ = v___y_1058_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_f_1069_, lean_object* v_x_1070_, lean_object* v_x_1071_){
_start:
{
if (lean_obj_tag(v_x_1070_) == 0)
{
lean_object* v_es_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; uint8_t v___x_1075_; 
v_es_1072_ = lean_ctor_get(v_x_1070_, 0);
v___x_1073_ = lean_unsigned_to_nat(0u);
v___x_1074_ = lean_array_get_size(v_es_1072_);
v___x_1075_ = lean_nat_dec_lt(v___x_1073_, v___x_1074_);
if (v___x_1075_ == 0)
{
lean_dec(v_f_1069_);
return v_x_1071_;
}
else
{
size_t v___x_1076_; size_t v___x_1077_; lean_object* v___x_1078_; 
v___x_1076_ = ((size_t)0ULL);
v___x_1077_ = lean_usize_of_nat(v___x_1074_);
v___x_1078_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1069_, v_es_1072_, v___x_1076_, v___x_1077_, v_x_1071_);
return v___x_1078_;
}
}
else
{
lean_object* v_ks_1079_; lean_object* v_vs_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; 
v_ks_1079_ = lean_ctor_get(v_x_1070_, 0);
v_vs_1080_ = lean_ctor_get(v_x_1070_, 1);
v___x_1081_ = lean_unsigned_to_nat(0u);
v___x_1082_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1069_, v_ks_1079_, v_vs_1080_, v___x_1081_, v_x_1071_);
return v___x_1082_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_f_1083_, lean_object* v_x_1084_, lean_object* v_x_1085_){
_start:
{
lean_object* v_res_1086_; 
v_res_1086_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1083_, v_x_1084_, v_x_1085_);
lean_dec_ref(v_x_1084_);
return v_res_1086_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object* v_f_1087_, lean_object* v_as_1088_, lean_object* v_i_1089_, lean_object* v_stop_1090_, lean_object* v_b_1091_){
_start:
{
size_t v_i_boxed_1092_; size_t v_stop_boxed_1093_; lean_object* v_res_1094_; 
v_i_boxed_1092_ = lean_unbox_usize(v_i_1089_);
lean_dec(v_i_1089_);
v_stop_boxed_1093_ = lean_unbox_usize(v_stop_1090_);
lean_dec(v_stop_1090_);
v_res_1094_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1087_, v_as_1088_, v_i_boxed_1092_, v_stop_boxed_1093_, v_b_1091_);
lean_dec_ref(v_as_1088_);
return v_res_1094_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___lam__0(lean_object* v_f_1095_, lean_object* v_x1_1096_, lean_object* v_x2_1097_, lean_object* v_x3_1098_){
_start:
{
lean_object* v___x_1099_; 
v___x_1099_ = lean_apply_3(v_f_1095_, v_x1_1096_, v_x2_1097_, v_x3_1098_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(lean_object* v_map_1100_, lean_object* v_f_1101_, lean_object* v_init_1102_){
_start:
{
lean_object* v___f_1103_; lean_object* v___x_1104_; 
v___f_1103_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1103_, 0, v_f_1101_);
v___x_1104_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v___f_1103_, v_map_1100_, v_init_1102_);
return v___x_1104_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___boxed(lean_object* v_map_1105_, lean_object* v_f_1106_, lean_object* v_init_1107_){
_start:
{
lean_object* v_res_1108_; 
v_res_1108_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_1105_, v_f_1106_, v_init_1107_);
lean_dec_ref(v_map_1105_);
return v_res_1108_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(lean_object* v_f_1109_, lean_object* v_x_1110_, lean_object* v_x_1111_){
_start:
{
if (lean_obj_tag(v_x_1111_) == 0)
{
lean_dec(v_f_1109_);
return v_x_1110_;
}
else
{
lean_object* v_key_1112_; lean_object* v_value_1113_; lean_object* v_tail_1114_; lean_object* v___x_1115_; 
v_key_1112_ = lean_ctor_get(v_x_1111_, 0);
lean_inc(v_key_1112_);
v_value_1113_ = lean_ctor_get(v_x_1111_, 1);
lean_inc(v_value_1113_);
v_tail_1114_ = lean_ctor_get(v_x_1111_, 2);
lean_inc(v_tail_1114_);
lean_dec_ref_known(v_x_1111_, 3);
lean_inc(v_f_1109_);
v___x_1115_ = lean_apply_3(v_f_1109_, v_x_1110_, v_key_1112_, v_value_1113_);
v_x_1110_ = v___x_1115_;
v_x_1111_ = v_tail_1114_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(lean_object* v_f_1117_, lean_object* v_as_1118_, size_t v_i_1119_, size_t v_stop_1120_, lean_object* v_b_1121_){
_start:
{
uint8_t v___x_1122_; 
v___x_1122_ = lean_usize_dec_eq(v_i_1119_, v_stop_1120_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1123_; lean_object* v___x_1124_; size_t v___x_1125_; size_t v___x_1126_; 
v___x_1123_ = lean_array_uget_borrowed(v_as_1118_, v_i_1119_);
lean_inc(v___x_1123_);
lean_inc(v_f_1117_);
v___x_1124_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(v_f_1117_, v_b_1121_, v___x_1123_);
v___x_1125_ = ((size_t)1ULL);
v___x_1126_ = lean_usize_add(v_i_1119_, v___x_1125_);
v_i_1119_ = v___x_1126_;
v_b_1121_ = v___x_1124_;
goto _start;
}
else
{
lean_dec(v_f_1117_);
return v_b_1121_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg___boxed(lean_object* v_f_1128_, lean_object* v_as_1129_, lean_object* v_i_1130_, lean_object* v_stop_1131_, lean_object* v_b_1132_){
_start:
{
size_t v_i_boxed_1133_; size_t v_stop_boxed_1134_; lean_object* v_res_1135_; 
v_i_boxed_1133_ = lean_unbox_usize(v_i_1130_);
lean_dec(v_i_1130_);
v_stop_boxed_1134_ = lean_unbox_usize(v_stop_1131_);
lean_dec(v_stop_1131_);
v_res_1135_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(v_f_1128_, v_as_1129_, v_i_boxed_1133_, v_stop_boxed_1134_, v_b_1132_);
lean_dec_ref(v_as_1129_);
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(lean_object* v_f_1136_, lean_object* v_init_1137_, lean_object* v_m_1138_){
_start:
{
lean_object* v_map_u2081_1139_; lean_object* v_map_u2082_1140_; lean_object* v_buckets_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; uint8_t v___x_1144_; 
v_map_u2081_1139_ = lean_ctor_get(v_m_1138_, 0);
v_map_u2082_1140_ = lean_ctor_get(v_m_1138_, 1);
v_buckets_1141_ = lean_ctor_get(v_map_u2081_1139_, 1);
v___x_1142_ = lean_unsigned_to_nat(0u);
v___x_1143_ = lean_array_get_size(v_buckets_1141_);
v___x_1144_ = lean_nat_dec_lt(v___x_1142_, v___x_1143_);
if (v___x_1144_ == 0)
{
lean_object* v___x_1145_; 
v___x_1145_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_u2082_1140_, v_f_1136_, v_init_1137_);
return v___x_1145_;
}
else
{
size_t v___x_1146_; size_t v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; 
v___x_1146_ = ((size_t)0ULL);
v___x_1147_ = lean_usize_of_nat(v___x_1143_);
lean_inc(v_f_1136_);
v___x_1148_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(v_f_1136_, v_buckets_1141_, v___x_1146_, v___x_1147_, v_init_1137_);
v___x_1149_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_u2082_1140_, v_f_1136_, v___x_1148_);
return v___x_1149_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg___boxed(lean_object* v_f_1150_, lean_object* v_init_1151_, lean_object* v_m_1152_){
_start:
{
lean_object* v_res_1153_; 
v_res_1153_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(v_f_1150_, v_init_1151_, v_m_1152_);
lean_dec_ref(v_m_1152_);
return v_res_1153_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases(lean_object* v_env_1154_, lean_object* v_e_1155_){
_start:
{
lean_object* v___x_1156_; lean_object* v_toEnvExtension_1157_; lean_object* v_asyncMode_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; uint8_t v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v_state_1164_; lean_object* v_snd_1165_; lean_object* v___f_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
v___x_1156_ = l_Lean_aliasExtension;
v_toEnvExtension_1157_ = lean_ctor_get(v___x_1156_, 0);
v_asyncMode_1158_ = lean_ctor_get(v_toEnvExtension_1157_, 2);
v___x_1159_ = lean_box(0);
v___x_1160_ = lean_box(0);
v___x_1161_ = 0;
v___x_1162_ = lean_obj_once(&l_Lean_getAliasState___closed__3, &l_Lean_getAliasState___closed__3_once, _init_l_Lean_getAliasState___closed__3);
v___x_1163_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1162_, v_toEnvExtension_1157_, v_env_1154_, v_asyncMode_1158_, v___x_1159_, v___x_1161_);
v_state_1164_ = lean_ctor_get(v___x_1163_, 1);
lean_inc(v_state_1164_);
lean_dec(v___x_1163_);
v_snd_1165_ = lean_ctor_get(v_state_1164_, 1);
lean_inc(v_snd_1165_);
lean_dec(v_state_1164_);
v___f_1166_ = lean_alloc_closure((void*)(l_Lean_getRevAliases___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1166_, 0, v_e_1155_);
v___x_1167_ = lean_thunk_get_own(v_snd_1165_);
lean_dec(v_snd_1165_);
v___x_1168_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(v___f_1166_, v___x_1160_, v___x_1167_);
lean_dec(v___x_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases___boxed(lean_object* v_env_1169_, lean_object* v_e_1170_){
_start:
{
lean_object* v_res_1171_; 
v_res_1171_ = l_Lean_getRevAliases(v_env_1169_, v_e_1170_);
lean_dec_ref(v_env_1169_);
return v_res_1171_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0(lean_object* v_00_u03b2_1172_, lean_object* v_00_u03c3_1173_, lean_object* v_f_1174_, lean_object* v_init_1175_, lean_object* v_m_1176_){
_start:
{
lean_object* v___x_1177_; 
v___x_1177_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(v_f_1174_, v_init_1175_, v_m_1176_);
return v___x_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___boxed(lean_object* v_00_u03b2_1178_, lean_object* v_00_u03c3_1179_, lean_object* v_f_1180_, lean_object* v_init_1181_, lean_object* v_m_1182_){
_start:
{
lean_object* v_res_1183_; 
v_res_1183_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0(v_00_u03b2_1178_, v_00_u03c3_1179_, v_f_1180_, v_init_1181_, v_m_1182_);
lean_dec_ref(v_m_1182_);
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0(lean_object* v_00_u03b2_1184_, lean_object* v_00_u03c3_1185_, lean_object* v_f_1186_, lean_object* v_x_1187_, lean_object* v_x_1188_){
_start:
{
lean_object* v___x_1189_; 
v___x_1189_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(v_f_1186_, v_x_1187_, v_x_1188_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1(lean_object* v_00_u03c3_1190_, lean_object* v_00_u03b2_1191_, lean_object* v_map_1192_, lean_object* v_f_1193_, lean_object* v_init_1194_){
_start:
{
lean_object* v___x_1195_; 
v___x_1195_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_1192_, v_f_1193_, v_init_1194_);
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___boxed(lean_object* v_00_u03c3_1196_, lean_object* v_00_u03b2_1197_, lean_object* v_map_1198_, lean_object* v_f_1199_, lean_object* v_init_1200_){
_start:
{
lean_object* v_res_1201_; 
v_res_1201_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1(v_00_u03c3_1196_, v_00_u03b2_1197_, v_map_1198_, v_f_1199_, v_init_1200_);
lean_dec_ref(v_map_1198_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2(lean_object* v_00_u03b2_1202_, lean_object* v_00_u03c3_1203_, lean_object* v_f_1204_, lean_object* v_as_1205_, size_t v_i_1206_, size_t v_stop_1207_, lean_object* v_b_1208_){
_start:
{
lean_object* v___x_1209_; 
v___x_1209_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(v_f_1204_, v_as_1205_, v_i_1206_, v_stop_1207_, v_b_1208_);
return v___x_1209_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1210_, lean_object* v_00_u03c3_1211_, lean_object* v_f_1212_, lean_object* v_as_1213_, lean_object* v_i_1214_, lean_object* v_stop_1215_, lean_object* v_b_1216_){
_start:
{
size_t v_i_boxed_1217_; size_t v_stop_boxed_1218_; lean_object* v_res_1219_; 
v_i_boxed_1217_ = lean_unbox_usize(v_i_1214_);
lean_dec(v_i_1214_);
v_stop_boxed_1218_ = lean_unbox_usize(v_stop_1215_);
lean_dec(v_stop_1215_);
v_res_1219_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2(v_00_u03b2_1210_, v_00_u03c3_1211_, v_f_1212_, v_as_1213_, v_i_boxed_1217_, v_stop_boxed_1218_, v_b_1216_);
lean_dec_ref(v_as_1213_);
return v_res_1219_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg(lean_object* v_map_1220_, lean_object* v_f_1221_, lean_object* v_init_1222_){
_start:
{
lean_object* v___x_1223_; 
v___x_1223_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1221_, v_map_1220_, v_init_1222_);
return v___x_1223_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_map_1224_, lean_object* v_f_1225_, lean_object* v_init_1226_){
_start:
{
lean_object* v_res_1227_; 
v_res_1227_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg(v_map_1224_, v_f_1225_, v_init_1226_);
lean_dec_ref(v_map_1224_);
return v_res_1227_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2(lean_object* v_00_u03c3_1228_, lean_object* v_00_u03b2_1229_, lean_object* v_map_1230_, lean_object* v_f_1231_, lean_object* v_init_1232_){
_start:
{
lean_object* v___x_1233_; 
v___x_1233_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1231_, v_map_1230_, v_init_1232_);
return v___x_1233_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03c3_1234_, lean_object* v_00_u03b2_1235_, lean_object* v_map_1236_, lean_object* v_f_1237_, lean_object* v_init_1238_){
_start:
{
lean_object* v_res_1239_; 
v_res_1239_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2(v_00_u03c3_1234_, v_00_u03b2_1235_, v_map_1236_, v_f_1237_, v_init_1238_);
lean_dec_ref(v_map_1236_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03c3_1240_, lean_object* v_00_u03b1_1241_, lean_object* v_00_u03b2_1242_, lean_object* v_f_1243_, lean_object* v_x_1244_, lean_object* v_x_1245_){
_start:
{
lean_object* v___x_1246_; 
v___x_1246_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1243_, v_x_1244_, v_x_1245_);
return v___x_1246_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03c3_1247_, lean_object* v_00_u03b1_1248_, lean_object* v_00_u03b2_1249_, lean_object* v_f_1250_, lean_object* v_x_1251_, lean_object* v_x_1252_){
_start:
{
lean_object* v_res_1253_; 
v_res_1253_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3(v_00_u03c3_1247_, v_00_u03b1_1248_, v_00_u03b2_1249_, v_f_1250_, v_x_1251_, v_x_1252_);
lean_dec_ref(v_x_1251_);
return v_res_1253_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b1_1254_, lean_object* v_00_u03b2_1255_, lean_object* v_00_u03c3_1256_, lean_object* v_f_1257_, lean_object* v_as_1258_, size_t v_i_1259_, size_t v_stop_1260_, lean_object* v_b_1261_){
_start:
{
lean_object* v___x_1262_; 
v___x_1262_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1257_, v_as_1258_, v_i_1259_, v_stop_1260_, v_b_1261_);
return v___x_1262_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1263_, lean_object* v_00_u03b2_1264_, lean_object* v_00_u03c3_1265_, lean_object* v_f_1266_, lean_object* v_as_1267_, lean_object* v_i_1268_, lean_object* v_stop_1269_, lean_object* v_b_1270_){
_start:
{
size_t v_i_boxed_1271_; size_t v_stop_boxed_1272_; lean_object* v_res_1273_; 
v_i_boxed_1271_ = lean_unbox_usize(v_i_1268_);
lean_dec(v_i_1268_);
v_stop_boxed_1272_ = lean_unbox_usize(v_stop_1269_);
lean_dec(v_stop_1269_);
v_res_1273_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5(v_00_u03b1_1263_, v_00_u03b2_1264_, v_00_u03c3_1265_, v_f_1266_, v_as_1267_, v_i_boxed_1271_, v_stop_boxed_1272_, v_b_1270_);
lean_dec_ref(v_as_1267_);
return v_res_1273_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6(lean_object* v_00_u03c3_1274_, lean_object* v_00_u03b1_1275_, lean_object* v_00_u03b2_1276_, lean_object* v_f_1277_, lean_object* v_keys_1278_, lean_object* v_vals_1279_, lean_object* v_heq_1280_, lean_object* v_i_1281_, lean_object* v_acc_1282_){
_start:
{
lean_object* v___x_1283_; 
v___x_1283_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1277_, v_keys_1278_, v_vals_1279_, v_i_1281_, v_acc_1282_);
return v___x_1283_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03c3_1284_, lean_object* v_00_u03b1_1285_, lean_object* v_00_u03b2_1286_, lean_object* v_f_1287_, lean_object* v_keys_1288_, lean_object* v_vals_1289_, lean_object* v_heq_1290_, lean_object* v_i_1291_, lean_object* v_acc_1292_){
_start:
{
lean_object* v_res_1293_; 
v_res_1293_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6(v_00_u03c3_1284_, v_00_u03b1_1285_, v_00_u03b2_1286_, v_f_1287_, v_keys_1288_, v_vals_1289_, v_heq_1290_, v_i_1291_, v_acc_1292_);
lean_dec_ref(v_vals_1289_);
lean_dec_ref(v_keys_1288_);
return v_res_1293_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(lean_object* v_env_1294_, uint8_t v_mayBeReserved_1295_, lean_object* v_declName_1296_){
_start:
{
uint8_t v___x_1300_; 
v___x_1300_ = l_Lean_Environment_containsOnBranch(v_env_1294_, v_declName_1296_);
if (v___x_1300_ == 0)
{
if (v_mayBeReserved_1295_ == 0)
{
goto v___jp_1297_;
}
else
{
uint8_t v___x_1301_; 
v___x_1301_ = lean_is_reserved_name(v_env_1294_, v_declName_1296_);
if (v___x_1301_ == 0)
{
goto v___jp_1297_;
}
else
{
return v___x_1301_;
}
}
}
else
{
return v___x_1300_;
}
v___jp_1297_:
{
uint8_t v___x_1298_; uint8_t v___x_1299_; 
v___x_1298_ = 1;
v___x_1299_ = l_Lean_Environment_contains(v_env_1294_, v_declName_1296_, v___x_1298_);
return v___x_1299_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved___boxed(lean_object* v_env_1302_, lean_object* v_mayBeReserved_1303_, lean_object* v_declName_1304_){
_start:
{
uint8_t v_mayBeReserved_boxed_1305_; uint8_t v_res_1306_; lean_object* v_r_1307_; 
v_mayBeReserved_boxed_1305_ = lean_unbox(v_mayBeReserved_1303_);
v_res_1306_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1302_, v_mayBeReserved_boxed_1305_, v_declName_1304_);
lean_dec(v_declName_1304_);
lean_dec_ref(v_env_1302_);
v_r_1307_ = lean_box(v_res_1306_);
return v_r_1307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(lean_object* v_name_1308_, lean_object* v_decl_1309_, lean_object* v_ref_1310_){
_start:
{
lean_object* v_defValue_1312_; lean_object* v_descr_1313_; lean_object* v_deprecation_x3f_1314_; lean_object* v___x_1315_; uint8_t v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; 
v_defValue_1312_ = lean_ctor_get(v_decl_1309_, 0);
v_descr_1313_ = lean_ctor_get(v_decl_1309_, 1);
v_deprecation_x3f_1314_ = lean_ctor_get(v_decl_1309_, 2);
v___x_1315_ = lean_alloc_ctor(1, 0, 1);
v___x_1316_ = lean_unbox(v_defValue_1312_);
lean_ctor_set_uint8(v___x_1315_, 0, v___x_1316_);
lean_inc(v_deprecation_x3f_1314_);
lean_inc_ref(v_descr_1313_);
lean_inc_n(v_name_1308_, 2);
v___x_1317_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1317_, 0, v_name_1308_);
lean_ctor_set(v___x_1317_, 1, v_ref_1310_);
lean_ctor_set(v___x_1317_, 2, v___x_1315_);
lean_ctor_set(v___x_1317_, 3, v_descr_1313_);
lean_ctor_set(v___x_1317_, 4, v_deprecation_x3f_1314_);
v___x_1318_ = lean_register_option(v_name_1308_, v___x_1317_);
if (lean_obj_tag(v___x_1318_) == 0)
{
lean_object* v___x_1320_; uint8_t v_isShared_1321_; uint8_t v_isSharedCheck_1326_; 
v_isSharedCheck_1326_ = !lean_is_exclusive(v___x_1318_);
if (v_isSharedCheck_1326_ == 0)
{
lean_object* v_unused_1327_; 
v_unused_1327_ = lean_ctor_get(v___x_1318_, 0);
lean_dec(v_unused_1327_);
v___x_1320_ = v___x_1318_;
v_isShared_1321_ = v_isSharedCheck_1326_;
goto v_resetjp_1319_;
}
else
{
lean_dec(v___x_1318_);
v___x_1320_ = lean_box(0);
v_isShared_1321_ = v_isSharedCheck_1326_;
goto v_resetjp_1319_;
}
v_resetjp_1319_:
{
lean_object* v___x_1322_; lean_object* v___x_1324_; 
lean_inc(v_defValue_1312_);
v___x_1322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1322_, 0, v_name_1308_);
lean_ctor_set(v___x_1322_, 1, v_defValue_1312_);
if (v_isShared_1321_ == 0)
{
lean_ctor_set(v___x_1320_, 0, v___x_1322_);
v___x_1324_ = v___x_1320_;
goto v_reusejp_1323_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v___x_1322_);
v___x_1324_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1323_;
}
v_reusejp_1323_:
{
return v___x_1324_;
}
}
}
else
{
lean_object* v_a_1328_; lean_object* v___x_1330_; uint8_t v_isShared_1331_; uint8_t v_isSharedCheck_1335_; 
lean_dec(v_name_1308_);
v_a_1328_ = lean_ctor_get(v___x_1318_, 0);
v_isSharedCheck_1335_ = !lean_is_exclusive(v___x_1318_);
if (v_isSharedCheck_1335_ == 0)
{
v___x_1330_ = v___x_1318_;
v_isShared_1331_ = v_isSharedCheck_1335_;
goto v_resetjp_1329_;
}
else
{
lean_inc(v_a_1328_);
lean_dec(v___x_1318_);
v___x_1330_ = lean_box(0);
v_isShared_1331_ = v_isSharedCheck_1335_;
goto v_resetjp_1329_;
}
v_resetjp_1329_:
{
lean_object* v___x_1333_; 
if (v_isShared_1331_ == 0)
{
v___x_1333_ = v___x_1330_;
goto v_reusejp_1332_;
}
else
{
lean_object* v_reuseFailAlloc_1334_; 
v_reuseFailAlloc_1334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1334_, 0, v_a_1328_);
v___x_1333_ = v_reuseFailAlloc_1334_;
goto v_reusejp_1332_;
}
v_reusejp_1332_:
{
return v___x_1333_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_1336_, lean_object* v_decl_1337_, lean_object* v_ref_1338_, lean_object* v_a_1339_){
_start:
{
lean_object* v_res_1340_; 
v_res_1340_ = l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(v_name_1336_, v_decl_1337_, v_ref_1338_);
lean_dec_ref(v_decl_1337_);
return v_res_1340_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; 
v___x_1358_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_));
v___x_1359_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_));
v___x_1360_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_));
v___x_1361_ = l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(v___x_1358_, v___x_1359_, v___x_1360_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4____boxed(lean_object* v_a_1362_){
_start:
{
lean_object* v_res_1363_; 
v_res_1363_ = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_();
return v_res_1363_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; 
v___x_1382_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_));
v___x_1383_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_));
v___x_1384_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_));
v___x_1385_ = l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(v___x_1382_, v___x_1383_, v___x_1384_);
return v___x_1385_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4____boxed(lean_object* v_a_1386_){
_start:
{
lean_object* v_res_1387_; 
v_res_1387_ = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_();
return v_res_1387_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(lean_object* v_opts_1388_, lean_object* v_opt_1389_){
_start:
{
lean_object* v_name_1390_; lean_object* v_defValue_1391_; lean_object* v_map_1392_; lean_object* v___x_1393_; 
v_name_1390_ = lean_ctor_get(v_opt_1389_, 0);
v_defValue_1391_ = lean_ctor_get(v_opt_1389_, 1);
v_map_1392_ = lean_ctor_get(v_opts_1388_, 0);
v___x_1393_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1392_, v_name_1390_);
if (lean_obj_tag(v___x_1393_) == 0)
{
uint8_t v___x_1394_; 
v___x_1394_ = lean_unbox(v_defValue_1391_);
return v___x_1394_;
}
else
{
lean_object* v_val_1395_; 
v_val_1395_ = lean_ctor_get(v___x_1393_, 0);
lean_inc(v_val_1395_);
lean_dec_ref_known(v___x_1393_, 1);
if (lean_obj_tag(v_val_1395_) == 1)
{
uint8_t v_v_1396_; 
v_v_1396_ = lean_ctor_get_uint8(v_val_1395_, 0);
lean_dec_ref_known(v_val_1395_, 0);
return v_v_1396_;
}
else
{
uint8_t v___x_1397_; 
lean_dec(v_val_1395_);
v___x_1397_ = lean_unbox(v_defValue_1391_);
return v___x_1397_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1___boxed(lean_object* v_opts_1398_, lean_object* v_opt_1399_){
_start:
{
uint8_t v_res_1400_; lean_object* v_r_1401_; 
v_res_1400_ = l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(v_opts_1398_, v_opt_1399_);
lean_dec_ref(v_opt_1399_);
lean_dec_ref(v_opts_1398_);
v_r_1401_ = lean_box(v_res_1400_);
return v_r_1401_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(lean_object* v_declName_1405_, lean_object* v_env_1406_, uint8_t v_mayBeReserved_1407_, lean_object* v_as_1408_, size_t v_sz_1409_, size_t v_i_1410_, lean_object* v_b_1411_){
_start:
{
uint8_t v___x_1412_; 
v___x_1412_ = lean_usize_dec_lt(v_i_1410_, v_sz_1409_);
if (v___x_1412_ == 0)
{
lean_dec(v_declName_1405_);
lean_inc_ref(v_b_1411_);
return v_b_1411_;
}
else
{
lean_object* v_a_1413_; lean_object* v_toImport_1414_; lean_object* v_module_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; uint8_t v___x_1418_; 
v_a_1413_ = lean_array_uget_borrowed(v_as_1408_, v_i_1410_);
v_toImport_1414_ = lean_ctor_get(v_a_1413_, 0);
v_module_1415_ = lean_ctor_get(v_toImport_1414_, 0);
v___x_1416_ = lean_box(0);
lean_inc(v_declName_1405_);
lean_inc(v_module_1415_);
v___x_1417_ = l_Lean_mkPrivateNameCore(v_module_1415_, v_declName_1405_);
v___x_1418_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1406_, v_mayBeReserved_1407_, v___x_1417_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1419_; size_t v___x_1420_; size_t v___x_1421_; 
lean_dec(v___x_1417_);
v___x_1419_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0));
v___x_1420_ = ((size_t)1ULL);
v___x_1421_ = lean_usize_add(v_i_1410_, v___x_1420_);
v_i_1410_ = v___x_1421_;
v_b_1411_ = v___x_1419_;
goto _start;
}
else
{
lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
lean_dec(v_declName_1405_);
v___x_1423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1423_, 0, v___x_1417_);
v___x_1424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1423_);
v___x_1425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1424_);
lean_ctor_set(v___x_1425_, 1, v___x_1416_);
return v___x_1425_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___boxed(lean_object* v_declName_1426_, lean_object* v_env_1427_, lean_object* v_mayBeReserved_1428_, lean_object* v_as_1429_, lean_object* v_sz_1430_, lean_object* v_i_1431_, lean_object* v_b_1432_){
_start:
{
uint8_t v_mayBeReserved_boxed_1433_; size_t v_sz_boxed_1434_; size_t v_i_boxed_1435_; lean_object* v_res_1436_; 
v_mayBeReserved_boxed_1433_ = lean_unbox(v_mayBeReserved_1428_);
v_sz_boxed_1434_ = lean_unbox_usize(v_sz_1430_);
lean_dec(v_sz_1430_);
v_i_boxed_1435_ = lean_unbox_usize(v_i_1431_);
lean_dec(v_i_1431_);
v_res_1436_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(v_declName_1426_, v_env_1427_, v_mayBeReserved_boxed_1433_, v_as_1429_, v_sz_boxed_1434_, v_i_boxed_1435_, v_b_1432_);
lean_dec_ref(v_b_1432_);
lean_dec_ref(v_as_1429_);
lean_dec_ref(v_env_1427_);
return v_res_1436_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(lean_object* v_env_1437_, lean_object* v_opts_1438_, uint8_t v_mayBeReserved_1439_, lean_object* v_declName_1440_){
_start:
{
uint8_t v_isExporting_1456_; 
v_isExporting_1456_ = lean_ctor_get_uint8(v_env_1437_, sizeof(void*)*13);
if (v_isExporting_1456_ == 0)
{
goto v___jp_1441_;
}
else
{
lean_object* v___x_1457_; uint8_t v___x_1458_; 
v___x_1457_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_1458_ = l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(v_opts_1438_, v___x_1457_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1459_; 
lean_dec(v_declName_1440_);
v___x_1459_ = lean_box(0);
return v___x_1459_;
}
else
{
goto v___jp_1441_;
}
}
v___jp_1441_:
{
lean_object* v___x_1442_; uint8_t v___x_1443_; 
lean_inc(v_declName_1440_);
v___x_1442_ = l_Lean_mkPrivateName(v_env_1437_, v_declName_1440_);
v___x_1443_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1437_, v_mayBeReserved_1439_, v___x_1442_);
if (v___x_1443_ == 0)
{
lean_object* v___x_1444_; uint8_t v_isModule_1445_; 
lean_dec(v___x_1442_);
v___x_1444_ = l_Lean_Environment_header(v_env_1437_);
v_isModule_1445_ = lean_ctor_get_uint8(v___x_1444_, sizeof(void*)*8 + 4);
if (v_isModule_1445_ == 0)
{
lean_object* v___x_1446_; 
lean_dec_ref(v___x_1444_);
lean_dec(v_declName_1440_);
v___x_1446_ = lean_box(0);
return v___x_1446_;
}
else
{
lean_object* v_importAllModules_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; size_t v_sz_1450_; size_t v___x_1451_; lean_object* v___x_1452_; lean_object* v_fst_1453_; 
v_importAllModules_1447_ = lean_ctor_get(v___x_1444_, 6);
lean_inc_ref(v_importAllModules_1447_);
lean_dec_ref(v___x_1444_);
v___x_1448_ = lean_box(0);
v___x_1449_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0));
v_sz_1450_ = lean_array_size(v_importAllModules_1447_);
v___x_1451_ = ((size_t)0ULL);
v___x_1452_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(v_declName_1440_, v_env_1437_, v_mayBeReserved_1439_, v_importAllModules_1447_, v_sz_1450_, v___x_1451_, v___x_1449_);
lean_dec_ref(v_importAllModules_1447_);
v_fst_1453_ = lean_ctor_get(v___x_1452_, 0);
lean_inc(v_fst_1453_);
lean_dec_ref(v___x_1452_);
if (lean_obj_tag(v_fst_1453_) == 0)
{
return v___x_1448_;
}
else
{
lean_object* v_val_1454_; 
v_val_1454_ = lean_ctor_get(v_fst_1453_, 0);
lean_inc(v_val_1454_);
lean_dec_ref_known(v_fst_1453_, 1);
return v_val_1454_;
}
}
}
else
{
lean_object* v___x_1455_; 
lean_dec(v_declName_1440_);
v___x_1455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1455_, 0, v___x_1442_);
return v___x_1455_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName___boxed(lean_object* v_env_1460_, lean_object* v_opts_1461_, lean_object* v_mayBeReserved_1462_, lean_object* v_declName_1463_){
_start:
{
uint8_t v_mayBeReserved_boxed_1464_; lean_object* v_res_1465_; 
v_mayBeReserved_boxed_1464_ = lean_unbox(v_mayBeReserved_1462_);
v_res_1465_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1460_, v_opts_1461_, v_mayBeReserved_boxed_1464_, v_declName_1463_);
lean_dec_ref(v_opts_1461_);
lean_dec_ref(v_env_1460_);
return v_res_1465_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(lean_object* v_env_1466_, lean_object* v_opts_1467_, uint8_t v_mayBeReserved_1468_, lean_object* v_ns_1469_, lean_object* v_id_1470_){
_start:
{
lean_object* v_resolvedId_1471_; uint8_t v___x_1472_; lean_object* v_resolvedIds_1473_; 
lean_inc(v_id_1470_);
v_resolvedId_1471_ = l_Lean_Name_append(v_ns_1469_, v_id_1470_);
v___x_1472_ = l_Lean_Name_isAtomic(v_id_1470_);
lean_dec(v_id_1470_);
v_resolvedIds_1473_ = l_Lean_getAliases(v_env_1466_, v_resolvedId_1471_, v___x_1472_);
if (v___x_1472_ == 0)
{
goto v___jp_1474_;
}
else
{
uint8_t v___x_1480_; 
lean_inc(v_resolvedId_1471_);
v___x_1480_ = l_Lean_isProtected(v_env_1466_, v_resolvedId_1471_);
if (v___x_1480_ == 0)
{
goto v___jp_1474_;
}
else
{
lean_dec(v_resolvedId_1471_);
return v_resolvedIds_1473_;
}
}
v___jp_1474_:
{
uint8_t v___x_1475_; 
v___x_1475_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1466_, v_mayBeReserved_1468_, v_resolvedId_1471_);
if (v___x_1475_ == 0)
{
lean_object* v___x_1476_; 
v___x_1476_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1466_, v_opts_1467_, v_mayBeReserved_1468_, v_resolvedId_1471_);
if (lean_obj_tag(v___x_1476_) == 1)
{
lean_object* v_val_1477_; lean_object* v___x_1478_; 
v_val_1477_ = lean_ctor_get(v___x_1476_, 0);
lean_inc(v_val_1477_);
lean_dec_ref_known(v___x_1476_, 1);
v___x_1478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1478_, 0, v_val_1477_);
lean_ctor_set(v___x_1478_, 1, v_resolvedIds_1473_);
return v___x_1478_;
}
else
{
lean_dec(v___x_1476_);
return v_resolvedIds_1473_;
}
}
else
{
lean_object* v___x_1479_; 
v___x_1479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1479_, 0, v_resolvedId_1471_);
lean_ctor_set(v___x_1479_, 1, v_resolvedIds_1473_);
return v___x_1479_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName___boxed(lean_object* v_env_1481_, lean_object* v_opts_1482_, lean_object* v_mayBeReserved_1483_, lean_object* v_ns_1484_, lean_object* v_id_1485_){
_start:
{
uint8_t v_mayBeReserved_boxed_1486_; lean_object* v_res_1487_; 
v_mayBeReserved_boxed_1486_ = lean_unbox(v_mayBeReserved_1483_);
v_res_1487_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(v_env_1481_, v_opts_1482_, v_mayBeReserved_boxed_1486_, v_ns_1484_, v_id_1485_);
lean_dec_ref(v_opts_1482_);
lean_dec_ref(v_env_1481_);
return v_res_1487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(lean_object* v_env_1488_, lean_object* v_opts_1489_, uint8_t v_mayBeReserved_1490_, lean_object* v_id_1491_, lean_object* v_x_1492_){
_start:
{
if (lean_obj_tag(v_x_1492_) == 1)
{
lean_object* v_pre_1493_; lean_object* v___x_1494_; 
v_pre_1493_ = lean_ctor_get(v_x_1492_, 0);
lean_inc(v_pre_1493_);
lean_inc(v_id_1491_);
v___x_1494_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(v_env_1488_, v_opts_1489_, v_mayBeReserved_1490_, v_x_1492_, v_id_1491_);
if (lean_obj_tag(v___x_1494_) == 0)
{
v_x_1492_ = v_pre_1493_;
goto _start;
}
else
{
lean_dec(v_pre_1493_);
lean_dec(v_id_1491_);
return v___x_1494_;
}
}
else
{
lean_object* v___x_1496_; 
lean_dec(v_x_1492_);
lean_dec(v_id_1491_);
v___x_1496_ = lean_box(0);
return v___x_1496_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace___boxed(lean_object* v_env_1497_, lean_object* v_opts_1498_, lean_object* v_mayBeReserved_1499_, lean_object* v_id_1500_, lean_object* v_x_1501_){
_start:
{
uint8_t v_mayBeReserved_boxed_1502_; lean_object* v_res_1503_; 
v_mayBeReserved_boxed_1502_ = lean_unbox(v_mayBeReserved_1499_);
v_res_1503_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(v_env_1497_, v_opts_1498_, v_mayBeReserved_boxed_1502_, v_id_1500_, v_x_1501_);
lean_dec_ref(v_opts_1498_);
lean_dec_ref(v_env_1497_);
return v_res_1503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(lean_object* v_env_1504_, lean_object* v_opts_1505_, uint8_t v_mayBeReserved_1506_, lean_object* v_id_1507_){
_start:
{
uint8_t v___x_1508_; 
v___x_1508_ = l_Lean_Name_isAtomic(v_id_1507_);
if (v___x_1508_ == 0)
{
lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v_resolvedId_1511_; uint8_t v___x_1512_; 
v___x_1509_ = l_Lean_rootNamespace;
v___x_1510_ = lean_box(0);
v_resolvedId_1511_ = l_Lean_Name_replacePrefix(v_id_1507_, v___x_1509_, v___x_1510_);
v___x_1512_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1504_, v_mayBeReserved_1506_, v_resolvedId_1511_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; 
v___x_1513_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1504_, v_opts_1505_, v_mayBeReserved_1506_, v_resolvedId_1511_);
return v___x_1513_;
}
else
{
lean_object* v___x_1514_; 
v___x_1514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1514_, 0, v_resolvedId_1511_);
return v___x_1514_;
}
}
else
{
lean_object* v___x_1515_; 
lean_dec(v_id_1507_);
v___x_1515_ = lean_box(0);
return v___x_1515_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact___boxed(lean_object* v_env_1516_, lean_object* v_opts_1517_, lean_object* v_mayBeReserved_1518_, lean_object* v_id_1519_){
_start:
{
uint8_t v_mayBeReserved_boxed_1520_; lean_object* v_res_1521_; 
v_mayBeReserved_boxed_1520_ = lean_unbox(v_mayBeReserved_1518_);
v_res_1521_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(v_env_1516_, v_opts_1517_, v_mayBeReserved_boxed_1520_, v_id_1519_);
lean_dec_ref(v_opts_1517_);
lean_dec_ref(v_env_1516_);
return v_res_1521_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(lean_object* v_env_1522_, lean_object* v_opts_1523_, uint8_t v_mayBeReserved_1524_, lean_object* v_id_1525_, lean_object* v_x_1526_, lean_object* v_x_1527_){
_start:
{
if (lean_obj_tag(v_x_1526_) == 0)
{
lean_dec(v_id_1525_);
return v_x_1527_;
}
else
{
lean_object* v_head_1528_; 
v_head_1528_ = lean_ctor_get(v_x_1526_, 0);
lean_inc(v_head_1528_);
if (lean_obj_tag(v_head_1528_) == 0)
{
lean_object* v_tail_1529_; lean_object* v_ns_1530_; lean_object* v_except_1531_; uint8_t v___x_1532_; 
v_tail_1529_ = lean_ctor_get(v_x_1526_, 1);
lean_inc(v_tail_1529_);
lean_dec_ref_known(v_x_1526_, 2);
v_ns_1530_ = lean_ctor_get(v_head_1528_, 0);
lean_inc(v_ns_1530_);
v_except_1531_ = lean_ctor_get(v_head_1528_, 1);
lean_inc(v_except_1531_);
lean_dec_ref_known(v_head_1528_, 2);
v___x_1532_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_id_1525_, v_except_1531_);
lean_dec(v_except_1531_);
if (v___x_1532_ == 0)
{
lean_object* v_newResolvedIds_1533_; lean_object* v___x_1534_; 
lean_inc(v_id_1525_);
v_newResolvedIds_1533_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(v_env_1522_, v_opts_1523_, v_mayBeReserved_1524_, v_ns_1530_, v_id_1525_);
v___x_1534_ = l_List_appendTR___redArg(v_newResolvedIds_1533_, v_x_1527_);
v_x_1526_ = v_tail_1529_;
v_x_1527_ = v___x_1534_;
goto _start;
}
else
{
lean_dec(v_ns_1530_);
v_x_1526_ = v_tail_1529_;
goto _start;
}
}
else
{
lean_object* v_tail_1537_; lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1557_; 
v_tail_1537_ = lean_ctor_get(v_x_1526_, 1);
v_isSharedCheck_1557_ = !lean_is_exclusive(v_x_1526_);
if (v_isSharedCheck_1557_ == 0)
{
lean_object* v_unused_1558_; 
v_unused_1558_ = lean_ctor_get(v_x_1526_, 0);
lean_dec(v_unused_1558_);
v___x_1539_ = v_x_1526_;
v_isShared_1540_ = v_isSharedCheck_1557_;
goto v_resetjp_1538_;
}
else
{
lean_inc(v_tail_1537_);
lean_dec(v_x_1526_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1557_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v_id_1541_; lean_object* v_declName_1542_; uint8_t v___x_1543_; 
v_id_1541_ = lean_ctor_get(v_head_1528_, 0);
lean_inc(v_id_1541_);
v_declName_1542_ = lean_ctor_get(v_head_1528_, 1);
lean_inc(v_declName_1542_);
lean_dec_ref_known(v_head_1528_, 2);
v___x_1543_ = lean_name_eq(v_id_1541_, v_id_1525_);
if (v___x_1543_ == 0)
{
uint8_t v___x_1544_; 
v___x_1544_ = l_Lean_Name_isPrefixOf(v_id_1541_, v_id_1525_);
if (v___x_1544_ == 0)
{
lean_dec(v_declName_1542_);
lean_dec(v_id_1541_);
lean_del_object(v___x_1539_);
v_x_1526_ = v_tail_1537_;
goto _start;
}
else
{
lean_object* v_candidate_1546_; uint8_t v___x_1547_; 
lean_inc(v_id_1525_);
v_candidate_1546_ = l_Lean_Name_replacePrefix(v_id_1525_, v_id_1541_, v_declName_1542_);
lean_dec(v_declName_1542_);
lean_dec(v_id_1541_);
v___x_1547_ = l_Lean_Environment_contains(v_env_1522_, v_candidate_1546_, v___x_1544_);
if (v___x_1547_ == 0)
{
lean_dec(v_candidate_1546_);
lean_del_object(v___x_1539_);
v_x_1526_ = v_tail_1537_;
goto _start;
}
else
{
lean_object* v___x_1550_; 
if (v_isShared_1540_ == 0)
{
lean_ctor_set(v___x_1539_, 1, v_x_1527_);
lean_ctor_set(v___x_1539_, 0, v_candidate_1546_);
v___x_1550_ = v___x_1539_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v_candidate_1546_);
lean_ctor_set(v_reuseFailAlloc_1552_, 1, v_x_1527_);
v___x_1550_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
v_x_1526_ = v_tail_1537_;
v_x_1527_ = v___x_1550_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1554_; 
lean_dec(v_id_1541_);
if (v_isShared_1540_ == 0)
{
lean_ctor_set(v___x_1539_, 1, v_x_1527_);
lean_ctor_set(v___x_1539_, 0, v_declName_1542_);
v___x_1554_ = v___x_1539_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v_declName_1542_);
lean_ctor_set(v_reuseFailAlloc_1556_, 1, v_x_1527_);
v___x_1554_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
v_x_1526_ = v_tail_1537_;
v_x_1527_ = v___x_1554_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls___boxed(lean_object* v_env_1559_, lean_object* v_opts_1560_, lean_object* v_mayBeReserved_1561_, lean_object* v_id_1562_, lean_object* v_x_1563_, lean_object* v_x_1564_){
_start:
{
uint8_t v_mayBeReserved_boxed_1565_; lean_object* v_res_1566_; 
v_mayBeReserved_boxed_1565_ = lean_unbox(v_mayBeReserved_1561_);
v_res_1566_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(v_env_1559_, v_opts_1560_, v_mayBeReserved_boxed_1565_, v_id_1562_, v_x_1563_, v_x_1564_);
lean_dec_ref(v_opts_1560_);
lean_dec_ref(v_env_1559_);
return v_res_1566_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(lean_object* v_as_1568_){
_start:
{
lean_object* v___f_1569_; lean_object* v___x_1570_; 
v___f_1569_ = ((lean_object*)(l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0___closed__0));
v___x_1570_ = l_List_eraseDupsBy___redArg(v___f_1569_, v_as_1568_);
return v___x_1570_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(lean_object* v_projs_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_){
_start:
{
if (lean_obj_tag(v_a_1572_) == 0)
{
lean_object* v___x_1574_; 
lean_dec(v_projs_1571_);
v___x_1574_ = l_List_reverse___redArg(v_a_1573_);
return v___x_1574_;
}
else
{
lean_object* v_head_1575_; lean_object* v_tail_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1585_; 
v_head_1575_ = lean_ctor_get(v_a_1572_, 0);
v_tail_1576_ = lean_ctor_get(v_a_1572_, 1);
v_isSharedCheck_1585_ = !lean_is_exclusive(v_a_1572_);
if (v_isSharedCheck_1585_ == 0)
{
v___x_1578_ = v_a_1572_;
v_isShared_1579_ = v_isSharedCheck_1585_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_tail_1576_);
lean_inc(v_head_1575_);
lean_dec(v_a_1572_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1585_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
lean_object* v___x_1580_; lean_object* v___x_1582_; 
lean_inc(v_projs_1571_);
v___x_1580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1580_, 0, v_head_1575_);
lean_ctor_set(v___x_1580_, 1, v_projs_1571_);
if (v_isShared_1579_ == 0)
{
lean_ctor_set(v___x_1578_, 1, v_a_1573_);
lean_ctor_set(v___x_1578_, 0, v___x_1580_);
v___x_1582_ = v___x_1578_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v___x_1580_);
lean_ctor_set(v_reuseFailAlloc_1584_, 1, v_a_1573_);
v___x_1582_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
v_a_1572_ = v_tail_1576_;
v_a_1573_ = v___x_1582_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(lean_object* v_env_1586_, lean_object* v_opts_1587_, lean_object* v_ns_1588_, lean_object* v_openDecls_1589_, lean_object* v_extractionResult_1590_, lean_object* v_id_1591_, lean_object* v_projs_1592_){
_start:
{
if (lean_obj_tag(v_id_1591_) == 1)
{
lean_object* v_pre_1593_; lean_object* v_str_1594_; lean_object* v_imported_1595_; lean_object* v_ctx_1596_; lean_object* v_scopes_1597_; lean_object* v___x_1598_; lean_object* v_id_1599_; uint8_t v___y_1601_; lean_object* v___y_1602_; uint8_t v___y_1613_; lean_object* v___y_1614_; lean_object* v___y_1615_; uint8_t v___y_1621_; 
v_pre_1593_ = lean_ctor_get(v_id_1591_, 0);
lean_inc(v_pre_1593_);
v_str_1594_ = lean_ctor_get(v_id_1591_, 1);
lean_inc_ref(v_str_1594_);
v_imported_1595_ = lean_ctor_get(v_extractionResult_1590_, 1);
v_ctx_1596_ = lean_ctor_get(v_extractionResult_1590_, 2);
v_scopes_1597_ = lean_ctor_get(v_extractionResult_1590_, 3);
lean_inc(v_scopes_1597_);
lean_inc(v_ctx_1596_);
lean_inc(v_imported_1595_);
v___x_1598_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1598_, 0, v_id_1591_);
lean_ctor_set(v___x_1598_, 1, v_imported_1595_);
lean_ctor_set(v___x_1598_, 2, v_ctx_1596_);
lean_ctor_set(v___x_1598_, 3, v_scopes_1597_);
v_id_1599_ = l_Lean_MacroScopesView_review(v___x_1598_);
if (lean_obj_tag(v_id_1599_) == 1)
{
lean_object* v_str_1633_; uint8_t v___x_1634_; 
v_str_1633_ = lean_ctor_get(v_id_1599_, 1);
lean_inc_ref(v_str_1633_);
v___x_1634_ = l_Lean_isReservedNameCandidate(v_env_1586_, v_str_1633_);
v___y_1621_ = v___x_1634_;
goto v___jp_1620_;
}
else
{
uint8_t v___x_1635_; 
v___x_1635_ = 0;
v___y_1621_ = v___x_1635_;
goto v___jp_1620_;
}
v___jp_1600_:
{
lean_object* v_resolvedIds_1603_; uint8_t v___x_1604_; lean_object* v___x_1605_; lean_object* v_resolvedIds_1606_; 
lean_inc(v_openDecls_1589_);
lean_inc(v_id_1599_);
v_resolvedIds_1603_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(v_env_1586_, v_opts_1587_, v___y_1601_, v_id_1599_, v_openDecls_1589_, v___y_1602_);
v___x_1604_ = l_Lean_Name_isAtomic(v_id_1599_);
v___x_1605_ = l_Lean_getAliases(v_env_1586_, v_id_1599_, v___x_1604_);
lean_dec(v_id_1599_);
v_resolvedIds_1606_ = l_List_appendTR___redArg(v___x_1605_, v_resolvedIds_1603_);
if (lean_obj_tag(v_resolvedIds_1606_) == 0)
{
lean_object* v___x_1607_; 
v___x_1607_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1607_, 0, v_str_1594_);
lean_ctor_set(v___x_1607_, 1, v_projs_1592_);
v_id_1591_ = v_pre_1593_;
v_projs_1592_ = v___x_1607_;
goto _start;
}
else
{
lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; 
lean_dec_ref(v_str_1594_);
lean_dec(v_pre_1593_);
lean_dec(v_openDecls_1589_);
lean_dec(v_ns_1588_);
v___x_1609_ = l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(v_resolvedIds_1606_);
v___x_1610_ = lean_box(0);
v___x_1611_ = l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(v_projs_1592_, v___x_1609_, v___x_1610_);
return v___x_1611_;
}
}
v___jp_1612_:
{
lean_object* v___x_1616_; 
lean_inc(v_id_1599_);
v___x_1616_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1586_, v_opts_1587_, v___y_1613_, v_id_1599_);
if (lean_obj_tag(v___x_1616_) == 1)
{
lean_object* v_val_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; 
v_val_1617_ = lean_ctor_get(v___x_1616_, 0);
lean_inc(v_val_1617_);
lean_dec_ref_known(v___x_1616_, 1);
v___x_1618_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1618_, 0, v_val_1617_);
lean_ctor_set(v___x_1618_, 1, v___y_1614_);
v___x_1619_ = l_List_appendTR___redArg(v___x_1618_, v___y_1615_);
v___y_1601_ = v___y_1613_;
v___y_1602_ = v___x_1619_;
goto v___jp_1600_;
}
else
{
lean_dec(v___x_1616_);
lean_dec(v___y_1614_);
v___y_1601_ = v___y_1613_;
v___y_1602_ = v___y_1615_;
goto v___jp_1600_;
}
}
v___jp_1620_:
{
lean_object* v___x_1622_; 
lean_inc(v_ns_1588_);
lean_inc(v_id_1599_);
v___x_1622_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(v_env_1586_, v_opts_1587_, v___y_1621_, v_id_1599_, v_ns_1588_);
if (lean_obj_tag(v___x_1622_) == 0)
{
lean_object* v___x_1623_; 
lean_inc(v_id_1599_);
v___x_1623_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(v_env_1586_, v_opts_1587_, v___y_1621_, v_id_1599_);
if (lean_obj_tag(v___x_1623_) == 0)
{
uint8_t v___x_1624_; 
v___x_1624_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1586_, v___y_1621_, v_id_1599_);
if (v___x_1624_ == 0)
{
v___y_1613_ = v___y_1621_;
v___y_1614_ = v___x_1622_;
v___y_1615_ = v___x_1622_;
goto v___jp_1612_;
}
else
{
lean_object* v___x_1625_; 
lean_inc(v_id_1599_);
v___x_1625_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1625_, 0, v_id_1599_);
lean_ctor_set(v___x_1625_, 1, v___x_1622_);
v___y_1613_ = v___y_1621_;
v___y_1614_ = v___x_1622_;
v___y_1615_ = v___x_1625_;
goto v___jp_1612_;
}
}
else
{
lean_object* v_val_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; 
lean_dec(v_id_1599_);
lean_dec_ref(v_str_1594_);
lean_dec(v_pre_1593_);
lean_dec(v_openDecls_1589_);
lean_dec(v_ns_1588_);
v_val_1626_ = lean_ctor_get(v___x_1623_, 0);
lean_inc(v_val_1626_);
lean_dec_ref_known(v___x_1623_, 1);
v___x_1627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1627_, 0, v_val_1626_);
lean_ctor_set(v___x_1627_, 1, v_projs_1592_);
v___x_1628_ = lean_box(0);
v___x_1629_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1629_, 0, v___x_1627_);
lean_ctor_set(v___x_1629_, 1, v___x_1628_);
return v___x_1629_;
}
}
else
{
lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; 
lean_dec(v_id_1599_);
lean_dec_ref(v_str_1594_);
lean_dec(v_pre_1593_);
lean_dec(v_openDecls_1589_);
lean_dec(v_ns_1588_);
v___x_1630_ = l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(v___x_1622_);
v___x_1631_ = lean_box(0);
v___x_1632_ = l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(v_projs_1592_, v___x_1630_, v___x_1631_);
return v___x_1632_;
}
}
}
else
{
lean_object* v___x_1636_; 
lean_dec(v_projs_1592_);
lean_dec(v_id_1591_);
lean_dec(v_openDecls_1589_);
lean_dec(v_ns_1588_);
v___x_1636_ = lean_box(0);
return v___x_1636_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop___boxed(lean_object* v_env_1637_, lean_object* v_opts_1638_, lean_object* v_ns_1639_, lean_object* v_openDecls_1640_, lean_object* v_extractionResult_1641_, lean_object* v_id_1642_, lean_object* v_projs_1643_){
_start:
{
lean_object* v_res_1644_; 
v_res_1644_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(v_env_1637_, v_opts_1638_, v_ns_1639_, v_openDecls_1640_, v_extractionResult_1641_, v_id_1642_, v_projs_1643_);
lean_dec_ref(v_extractionResult_1641_);
lean_dec_ref(v_opts_1638_);
lean_dec_ref(v_env_1637_);
return v_res_1644_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object* v_env_1645_, lean_object* v_opts_1646_, lean_object* v_ns_1647_, lean_object* v_openDecls_1648_, lean_object* v_id_1649_){
_start:
{
lean_object* v_extractionResult_1650_; lean_object* v_name_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; 
v_extractionResult_1650_ = l_Lean_extractMacroScopes(v_id_1649_);
v_name_1651_ = lean_ctor_get(v_extractionResult_1650_, 0);
lean_inc(v_name_1651_);
v___x_1652_ = lean_box(0);
v___x_1653_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(v_env_1645_, v_opts_1646_, v_ns_1647_, v_openDecls_1648_, v_extractionResult_1650_, v_name_1651_, v___x_1652_);
lean_dec_ref(v_extractionResult_1650_);
return v___x_1653_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveGlobalName___boxed(lean_object* v_env_1654_, lean_object* v_opts_1655_, lean_object* v_ns_1656_, lean_object* v_openDecls_1657_, lean_object* v_id_1658_){
_start:
{
lean_object* v_res_1659_; 
v_res_1659_ = l_Lean_ResolveName_resolveGlobalName(v_env_1654_, v_opts_1655_, v_ns_1656_, v_openDecls_1657_, v_id_1658_);
lean_dec_ref(v_opts_1655_);
lean_dec_ref(v_env_1654_);
return v_res_1659_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_ResolveName_resolveNamespaceUsingScope_x3f_spec__0(lean_object* v_msg_1660_){
_start:
{
lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1661_ = lean_box(0);
v___x_1662_ = lean_panic_fn_borrowed(v___x_1661_, v_msg_1660_);
return v___x_1662_;
}
}
static lean_object* _init_l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3(void){
_start:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1666_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2));
v___x_1667_ = lean_unsigned_to_nat(9u);
v___x_1668_ = lean_unsigned_to_nat(258u);
v___x_1669_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__1));
v___x_1670_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0));
v___x_1671_ = l_mkPanicMessageWithDecl(v___x_1670_, v___x_1669_, v___x_1668_, v___x_1667_, v___x_1666_);
return v___x_1671_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(lean_object* v_env_1672_, lean_object* v_n_1673_, lean_object* v_ns_1674_){
_start:
{
switch(lean_obj_tag(v_ns_1674_))
{
case 1:
{
lean_object* v_pre_1675_; lean_object* v___x_1676_; uint8_t v___x_1677_; 
v_pre_1675_ = lean_ctor_get(v_ns_1674_, 0);
lean_inc(v_pre_1675_);
lean_inc(v_n_1673_);
v___x_1676_ = l_Lean_Name_append(v_ns_1674_, v_n_1673_);
v___x_1677_ = l_Lean_Environment_isNamespace(v_env_1672_, v___x_1676_);
if (v___x_1677_ == 0)
{
lean_dec(v___x_1676_);
v_ns_1674_ = v_pre_1675_;
goto _start;
}
else
{
lean_object* v___x_1679_; 
lean_dec(v_pre_1675_);
lean_dec(v_n_1673_);
v___x_1679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1679_, 0, v___x_1676_);
return v___x_1679_;
}
}
case 0:
{
lean_object* v___x_1680_; lean_object* v_n_1681_; uint8_t v___x_1682_; 
v___x_1680_ = l_Lean_rootNamespace;
v_n_1681_ = l_Lean_Name_replacePrefix(v_n_1673_, v___x_1680_, v_ns_1674_);
v___x_1682_ = l_Lean_Environment_isNamespace(v_env_1672_, v_n_1681_);
if (v___x_1682_ == 0)
{
lean_object* v___x_1683_; 
lean_dec(v_n_1681_);
v___x_1683_ = lean_box(0);
return v___x_1683_;
}
else
{
lean_object* v___x_1684_; 
v___x_1684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1684_, 0, v_n_1681_);
return v___x_1684_;
}
}
default: 
{
lean_object* v___x_1685_; lean_object* v___x_1686_; 
lean_dec(v_ns_1674_);
lean_dec(v_n_1673_);
v___x_1685_ = lean_obj_once(&l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3, &l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3_once, _init_l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3);
v___x_1686_ = l_panic___at___00Lean_ResolveName_resolveNamespaceUsingScope_x3f_spec__0(v___x_1685_);
return v___x_1686_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___boxed(lean_object* v_env_1687_, lean_object* v_n_1688_, lean_object* v_ns_1689_){
_start:
{
lean_object* v_res_1690_; 
v_res_1690_ = l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(v_env_1687_, v_n_1688_, v_ns_1689_);
lean_dec_ref(v_env_1687_);
return v_res_1690_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(lean_object* v_env_1691_, lean_object* v_n_1692_, lean_object* v_x_1693_){
_start:
{
if (lean_obj_tag(v_x_1693_) == 0)
{
lean_object* v___x_1694_; 
lean_dec(v_n_1692_);
v___x_1694_ = lean_box(0);
return v___x_1694_;
}
else
{
lean_object* v_head_1695_; 
v_head_1695_ = lean_ctor_get(v_x_1693_, 0);
if (lean_obj_tag(v_head_1695_) == 0)
{
lean_object* v_tail_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1711_; 
lean_inc_ref(v_head_1695_);
v_tail_1696_ = lean_ctor_get(v_x_1693_, 1);
v_isSharedCheck_1711_ = !lean_is_exclusive(v_x_1693_);
if (v_isSharedCheck_1711_ == 0)
{
lean_object* v_unused_1712_; 
v_unused_1712_ = lean_ctor_get(v_x_1693_, 0);
lean_dec(v_unused_1712_);
v___x_1698_ = v_x_1693_;
v_isShared_1699_ = v_isSharedCheck_1711_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_tail_1696_);
lean_dec(v_x_1693_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1711_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
lean_object* v_ns_1700_; lean_object* v_except_1701_; lean_object* v___x_1702_; uint8_t v___x_1703_; 
v_ns_1700_ = lean_ctor_get(v_head_1695_, 0);
lean_inc(v_ns_1700_);
v_except_1701_ = lean_ctor_get(v_head_1695_, 1);
lean_inc(v_except_1701_);
lean_dec_ref_known(v_head_1695_, 2);
lean_inc(v_n_1692_);
v___x_1702_ = l_Lean_Name_append(v_ns_1700_, v_n_1692_);
v___x_1703_ = l_Lean_Environment_isNamespace(v_env_1691_, v___x_1702_);
if (v___x_1703_ == 0)
{
lean_dec(v___x_1702_);
lean_dec(v_except_1701_);
lean_del_object(v___x_1698_);
v_x_1693_ = v_tail_1696_;
goto _start;
}
else
{
uint8_t v___x_1705_; 
v___x_1705_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_n_1692_, v_except_1701_);
lean_dec(v_except_1701_);
if (v___x_1705_ == 0)
{
lean_object* v___x_1706_; lean_object* v___x_1708_; 
v___x_1706_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1691_, v_n_1692_, v_tail_1696_);
if (v_isShared_1699_ == 0)
{
lean_ctor_set(v___x_1698_, 1, v___x_1706_);
lean_ctor_set(v___x_1698_, 0, v___x_1702_);
v___x_1708_ = v___x_1698_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1709_; 
v_reuseFailAlloc_1709_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1709_, 0, v___x_1702_);
lean_ctor_set(v_reuseFailAlloc_1709_, 1, v___x_1706_);
v___x_1708_ = v_reuseFailAlloc_1709_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
return v___x_1708_;
}
}
else
{
lean_dec(v___x_1702_);
lean_del_object(v___x_1698_);
v_x_1693_ = v_tail_1696_;
goto _start;
}
}
}
}
else
{
lean_object* v_tail_1713_; 
v_tail_1713_ = lean_ctor_get(v_x_1693_, 1);
lean_inc(v_tail_1713_);
lean_dec_ref_known(v_x_1693_, 2);
v_x_1693_ = v_tail_1713_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingOpenDecls___boxed(lean_object* v_env_1715_, lean_object* v_n_1716_, lean_object* v_x_1717_){
_start:
{
lean_object* v_res_1718_; 
v_res_1718_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1715_, v_n_1716_, v_x_1717_);
lean_dec_ref(v_env_1715_);
return v_res_1718_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespace(lean_object* v_env_1719_, lean_object* v_ns_1720_, lean_object* v_openDecls_1721_, lean_object* v_id_1722_){
_start:
{
lean_object* v___x_1723_; 
lean_inc(v_id_1722_);
v___x_1723_ = l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(v_env_1719_, v_id_1722_, v_ns_1720_);
if (lean_obj_tag(v___x_1723_) == 0)
{
lean_object* v___x_1724_; 
v___x_1724_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1719_, v_id_1722_, v_openDecls_1721_);
return v___x_1724_;
}
else
{
lean_object* v_val_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; 
v_val_1725_ = lean_ctor_get(v___x_1723_, 0);
lean_inc(v_val_1725_);
lean_dec_ref_known(v___x_1723_, 1);
v___x_1726_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1719_, v_id_1722_, v_openDecls_1721_);
v___x_1727_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1727_, 0, v_val_1725_);
lean_ctor_set(v___x_1727_, 1, v___x_1726_);
return v___x_1727_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespace___boxed(lean_object* v_env_1728_, lean_object* v_ns_1729_, lean_object* v_openDecls_1730_, lean_object* v_id_1731_){
_start:
{
lean_object* v_res_1732_; 
v_res_1732_ = l_Lean_ResolveName_resolveNamespace(v_env_1728_, v_ns_1729_, v_openDecls_1730_, v_id_1731_);
lean_dec_ref(v_env_1728_);
return v_res_1732_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadResolveNameOfMonadLift___redArg(lean_object* v_inst_1733_, lean_object* v_inst_1734_){
_start:
{
lean_object* v_getCurrNamespace_1735_; lean_object* v_getOpenDecls_1736_; lean_object* v___x_1738_; uint8_t v_isShared_1739_; uint8_t v_isSharedCheck_1745_; 
v_getCurrNamespace_1735_ = lean_ctor_get(v_inst_1734_, 0);
v_getOpenDecls_1736_ = lean_ctor_get(v_inst_1734_, 1);
v_isSharedCheck_1745_ = !lean_is_exclusive(v_inst_1734_);
if (v_isSharedCheck_1745_ == 0)
{
v___x_1738_ = v_inst_1734_;
v_isShared_1739_ = v_isSharedCheck_1745_;
goto v_resetjp_1737_;
}
else
{
lean_inc(v_getOpenDecls_1736_);
lean_inc(v_getCurrNamespace_1735_);
lean_dec(v_inst_1734_);
v___x_1738_ = lean_box(0);
v_isShared_1739_ = v_isSharedCheck_1745_;
goto v_resetjp_1737_;
}
v_resetjp_1737_:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1743_; 
lean_inc(v_inst_1733_);
v___x_1740_ = lean_apply_2(v_inst_1733_, lean_box(0), v_getCurrNamespace_1735_);
v___x_1741_ = lean_apply_2(v_inst_1733_, lean_box(0), v_getOpenDecls_1736_);
if (v_isShared_1739_ == 0)
{
lean_ctor_set(v___x_1738_, 1, v___x_1741_);
lean_ctor_set(v___x_1738_, 0, v___x_1740_);
v___x_1743_ = v___x_1738_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v___x_1740_);
lean_ctor_set(v_reuseFailAlloc_1744_, 1, v___x_1741_);
v___x_1743_ = v_reuseFailAlloc_1744_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
return v___x_1743_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadResolveNameOfMonadLift(lean_object* v_m_1746_, lean_object* v_n_1747_, lean_object* v_inst_1748_, lean_object* v_inst_1749_){
_start:
{
lean_object* v___x_1750_; 
v___x_1750_ = l_Lean_instMonadResolveNameOfMonadLift___redArg(v_inst_1748_, v_inst_1749_);
return v___x_1750_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1752_; lean_object* v___x_1753_; 
v___x_1752_ = ((lean_object*)(l_Lean_checkPrivateInPublic___redArg___lam__0___closed__0));
v___x_1753_ = l_Lean_stringToMessageData(v___x_1752_);
return v___x_1753_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1755_; lean_object* v___x_1756_; 
v___x_1755_ = ((lean_object*)(l_Lean_checkPrivateInPublic___redArg___lam__0___closed__2));
v___x_1756_ = l_Lean_stringToMessageData(v___x_1755_);
return v___x_1756_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0(lean_object* v_____do__lift_1757_, lean_object* v_toPure_1758_, lean_object* v_id_1759_, lean_object* v_inst_1760_, lean_object* v_inst_1761_, lean_object* v_inst_1762_, lean_object* v_inst_1763_, uint8_t v_____do__lift_1764_){
_start:
{
uint8_t v_isExporting_1768_; 
v_isExporting_1768_ = lean_ctor_get_uint8(v_____do__lift_1757_, sizeof(void*)*13);
if (v_isExporting_1768_ == 0)
{
lean_dec_ref(v_inst_1763_);
lean_dec(v_inst_1762_);
lean_dec_ref(v_inst_1761_);
lean_dec_ref(v_inst_1760_);
lean_dec(v_id_1759_);
goto v___jp_1765_;
}
else
{
uint8_t v___x_1769_; 
v___x_1769_ = l_Lean_isPrivateName(v_id_1759_);
if (v___x_1769_ == 0)
{
lean_dec_ref(v_inst_1763_);
lean_dec(v_inst_1762_);
lean_dec_ref(v_inst_1761_);
lean_dec_ref(v_inst_1760_);
lean_dec(v_id_1759_);
goto v___jp_1765_;
}
else
{
if (v_____do__lift_1764_ == 0)
{
lean_dec_ref(v_inst_1763_);
lean_dec(v_inst_1762_);
lean_dec_ref(v_inst_1761_);
lean_dec_ref(v_inst_1760_);
lean_dec(v_id_1759_);
goto v___jp_1765_;
}
else
{
lean_object* v___x_1770_; uint8_t v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; 
lean_dec(v_toPure_1758_);
v___x_1770_ = lean_obj_once(&l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1, &l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1_once, _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1);
v___x_1771_ = 0;
v___x_1772_ = l_Lean_MessageData_ofConstName(v_id_1759_, v___x_1771_);
v___x_1773_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1773_, 0, v___x_1770_);
lean_ctor_set(v___x_1773_, 1, v___x_1772_);
v___x_1774_ = lean_obj_once(&l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3, &l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3_once, _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3);
v___x_1775_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1773_);
lean_ctor_set(v___x_1775_, 1, v___x_1774_);
v___x_1776_ = l_Lean_logWarning___redArg(v_inst_1760_, v_inst_1761_, v_inst_1762_, v_inst_1763_, v___x_1775_);
return v___x_1776_;
}
}
}
v___jp_1765_:
{
lean_object* v___x_1766_; lean_object* v___x_1767_; 
v___x_1766_ = lean_box(0);
v___x_1767_ = lean_apply_2(v_toPure_1758_, lean_box(0), v___x_1766_);
return v___x_1767_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___boxed(lean_object* v_____do__lift_1777_, lean_object* v_toPure_1778_, lean_object* v_id_1779_, lean_object* v_inst_1780_, lean_object* v_inst_1781_, lean_object* v_inst_1782_, lean_object* v_inst_1783_, lean_object* v_____do__lift_1784_){
_start:
{
uint8_t v_____do__lift_199__boxed_1785_; lean_object* v_res_1786_; 
v_____do__lift_199__boxed_1785_ = lean_unbox(v_____do__lift_1784_);
v_res_1786_ = l_Lean_checkPrivateInPublic___redArg___lam__0(v_____do__lift_1777_, v_toPure_1778_, v_id_1779_, v_inst_1780_, v_inst_1781_, v_inst_1782_, v_inst_1783_, v_____do__lift_199__boxed_1785_);
lean_dec_ref(v_____do__lift_1777_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__1(lean_object* v_toPure_1787_, lean_object* v_id_1788_, lean_object* v_inst_1789_, lean_object* v_inst_1790_, lean_object* v_inst_1791_, lean_object* v_inst_1792_, lean_object* v___x_1793_, lean_object* v_toBind_1794_, lean_object* v_____do__lift_1795_){
_start:
{
lean_object* v___f_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; 
lean_inc_ref(v_inst_1792_);
lean_inc_ref(v_inst_1789_);
v___f_1796_ = lean_alloc_closure((void*)(l_Lean_checkPrivateInPublic___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_1796_, 0, v_____do__lift_1795_);
lean_closure_set(v___f_1796_, 1, v_toPure_1787_);
lean_closure_set(v___f_1796_, 2, v_id_1788_);
lean_closure_set(v___f_1796_, 3, v_inst_1789_);
lean_closure_set(v___f_1796_, 4, v_inst_1790_);
lean_closure_set(v___f_1796_, 5, v_inst_1791_);
lean_closure_set(v___f_1796_, 6, v_inst_1792_);
v___x_1797_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_1798_ = l_Lean_Option_getM___redArg(v_inst_1789_, v_inst_1792_, v___x_1793_, v___x_1797_);
v___x_1799_ = lean_apply_4(v_toBind_1794_, lean_box(0), lean_box(0), v___x_1798_, v___f_1796_);
return v___x_1799_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg(lean_object* v_inst_1800_, lean_object* v_inst_1801_, lean_object* v_inst_1802_, lean_object* v_inst_1803_, lean_object* v_inst_1804_, lean_object* v_id_1805_){
_start:
{
lean_object* v___x_1806_; lean_object* v_toApplicative_1807_; lean_object* v_toBind_1808_; lean_object* v_getEnv_1809_; lean_object* v_toPure_1810_; lean_object* v___f_1811_; lean_object* v___x_1812_; 
v___x_1806_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1807_ = lean_ctor_get(v_inst_1800_, 0);
v_toBind_1808_ = lean_ctor_get(v_inst_1800_, 1);
lean_inc_n(v_toBind_1808_, 2);
v_getEnv_1809_ = lean_ctor_get(v_inst_1801_, 0);
lean_inc(v_getEnv_1809_);
lean_dec_ref(v_inst_1801_);
v_toPure_1810_ = lean_ctor_get(v_toApplicative_1807_, 1);
lean_inc(v_toPure_1810_);
v___f_1811_ = lean_alloc_closure((void*)(l_Lean_checkPrivateInPublic___redArg___lam__1), 9, 8);
lean_closure_set(v___f_1811_, 0, v_toPure_1810_);
lean_closure_set(v___f_1811_, 1, v_id_1805_);
lean_closure_set(v___f_1811_, 2, v_inst_1800_);
lean_closure_set(v___f_1811_, 3, v_inst_1803_);
lean_closure_set(v___f_1811_, 4, v_inst_1804_);
lean_closure_set(v___f_1811_, 5, v_inst_1802_);
lean_closure_set(v___f_1811_, 6, v___x_1806_);
lean_closure_set(v___f_1811_, 7, v_toBind_1808_);
v___x_1812_ = lean_apply_4(v_toBind_1808_, lean_box(0), lean_box(0), v_getEnv_1809_, v___f_1811_);
return v___x_1812_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic(lean_object* v_m_1813_, lean_object* v_inst_1814_, lean_object* v_inst_1815_, lean_object* v_inst_1816_, lean_object* v_inst_1817_, lean_object* v_inst_1818_, lean_object* v_id_1819_){
_start:
{
lean_object* v___x_1820_; 
v___x_1820_ = l_Lean_checkPrivateInPublic___redArg(v_inst_1814_, v_inst_1815_, v_inst_1816_, v_inst_1817_, v_inst_1818_, v_id_1819_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__0(lean_object* v_env_1821_, lean_object* v_n_1822_, lean_object* v_toPure_1823_, uint8_t v___y_1824_, uint8_t v___x_1825_, lean_object* v_____r_1826_){
_start:
{
lean_object* v___x_1827_; 
v___x_1827_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1821_, v_n_1822_);
if (lean_obj_tag(v___x_1827_) == 0)
{
lean_object* v___x_1828_; lean_object* v___x_1829_; 
v___x_1828_ = lean_box(v___y_1824_);
v___x_1829_ = lean_apply_2(v_toPure_1823_, lean_box(0), v___x_1828_);
return v___x_1829_;
}
else
{
lean_object* v_val_1830_; lean_object* v___x_1831_; uint8_t v_isModule_1832_; 
v_val_1830_ = lean_ctor_get(v___x_1827_, 0);
lean_inc(v_val_1830_);
lean_dec_ref_known(v___x_1827_, 1);
v___x_1831_ = l_Lean_Environment_header(v_env_1821_);
v_isModule_1832_ = lean_ctor_get_uint8(v___x_1831_, sizeof(void*)*8 + 4);
if (v_isModule_1832_ == 0)
{
lean_object* v___x_1833_; lean_object* v___x_1834_; 
lean_dec_ref(v___x_1831_);
lean_dec(v_val_1830_);
v___x_1833_ = lean_box(v___x_1825_);
v___x_1834_ = lean_apply_2(v_toPure_1823_, lean_box(0), v___x_1833_);
return v___x_1834_;
}
else
{
lean_object* v_modules_1835_; lean_object* v___x_1836_; uint8_t v___x_1837_; 
v_modules_1835_ = lean_ctor_get(v___x_1831_, 3);
lean_inc_ref(v_modules_1835_);
lean_dec_ref(v___x_1831_);
v___x_1836_ = lean_array_get_size(v_modules_1835_);
v___x_1837_ = lean_nat_dec_lt(v_val_1830_, v___x_1836_);
if (v___x_1837_ == 0)
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
lean_dec_ref(v_modules_1835_);
lean_dec(v_val_1830_);
v___x_1838_ = lean_box(v_isModule_1832_);
v___x_1839_ = lean_apply_2(v_toPure_1823_, lean_box(0), v___x_1838_);
return v___x_1839_;
}
else
{
lean_object* v___x_1840_; lean_object* v_toImport_1841_; uint8_t v_importAll_1842_; 
v___x_1840_ = lean_array_fget(v_modules_1835_, v_val_1830_);
lean_dec(v_val_1830_);
lean_dec_ref(v_modules_1835_);
v_toImport_1841_ = lean_ctor_get(v___x_1840_, 0);
lean_inc_ref(v_toImport_1841_);
lean_dec(v___x_1840_);
v_importAll_1842_ = lean_ctor_get_uint8(v_toImport_1841_, sizeof(void*)*1);
lean_dec_ref(v_toImport_1841_);
if (v_importAll_1842_ == 0)
{
lean_object* v___x_1843_; lean_object* v___x_1844_; 
v___x_1843_ = lean_box(v_isModule_1832_);
v___x_1844_ = lean_apply_2(v_toPure_1823_, lean_box(0), v___x_1843_);
return v___x_1844_;
}
else
{
lean_object* v___x_1845_; lean_object* v___x_1846_; 
v___x_1845_ = lean_box(v___y_1824_);
v___x_1846_ = lean_apply_2(v_toPure_1823_, lean_box(0), v___x_1845_);
return v___x_1846_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__0___boxed(lean_object* v_env_1847_, lean_object* v_n_1848_, lean_object* v_toPure_1849_, lean_object* v___y_1850_, lean_object* v___x_1851_, lean_object* v_____r_1852_){
_start:
{
uint8_t v___y_386__boxed_1853_; uint8_t v___x_387__boxed_1854_; lean_object* v_res_1855_; 
v___y_386__boxed_1853_ = lean_unbox(v___y_1850_);
v___x_387__boxed_1854_ = lean_unbox(v___x_1851_);
v_res_1855_ = l_Lean_isInaccessiblePrivateName___redArg___lam__0(v_env_1847_, v_n_1848_, v_toPure_1849_, v___y_386__boxed_1853_, v___x_387__boxed_1854_, v_____r_1852_);
lean_dec(v_n_1848_);
lean_dec_ref(v_env_1847_);
return v_res_1855_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__1(lean_object* v_env_1856_, lean_object* v_n_1857_, lean_object* v_toPure_1858_, uint8_t v___x_1859_, lean_object* v_inst_1860_, lean_object* v_inst_1861_, lean_object* v_inst_1862_, lean_object* v_inst_1863_, lean_object* v_inst_1864_, lean_object* v_toBind_1865_, uint8_t v___y_1866_, uint8_t v_____do__lift_1867_){
_start:
{
uint8_t v___y_1869_; uint8_t v_isExporting_1875_; 
v_isExporting_1875_ = lean_ctor_get_uint8(v_env_1856_, sizeof(void*)*13);
if (v_isExporting_1875_ == 0)
{
v___y_1869_ = v___y_1866_;
goto v___jp_1868_;
}
else
{
if (v_____do__lift_1867_ == 0)
{
lean_object* v___x_1876_; lean_object* v___x_1877_; 
lean_dec(v_toBind_1865_);
lean_dec(v_inst_1864_);
lean_dec_ref(v_inst_1863_);
lean_dec_ref(v_inst_1862_);
lean_dec_ref(v_inst_1861_);
lean_dec_ref(v_inst_1860_);
lean_dec(v_n_1857_);
lean_dec_ref(v_env_1856_);
v___x_1876_ = lean_box(v___x_1859_);
v___x_1877_ = lean_apply_2(v_toPure_1858_, lean_box(0), v___x_1876_);
return v___x_1877_;
}
else
{
v___y_1869_ = v___y_1866_;
goto v___jp_1868_;
}
}
v___jp_1868_:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___f_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; 
v___x_1870_ = lean_box(v___y_1869_);
v___x_1871_ = lean_box(v___x_1859_);
lean_inc(v_n_1857_);
v___f_1872_ = lean_alloc_closure((void*)(l_Lean_isInaccessiblePrivateName___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1872_, 0, v_env_1856_);
lean_closure_set(v___f_1872_, 1, v_n_1857_);
lean_closure_set(v___f_1872_, 2, v_toPure_1858_);
lean_closure_set(v___f_1872_, 3, v___x_1870_);
lean_closure_set(v___f_1872_, 4, v___x_1871_);
v___x_1873_ = l_Lean_checkPrivateInPublic___redArg(v_inst_1860_, v_inst_1861_, v_inst_1862_, v_inst_1863_, v_inst_1864_, v_n_1857_);
v___x_1874_ = lean_apply_4(v_toBind_1865_, lean_box(0), lean_box(0), v___x_1873_, v___f_1872_);
return v___x_1874_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__1___boxed(lean_object* v_env_1878_, lean_object* v_n_1879_, lean_object* v_toPure_1880_, lean_object* v___x_1881_, lean_object* v_inst_1882_, lean_object* v_inst_1883_, lean_object* v_inst_1884_, lean_object* v_inst_1885_, lean_object* v_inst_1886_, lean_object* v_toBind_1887_, lean_object* v___y_1888_, lean_object* v_____do__lift_1889_){
_start:
{
uint8_t v___x_427__boxed_1890_; uint8_t v___y_433__boxed_1891_; uint8_t v_____do__lift_434__boxed_1892_; lean_object* v_res_1893_; 
v___x_427__boxed_1890_ = lean_unbox(v___x_1881_);
v___y_433__boxed_1891_ = lean_unbox(v___y_1888_);
v_____do__lift_434__boxed_1892_ = lean_unbox(v_____do__lift_1889_);
v_res_1893_ = l_Lean_isInaccessiblePrivateName___redArg___lam__1(v_env_1878_, v_n_1879_, v_toPure_1880_, v___x_427__boxed_1890_, v_inst_1882_, v_inst_1883_, v_inst_1884_, v_inst_1885_, v_inst_1886_, v_toBind_1887_, v___y_433__boxed_1891_, v_____do__lift_434__boxed_1892_);
return v_res_1893_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__2(lean_object* v_n_1894_, lean_object* v_toPure_1895_, uint8_t v___x_1896_, lean_object* v_inst_1897_, lean_object* v_inst_1898_, lean_object* v_inst_1899_, lean_object* v_inst_1900_, lean_object* v_inst_1901_, lean_object* v_toBind_1902_, uint8_t v___y_1903_, lean_object* v___x_1904_, lean_object* v_env_1905_){
_start:
{
lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___f_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; 
v___x_1906_ = lean_box(v___x_1896_);
v___x_1907_ = lean_box(v___y_1903_);
lean_inc(v_toBind_1902_);
lean_inc_ref(v_inst_1899_);
lean_inc_ref(v_inst_1897_);
v___f_1908_ = lean_alloc_closure((void*)(l_Lean_isInaccessiblePrivateName___redArg___lam__1___boxed), 12, 11);
lean_closure_set(v___f_1908_, 0, v_env_1905_);
lean_closure_set(v___f_1908_, 1, v_n_1894_);
lean_closure_set(v___f_1908_, 2, v_toPure_1895_);
lean_closure_set(v___f_1908_, 3, v___x_1906_);
lean_closure_set(v___f_1908_, 4, v_inst_1897_);
lean_closure_set(v___f_1908_, 5, v_inst_1898_);
lean_closure_set(v___f_1908_, 6, v_inst_1899_);
lean_closure_set(v___f_1908_, 7, v_inst_1900_);
lean_closure_set(v___f_1908_, 8, v_inst_1901_);
lean_closure_set(v___f_1908_, 9, v_toBind_1902_);
lean_closure_set(v___f_1908_, 10, v___x_1907_);
v___x_1909_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_1910_ = l_Lean_Option_getM___redArg(v_inst_1897_, v_inst_1899_, v___x_1904_, v___x_1909_);
v___x_1911_ = lean_apply_4(v_toBind_1902_, lean_box(0), lean_box(0), v___x_1910_, v___f_1908_);
return v___x_1911_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__2___boxed(lean_object* v_n_1912_, lean_object* v_toPure_1913_, lean_object* v___x_1914_, lean_object* v_inst_1915_, lean_object* v_inst_1916_, lean_object* v_inst_1917_, lean_object* v_inst_1918_, lean_object* v_inst_1919_, lean_object* v_toBind_1920_, lean_object* v___y_1921_, lean_object* v___x_1922_, lean_object* v_env_1923_){
_start:
{
uint8_t v___x_469__boxed_1924_; uint8_t v___y_475__boxed_1925_; lean_object* v_res_1926_; 
v___x_469__boxed_1924_ = lean_unbox(v___x_1914_);
v___y_475__boxed_1925_ = lean_unbox(v___y_1921_);
v_res_1926_ = l_Lean_isInaccessiblePrivateName___redArg___lam__2(v_n_1912_, v_toPure_1913_, v___x_469__boxed_1924_, v_inst_1915_, v_inst_1916_, v_inst_1917_, v_inst_1918_, v_inst_1919_, v_toBind_1920_, v___y_475__boxed_1925_, v___x_1922_, v_env_1923_);
return v_res_1926_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg(lean_object* v_inst_1927_, lean_object* v_inst_1928_, lean_object* v_inst_1929_, lean_object* v_inst_1930_, lean_object* v_inst_1931_, lean_object* v_n_1932_){
_start:
{
lean_object* v___x_1933_; uint8_t v___y_1935_; uint8_t v___x_1950_; 
v___x_1933_ = l_Lean_KVMap_instValueBool;
v___x_1950_ = l_Lean_isPrivateName(v_n_1932_);
if (v___x_1950_ == 0)
{
uint8_t v___x_1951_; 
v___x_1951_ = 1;
v___y_1935_ = v___x_1951_;
goto v___jp_1934_;
}
else
{
uint8_t v___x_1952_; 
v___x_1952_ = 0;
v___y_1935_ = v___x_1952_;
goto v___jp_1934_;
}
v___jp_1934_:
{
if (v___y_1935_ == 0)
{
lean_object* v_toApplicative_1936_; lean_object* v_toBind_1937_; lean_object* v_toPure_1938_; lean_object* v_getEnv_1939_; uint8_t v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___f_1943_; lean_object* v___x_1944_; 
v_toApplicative_1936_ = lean_ctor_get(v_inst_1929_, 0);
v_toBind_1937_ = lean_ctor_get(v_inst_1929_, 1);
lean_inc_n(v_toBind_1937_, 2);
v_toPure_1938_ = lean_ctor_get(v_toApplicative_1936_, 1);
lean_inc(v_toPure_1938_);
v_getEnv_1939_ = lean_ctor_get(v_inst_1930_, 0);
lean_inc(v_getEnv_1939_);
v___x_1940_ = 1;
v___x_1941_ = lean_box(v___x_1940_);
v___x_1942_ = lean_box(v___y_1935_);
v___f_1943_ = lean_alloc_closure((void*)(l_Lean_isInaccessiblePrivateName___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_1943_, 0, v_n_1932_);
lean_closure_set(v___f_1943_, 1, v_toPure_1938_);
lean_closure_set(v___f_1943_, 2, v___x_1941_);
lean_closure_set(v___f_1943_, 3, v_inst_1929_);
lean_closure_set(v___f_1943_, 4, v_inst_1930_);
lean_closure_set(v___f_1943_, 5, v_inst_1931_);
lean_closure_set(v___f_1943_, 6, v_inst_1927_);
lean_closure_set(v___f_1943_, 7, v_inst_1928_);
lean_closure_set(v___f_1943_, 8, v_toBind_1937_);
lean_closure_set(v___f_1943_, 9, v___x_1942_);
lean_closure_set(v___f_1943_, 10, v___x_1933_);
v___x_1944_ = lean_apply_4(v_toBind_1937_, lean_box(0), lean_box(0), v_getEnv_1939_, v___f_1943_);
return v___x_1944_;
}
else
{
lean_object* v_toApplicative_1945_; lean_object* v_toPure_1946_; uint8_t v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; 
v_toApplicative_1945_ = lean_ctor_get(v_inst_1929_, 0);
lean_inc_ref(v_toApplicative_1945_);
lean_dec(v_n_1932_);
lean_dec_ref(v_inst_1931_);
lean_dec_ref(v_inst_1930_);
lean_dec_ref(v_inst_1929_);
lean_dec(v_inst_1928_);
lean_dec_ref(v_inst_1927_);
v_toPure_1946_ = lean_ctor_get(v_toApplicative_1945_, 1);
lean_inc(v_toPure_1946_);
lean_dec_ref(v_toApplicative_1945_);
v___x_1947_ = 0;
v___x_1948_ = lean_box(v___x_1947_);
v___x_1949_ = lean_apply_2(v_toPure_1946_, lean_box(0), v___x_1948_);
return v___x_1949_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName(lean_object* v_m_1953_, lean_object* v_inst_1954_, lean_object* v_inst_1955_, lean_object* v_inst_1956_, lean_object* v_inst_1957_, lean_object* v_inst_1958_, lean_object* v_n_1959_){
_start:
{
lean_object* v___x_1960_; 
v___x_1960_ = l_Lean_isInaccessiblePrivateName___redArg(v_inst_1954_, v_inst_1955_, v_inst_1956_, v_inst_1957_, v_inst_1958_, v_n_1959_);
return v___x_1960_;
}
}
LEAN_EXPORT uint8_t l_Lean_resolveGlobalName___redArg___lam__0(lean_object* v_x_1961_){
_start:
{
lean_object* v_fst_1962_; uint8_t v___x_1963_; 
v_fst_1962_ = lean_ctor_get(v_x_1961_, 0);
v___x_1963_ = l_Lean_isPrivateName(v_fst_1962_);
return v___x_1963_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__0___boxed(lean_object* v_x_1964_){
_start:
{
uint8_t v_res_1965_; lean_object* v_r_1966_; 
v_res_1965_ = l_Lean_resolveGlobalName___redArg___lam__0(v_x_1964_);
lean_dec_ref(v_x_1964_);
v_r_1966_ = lean_box(v_res_1965_);
return v_r_1966_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__1(lean_object* v_toPure_1967_, lean_object* v_res_1968_, lean_object* v_____r_1969_){
_start:
{
lean_object* v___x_1970_; 
v___x_1970_ = lean_apply_2(v_toPure_1967_, lean_box(0), v_res_1968_);
return v___x_1970_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__2(uint8_t v_enableLog_1971_, lean_object* v_toPure_1972_, lean_object* v_res_1973_, lean_object* v___f_1974_, lean_object* v_inst_1975_, lean_object* v_inst_1976_, lean_object* v_inst_1977_, lean_object* v_inst_1978_, lean_object* v_inst_1979_, lean_object* v_toBind_1980_, lean_object* v___f_1981_, lean_object* v_____do__lift_1982_){
_start:
{
if (v_enableLog_1971_ == 0)
{
lean_object* v___x_1983_; 
lean_dec(v___f_1981_);
lean_dec(v_toBind_1980_);
lean_dec(v_inst_1979_);
lean_dec_ref(v_inst_1978_);
lean_dec_ref(v_inst_1977_);
lean_dec_ref(v_inst_1976_);
lean_dec_ref(v_inst_1975_);
lean_dec_ref(v___f_1974_);
v___x_1983_ = lean_apply_2(v_toPure_1972_, lean_box(0), v_res_1973_);
return v___x_1983_;
}
else
{
uint8_t v_isExporting_1984_; 
v_isExporting_1984_ = lean_ctor_get_uint8(v_____do__lift_1982_, sizeof(void*)*13);
if (v_isExporting_1984_ == 0)
{
lean_object* v___x_1985_; 
lean_dec(v___f_1981_);
lean_dec(v_toBind_1980_);
lean_dec(v_inst_1979_);
lean_dec_ref(v_inst_1978_);
lean_dec_ref(v_inst_1977_);
lean_dec_ref(v_inst_1976_);
lean_dec_ref(v_inst_1975_);
lean_dec_ref(v___f_1974_);
v___x_1985_ = lean_apply_2(v_toPure_1972_, lean_box(0), v_res_1973_);
return v___x_1985_;
}
else
{
lean_object* v___x_1986_; 
lean_inc(v_res_1973_);
v___x_1986_ = l_List_find_x3f___redArg(v___f_1974_, v_res_1973_);
if (lean_obj_tag(v___x_1986_) == 1)
{
lean_object* v_val_1987_; lean_object* v_fst_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; 
lean_dec(v_res_1973_);
lean_dec(v_toPure_1972_);
v_val_1987_ = lean_ctor_get(v___x_1986_, 0);
lean_inc(v_val_1987_);
lean_dec_ref_known(v___x_1986_, 1);
v_fst_1988_ = lean_ctor_get(v_val_1987_, 0);
lean_inc(v_fst_1988_);
lean_dec(v_val_1987_);
v___x_1989_ = l_Lean_checkPrivateInPublic___redArg(v_inst_1975_, v_inst_1976_, v_inst_1977_, v_inst_1978_, v_inst_1979_, v_fst_1988_);
v___x_1990_ = lean_apply_4(v_toBind_1980_, lean_box(0), lean_box(0), v___x_1989_, v___f_1981_);
return v___x_1990_;
}
else
{
lean_object* v___x_1991_; 
lean_dec(v___x_1986_);
lean_dec(v___f_1981_);
lean_dec(v_toBind_1980_);
lean_dec(v_inst_1979_);
lean_dec_ref(v_inst_1978_);
lean_dec_ref(v_inst_1977_);
lean_dec_ref(v_inst_1976_);
lean_dec_ref(v_inst_1975_);
v___x_1991_ = lean_apply_2(v_toPure_1972_, lean_box(0), v_res_1973_);
return v___x_1991_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__2___boxed(lean_object* v_enableLog_1992_, lean_object* v_toPure_1993_, lean_object* v_res_1994_, lean_object* v___f_1995_, lean_object* v_inst_1996_, lean_object* v_inst_1997_, lean_object* v_inst_1998_, lean_object* v_inst_1999_, lean_object* v_inst_2000_, lean_object* v_toBind_2001_, lean_object* v___f_2002_, lean_object* v_____do__lift_2003_){
_start:
{
uint8_t v_enableLog_boxed_2004_; lean_object* v_res_2005_; 
v_enableLog_boxed_2004_ = lean_unbox(v_enableLog_1992_);
v_res_2005_ = l_Lean_resolveGlobalName___redArg___lam__2(v_enableLog_boxed_2004_, v_toPure_1993_, v_res_1994_, v___f_1995_, v_inst_1996_, v_inst_1997_, v_inst_1998_, v_inst_1999_, v_inst_2000_, v_toBind_2001_, v___f_2002_, v_____do__lift_2003_);
lean_dec_ref(v_____do__lift_2003_);
return v_res_2005_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__3(lean_object* v_____do__lift_2006_, lean_object* v_____do__lift_2007_, lean_object* v_____do__lift_2008_, lean_object* v_id_2009_, lean_object* v_toPure_2010_, uint8_t v_enableLog_2011_, lean_object* v___f_2012_, lean_object* v_inst_2013_, lean_object* v_inst_2014_, lean_object* v_inst_2015_, lean_object* v_inst_2016_, lean_object* v_inst_2017_, lean_object* v_toBind_2018_, lean_object* v_getEnv_2019_, lean_object* v_____do__lift_2020_){
_start:
{
lean_object* v_res_2021_; lean_object* v___f_2022_; lean_object* v___x_2023_; lean_object* v___f_2024_; lean_object* v___x_2025_; 
v_res_2021_ = l_Lean_ResolveName_resolveGlobalName(v_____do__lift_2006_, v_____do__lift_2007_, v_____do__lift_2008_, v_____do__lift_2020_, v_id_2009_);
lean_inc(v_res_2021_);
lean_inc(v_toPure_2010_);
v___f_2022_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2022_, 0, v_toPure_2010_);
lean_closure_set(v___f_2022_, 1, v_res_2021_);
v___x_2023_ = lean_box(v_enableLog_2011_);
lean_inc(v_toBind_2018_);
v___f_2024_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_2024_, 0, v___x_2023_);
lean_closure_set(v___f_2024_, 1, v_toPure_2010_);
lean_closure_set(v___f_2024_, 2, v_res_2021_);
lean_closure_set(v___f_2024_, 3, v___f_2012_);
lean_closure_set(v___f_2024_, 4, v_inst_2013_);
lean_closure_set(v___f_2024_, 5, v_inst_2014_);
lean_closure_set(v___f_2024_, 6, v_inst_2015_);
lean_closure_set(v___f_2024_, 7, v_inst_2016_);
lean_closure_set(v___f_2024_, 8, v_inst_2017_);
lean_closure_set(v___f_2024_, 9, v_toBind_2018_);
lean_closure_set(v___f_2024_, 10, v___f_2022_);
v___x_2025_ = lean_apply_4(v_toBind_2018_, lean_box(0), lean_box(0), v_getEnv_2019_, v___f_2024_);
return v___x_2025_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__3___boxed(lean_object* v_____do__lift_2026_, lean_object* v_____do__lift_2027_, lean_object* v_____do__lift_2028_, lean_object* v_id_2029_, lean_object* v_toPure_2030_, lean_object* v_enableLog_2031_, lean_object* v___f_2032_, lean_object* v_inst_2033_, lean_object* v_inst_2034_, lean_object* v_inst_2035_, lean_object* v_inst_2036_, lean_object* v_inst_2037_, lean_object* v_toBind_2038_, lean_object* v_getEnv_2039_, lean_object* v_____do__lift_2040_){
_start:
{
uint8_t v_enableLog_boxed_2041_; lean_object* v_res_2042_; 
v_enableLog_boxed_2041_ = lean_unbox(v_enableLog_2031_);
v_res_2042_ = l_Lean_resolveGlobalName___redArg___lam__3(v_____do__lift_2026_, v_____do__lift_2027_, v_____do__lift_2028_, v_id_2029_, v_toPure_2030_, v_enableLog_boxed_2041_, v___f_2032_, v_inst_2033_, v_inst_2034_, v_inst_2035_, v_inst_2036_, v_inst_2037_, v_toBind_2038_, v_getEnv_2039_, v_____do__lift_2040_);
lean_dec_ref(v_____do__lift_2027_);
lean_dec_ref(v_____do__lift_2026_);
return v_res_2042_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__4(lean_object* v_____do__lift_2043_, lean_object* v_____do__lift_2044_, lean_object* v_id_2045_, lean_object* v_toPure_2046_, uint8_t v_enableLog_2047_, lean_object* v___f_2048_, lean_object* v_inst_2049_, lean_object* v_inst_2050_, lean_object* v_inst_2051_, lean_object* v_inst_2052_, lean_object* v_inst_2053_, lean_object* v_toBind_2054_, lean_object* v_getEnv_2055_, lean_object* v_getOpenDecls_2056_, lean_object* v_____do__lift_2057_){
_start:
{
lean_object* v___x_2058_; lean_object* v___f_2059_; lean_object* v___x_2060_; 
v___x_2058_ = lean_box(v_enableLog_2047_);
lean_inc(v_toBind_2054_);
v___f_2059_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__3___boxed), 15, 14);
lean_closure_set(v___f_2059_, 0, v_____do__lift_2043_);
lean_closure_set(v___f_2059_, 1, v_____do__lift_2044_);
lean_closure_set(v___f_2059_, 2, v_____do__lift_2057_);
lean_closure_set(v___f_2059_, 3, v_id_2045_);
lean_closure_set(v___f_2059_, 4, v_toPure_2046_);
lean_closure_set(v___f_2059_, 5, v___x_2058_);
lean_closure_set(v___f_2059_, 6, v___f_2048_);
lean_closure_set(v___f_2059_, 7, v_inst_2049_);
lean_closure_set(v___f_2059_, 8, v_inst_2050_);
lean_closure_set(v___f_2059_, 9, v_inst_2051_);
lean_closure_set(v___f_2059_, 10, v_inst_2052_);
lean_closure_set(v___f_2059_, 11, v_inst_2053_);
lean_closure_set(v___f_2059_, 12, v_toBind_2054_);
lean_closure_set(v___f_2059_, 13, v_getEnv_2055_);
v___x_2060_ = lean_apply_4(v_toBind_2054_, lean_box(0), lean_box(0), v_getOpenDecls_2056_, v___f_2059_);
return v___x_2060_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__4___boxed(lean_object* v_____do__lift_2061_, lean_object* v_____do__lift_2062_, lean_object* v_id_2063_, lean_object* v_toPure_2064_, lean_object* v_enableLog_2065_, lean_object* v___f_2066_, lean_object* v_inst_2067_, lean_object* v_inst_2068_, lean_object* v_inst_2069_, lean_object* v_inst_2070_, lean_object* v_inst_2071_, lean_object* v_toBind_2072_, lean_object* v_getEnv_2073_, lean_object* v_getOpenDecls_2074_, lean_object* v_____do__lift_2075_){
_start:
{
uint8_t v_enableLog_boxed_2076_; lean_object* v_res_2077_; 
v_enableLog_boxed_2076_ = lean_unbox(v_enableLog_2065_);
v_res_2077_ = l_Lean_resolveGlobalName___redArg___lam__4(v_____do__lift_2061_, v_____do__lift_2062_, v_id_2063_, v_toPure_2064_, v_enableLog_boxed_2076_, v___f_2066_, v_inst_2067_, v_inst_2068_, v_inst_2069_, v_inst_2070_, v_inst_2071_, v_toBind_2072_, v_getEnv_2073_, v_getOpenDecls_2074_, v_____do__lift_2075_);
return v_res_2077_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__5(lean_object* v_inst_2078_, lean_object* v_____do__lift_2079_, lean_object* v_id_2080_, lean_object* v_toPure_2081_, uint8_t v_enableLog_2082_, lean_object* v___f_2083_, lean_object* v_inst_2084_, lean_object* v_inst_2085_, lean_object* v_inst_2086_, lean_object* v_inst_2087_, lean_object* v_inst_2088_, lean_object* v_toBind_2089_, lean_object* v_getEnv_2090_, lean_object* v_____do__lift_2091_){
_start:
{
lean_object* v_getCurrNamespace_2092_; lean_object* v_getOpenDecls_2093_; lean_object* v___x_2094_; lean_object* v___f_2095_; lean_object* v___x_2096_; 
v_getCurrNamespace_2092_ = lean_ctor_get(v_inst_2078_, 0);
lean_inc(v_getCurrNamespace_2092_);
v_getOpenDecls_2093_ = lean_ctor_get(v_inst_2078_, 1);
lean_inc(v_getOpenDecls_2093_);
lean_dec_ref(v_inst_2078_);
v___x_2094_ = lean_box(v_enableLog_2082_);
lean_inc(v_toBind_2089_);
v___f_2095_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__4___boxed), 15, 14);
lean_closure_set(v___f_2095_, 0, v_____do__lift_2079_);
lean_closure_set(v___f_2095_, 1, v_____do__lift_2091_);
lean_closure_set(v___f_2095_, 2, v_id_2080_);
lean_closure_set(v___f_2095_, 3, v_toPure_2081_);
lean_closure_set(v___f_2095_, 4, v___x_2094_);
lean_closure_set(v___f_2095_, 5, v___f_2083_);
lean_closure_set(v___f_2095_, 6, v_inst_2084_);
lean_closure_set(v___f_2095_, 7, v_inst_2085_);
lean_closure_set(v___f_2095_, 8, v_inst_2086_);
lean_closure_set(v___f_2095_, 9, v_inst_2087_);
lean_closure_set(v___f_2095_, 10, v_inst_2088_);
lean_closure_set(v___f_2095_, 11, v_toBind_2089_);
lean_closure_set(v___f_2095_, 12, v_getEnv_2090_);
lean_closure_set(v___f_2095_, 13, v_getOpenDecls_2093_);
v___x_2096_ = lean_apply_4(v_toBind_2089_, lean_box(0), lean_box(0), v_getCurrNamespace_2092_, v___f_2095_);
return v___x_2096_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__5___boxed(lean_object* v_inst_2097_, lean_object* v_____do__lift_2098_, lean_object* v_id_2099_, lean_object* v_toPure_2100_, lean_object* v_enableLog_2101_, lean_object* v___f_2102_, lean_object* v_inst_2103_, lean_object* v_inst_2104_, lean_object* v_inst_2105_, lean_object* v_inst_2106_, lean_object* v_inst_2107_, lean_object* v_toBind_2108_, lean_object* v_getEnv_2109_, lean_object* v_____do__lift_2110_){
_start:
{
uint8_t v_enableLog_boxed_2111_; lean_object* v_res_2112_; 
v_enableLog_boxed_2111_ = lean_unbox(v_enableLog_2101_);
v_res_2112_ = l_Lean_resolveGlobalName___redArg___lam__5(v_inst_2097_, v_____do__lift_2098_, v_id_2099_, v_toPure_2100_, v_enableLog_boxed_2111_, v___f_2102_, v_inst_2103_, v_inst_2104_, v_inst_2105_, v_inst_2106_, v_inst_2107_, v_toBind_2108_, v_getEnv_2109_, v_____do__lift_2110_);
return v_res_2112_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__6(lean_object* v_inst_2113_, lean_object* v_inst_2114_, lean_object* v_id_2115_, lean_object* v_toPure_2116_, uint8_t v_enableLog_2117_, lean_object* v___f_2118_, lean_object* v_inst_2119_, lean_object* v_inst_2120_, lean_object* v_inst_2121_, lean_object* v_inst_2122_, lean_object* v_toBind_2123_, lean_object* v_getEnv_2124_, lean_object* v_____do__lift_2125_){
_start:
{
lean_object* v_getOptions_2126_; lean_object* v___x_2127_; lean_object* v___f_2128_; lean_object* v___x_2129_; 
v_getOptions_2126_ = lean_ctor_get(v_inst_2113_, 0);
lean_inc(v_getOptions_2126_);
v___x_2127_ = lean_box(v_enableLog_2117_);
lean_inc(v_toBind_2123_);
v___f_2128_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__5___boxed), 14, 13);
lean_closure_set(v___f_2128_, 0, v_inst_2114_);
lean_closure_set(v___f_2128_, 1, v_____do__lift_2125_);
lean_closure_set(v___f_2128_, 2, v_id_2115_);
lean_closure_set(v___f_2128_, 3, v_toPure_2116_);
lean_closure_set(v___f_2128_, 4, v___x_2127_);
lean_closure_set(v___f_2128_, 5, v___f_2118_);
lean_closure_set(v___f_2128_, 6, v_inst_2119_);
lean_closure_set(v___f_2128_, 7, v_inst_2120_);
lean_closure_set(v___f_2128_, 8, v_inst_2113_);
lean_closure_set(v___f_2128_, 9, v_inst_2121_);
lean_closure_set(v___f_2128_, 10, v_inst_2122_);
lean_closure_set(v___f_2128_, 11, v_toBind_2123_);
lean_closure_set(v___f_2128_, 12, v_getEnv_2124_);
v___x_2129_ = lean_apply_4(v_toBind_2123_, lean_box(0), lean_box(0), v_getOptions_2126_, v___f_2128_);
return v___x_2129_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__6___boxed(lean_object* v_inst_2130_, lean_object* v_inst_2131_, lean_object* v_id_2132_, lean_object* v_toPure_2133_, lean_object* v_enableLog_2134_, lean_object* v___f_2135_, lean_object* v_inst_2136_, lean_object* v_inst_2137_, lean_object* v_inst_2138_, lean_object* v_inst_2139_, lean_object* v_toBind_2140_, lean_object* v_getEnv_2141_, lean_object* v_____do__lift_2142_){
_start:
{
uint8_t v_enableLog_boxed_2143_; lean_object* v_res_2144_; 
v_enableLog_boxed_2143_ = lean_unbox(v_enableLog_2134_);
v_res_2144_ = l_Lean_resolveGlobalName___redArg___lam__6(v_inst_2130_, v_inst_2131_, v_id_2132_, v_toPure_2133_, v_enableLog_boxed_2143_, v___f_2135_, v_inst_2136_, v_inst_2137_, v_inst_2138_, v_inst_2139_, v_toBind_2140_, v_getEnv_2141_, v_____do__lift_2142_);
return v_res_2144_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg(lean_object* v_inst_2146_, lean_object* v_inst_2147_, lean_object* v_inst_2148_, lean_object* v_inst_2149_, lean_object* v_inst_2150_, lean_object* v_inst_2151_, lean_object* v_id_2152_, uint8_t v_enableLog_2153_){
_start:
{
lean_object* v_toApplicative_2154_; lean_object* v_toBind_2155_; lean_object* v_getEnv_2156_; lean_object* v_toPure_2157_; lean_object* v___f_2158_; lean_object* v___x_2159_; lean_object* v___f_2160_; lean_object* v___x_2161_; 
v_toApplicative_2154_ = lean_ctor_get(v_inst_2146_, 0);
v_toBind_2155_ = lean_ctor_get(v_inst_2146_, 1);
lean_inc_n(v_toBind_2155_, 2);
v_getEnv_2156_ = lean_ctor_get(v_inst_2148_, 0);
lean_inc_n(v_getEnv_2156_, 2);
v_toPure_2157_ = lean_ctor_get(v_toApplicative_2154_, 1);
lean_inc(v_toPure_2157_);
v___f_2158_ = ((lean_object*)(l_Lean_resolveGlobalName___redArg___closed__0));
v___x_2159_ = lean_box(v_enableLog_2153_);
v___f_2160_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__6___boxed), 13, 12);
lean_closure_set(v___f_2160_, 0, v_inst_2149_);
lean_closure_set(v___f_2160_, 1, v_inst_2147_);
lean_closure_set(v___f_2160_, 2, v_id_2152_);
lean_closure_set(v___f_2160_, 3, v_toPure_2157_);
lean_closure_set(v___f_2160_, 4, v___x_2159_);
lean_closure_set(v___f_2160_, 5, v___f_2158_);
lean_closure_set(v___f_2160_, 6, v_inst_2146_);
lean_closure_set(v___f_2160_, 7, v_inst_2148_);
lean_closure_set(v___f_2160_, 8, v_inst_2150_);
lean_closure_set(v___f_2160_, 9, v_inst_2151_);
lean_closure_set(v___f_2160_, 10, v_toBind_2155_);
lean_closure_set(v___f_2160_, 11, v_getEnv_2156_);
v___x_2161_ = lean_apply_4(v_toBind_2155_, lean_box(0), lean_box(0), v_getEnv_2156_, v___f_2160_);
return v___x_2161_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___boxed(lean_object* v_inst_2162_, lean_object* v_inst_2163_, lean_object* v_inst_2164_, lean_object* v_inst_2165_, lean_object* v_inst_2166_, lean_object* v_inst_2167_, lean_object* v_id_2168_, lean_object* v_enableLog_2169_){
_start:
{
uint8_t v_enableLog_boxed_2170_; lean_object* v_res_2171_; 
v_enableLog_boxed_2170_ = lean_unbox(v_enableLog_2169_);
v_res_2171_ = l_Lean_resolveGlobalName___redArg(v_inst_2162_, v_inst_2163_, v_inst_2164_, v_inst_2165_, v_inst_2166_, v_inst_2167_, v_id_2168_, v_enableLog_boxed_2170_);
return v_res_2171_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName(lean_object* v_m_2172_, lean_object* v_inst_2173_, lean_object* v_inst_2174_, lean_object* v_inst_2175_, lean_object* v_inst_2176_, lean_object* v_inst_2177_, lean_object* v_inst_2178_, lean_object* v_id_2179_, uint8_t v_enableLog_2180_){
_start:
{
lean_object* v___x_2181_; 
v___x_2181_ = l_Lean_resolveGlobalName___redArg(v_inst_2173_, v_inst_2174_, v_inst_2175_, v_inst_2176_, v_inst_2177_, v_inst_2178_, v_id_2179_, v_enableLog_2180_);
return v___x_2181_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___boxed(lean_object* v_m_2182_, lean_object* v_inst_2183_, lean_object* v_inst_2184_, lean_object* v_inst_2185_, lean_object* v_inst_2186_, lean_object* v_inst_2187_, lean_object* v_inst_2188_, lean_object* v_id_2189_, lean_object* v_enableLog_2190_){
_start:
{
uint8_t v_enableLog_boxed_2191_; lean_object* v_res_2192_; 
v_enableLog_boxed_2191_ = lean_unbox(v_enableLog_2190_);
v_res_2192_ = l_Lean_resolveGlobalName(v_m_2182_, v_inst_2183_, v_inst_2184_, v_inst_2185_, v_inst_2186_, v_inst_2187_, v_inst_2188_, v_id_2189_, v_enableLog_boxed_2191_);
return v_res_2192_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__0(lean_object* v_toPure_2193_, lean_object* v_nss_2194_, lean_object* v_____r_2195_){
_start:
{
lean_object* v___x_2196_; 
v___x_2196_ = lean_apply_2(v_toPure_2193_, lean_box(0), v_nss_2194_);
return v___x_2196_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1(lean_object* v_____do__lift_2199_, lean_object* v_____do__lift_2200_, lean_object* v_id_2201_, uint8_t v_allowEmpty_2202_, lean_object* v_toPure_2203_, lean_object* v_inst_2204_, lean_object* v_inst_2205_, lean_object* v_toBind_2206_, lean_object* v_____do__lift_2207_){
_start:
{
lean_object* v_nss_2208_; 
lean_inc(v_id_2201_);
v_nss_2208_ = l_Lean_ResolveName_resolveNamespace(v_____do__lift_2199_, v_____do__lift_2200_, v_____do__lift_2207_, v_id_2201_);
if (v_allowEmpty_2202_ == 0)
{
uint8_t v___x_2209_; 
v___x_2209_ = l_List_isEmpty___redArg(v_nss_2208_);
if (v___x_2209_ == 0)
{
lean_object* v___x_2210_; 
lean_dec(v_toBind_2206_);
lean_dec_ref(v_inst_2205_);
lean_dec_ref(v_inst_2204_);
lean_dec(v_id_2201_);
v___x_2210_ = lean_apply_2(v_toPure_2203_, lean_box(0), v_nss_2208_);
return v___x_2210_;
}
else
{
lean_object* v___f_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; 
v___f_2211_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2211_, 0, v_toPure_2203_);
lean_closure_set(v___f_2211_, 1, v_nss_2208_);
v___x_2212_ = ((lean_object*)(l_Lean_resolveNamespaceCore___redArg___lam__1___closed__0));
v___x_2213_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_id_2201_, v___x_2209_);
v___x_2214_ = lean_string_append(v___x_2212_, v___x_2213_);
lean_dec_ref(v___x_2213_);
v___x_2215_ = ((lean_object*)(l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1));
v___x_2216_ = lean_string_append(v___x_2214_, v___x_2215_);
v___x_2217_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
v___x_2218_ = l_Lean_MessageData_ofFormat(v___x_2217_);
v___x_2219_ = l_Lean_throwError___redArg(v_inst_2204_, v_inst_2205_, v___x_2218_);
v___x_2220_ = lean_apply_4(v_toBind_2206_, lean_box(0), lean_box(0), v___x_2219_, v___f_2211_);
return v___x_2220_;
}
}
else
{
lean_object* v___x_2221_; 
lean_dec(v_toBind_2206_);
lean_dec_ref(v_inst_2205_);
lean_dec_ref(v_inst_2204_);
lean_dec(v_id_2201_);
v___x_2221_ = lean_apply_2(v_toPure_2203_, lean_box(0), v_nss_2208_);
return v___x_2221_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1___boxed(lean_object* v_____do__lift_2222_, lean_object* v_____do__lift_2223_, lean_object* v_id_2224_, lean_object* v_allowEmpty_2225_, lean_object* v_toPure_2226_, lean_object* v_inst_2227_, lean_object* v_inst_2228_, lean_object* v_toBind_2229_, lean_object* v_____do__lift_2230_){
_start:
{
uint8_t v_allowEmpty_boxed_2231_; lean_object* v_res_2232_; 
v_allowEmpty_boxed_2231_ = lean_unbox(v_allowEmpty_2225_);
v_res_2232_ = l_Lean_resolveNamespaceCore___redArg___lam__1(v_____do__lift_2222_, v_____do__lift_2223_, v_id_2224_, v_allowEmpty_boxed_2231_, v_toPure_2226_, v_inst_2227_, v_inst_2228_, v_toBind_2229_, v_____do__lift_2230_);
lean_dec_ref(v_____do__lift_2222_);
return v_res_2232_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__2(lean_object* v_____do__lift_2233_, lean_object* v_id_2234_, uint8_t v_allowEmpty_2235_, lean_object* v_toPure_2236_, lean_object* v_inst_2237_, lean_object* v_inst_2238_, lean_object* v_toBind_2239_, lean_object* v_getOpenDecls_2240_, lean_object* v_____do__lift_2241_){
_start:
{
lean_object* v___x_2242_; lean_object* v___f_2243_; lean_object* v___x_2244_; 
v___x_2242_ = lean_box(v_allowEmpty_2235_);
lean_inc(v_toBind_2239_);
v___f_2243_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_2243_, 0, v_____do__lift_2233_);
lean_closure_set(v___f_2243_, 1, v_____do__lift_2241_);
lean_closure_set(v___f_2243_, 2, v_id_2234_);
lean_closure_set(v___f_2243_, 3, v___x_2242_);
lean_closure_set(v___f_2243_, 4, v_toPure_2236_);
lean_closure_set(v___f_2243_, 5, v_inst_2237_);
lean_closure_set(v___f_2243_, 6, v_inst_2238_);
lean_closure_set(v___f_2243_, 7, v_toBind_2239_);
v___x_2244_ = lean_apply_4(v_toBind_2239_, lean_box(0), lean_box(0), v_getOpenDecls_2240_, v___f_2243_);
return v___x_2244_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__2___boxed(lean_object* v_____do__lift_2245_, lean_object* v_id_2246_, lean_object* v_allowEmpty_2247_, lean_object* v_toPure_2248_, lean_object* v_inst_2249_, lean_object* v_inst_2250_, lean_object* v_toBind_2251_, lean_object* v_getOpenDecls_2252_, lean_object* v_____do__lift_2253_){
_start:
{
uint8_t v_allowEmpty_boxed_2254_; lean_object* v_res_2255_; 
v_allowEmpty_boxed_2254_ = lean_unbox(v_allowEmpty_2247_);
v_res_2255_ = l_Lean_resolveNamespaceCore___redArg___lam__2(v_____do__lift_2245_, v_id_2246_, v_allowEmpty_boxed_2254_, v_toPure_2248_, v_inst_2249_, v_inst_2250_, v_toBind_2251_, v_getOpenDecls_2252_, v_____do__lift_2253_);
return v_res_2255_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__3(lean_object* v_inst_2256_, lean_object* v_id_2257_, uint8_t v_allowEmpty_2258_, lean_object* v_toPure_2259_, lean_object* v_inst_2260_, lean_object* v_inst_2261_, lean_object* v_toBind_2262_, lean_object* v_____do__lift_2263_){
_start:
{
lean_object* v_getCurrNamespace_2264_; lean_object* v_getOpenDecls_2265_; lean_object* v___x_2266_; lean_object* v___f_2267_; lean_object* v___x_2268_; 
v_getCurrNamespace_2264_ = lean_ctor_get(v_inst_2256_, 0);
lean_inc(v_getCurrNamespace_2264_);
v_getOpenDecls_2265_ = lean_ctor_get(v_inst_2256_, 1);
lean_inc(v_getOpenDecls_2265_);
lean_dec_ref(v_inst_2256_);
v___x_2266_ = lean_box(v_allowEmpty_2258_);
lean_inc(v_toBind_2262_);
v___f_2267_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__2___boxed), 9, 8);
lean_closure_set(v___f_2267_, 0, v_____do__lift_2263_);
lean_closure_set(v___f_2267_, 1, v_id_2257_);
lean_closure_set(v___f_2267_, 2, v___x_2266_);
lean_closure_set(v___f_2267_, 3, v_toPure_2259_);
lean_closure_set(v___f_2267_, 4, v_inst_2260_);
lean_closure_set(v___f_2267_, 5, v_inst_2261_);
lean_closure_set(v___f_2267_, 6, v_toBind_2262_);
lean_closure_set(v___f_2267_, 7, v_getOpenDecls_2265_);
v___x_2268_ = lean_apply_4(v_toBind_2262_, lean_box(0), lean_box(0), v_getCurrNamespace_2264_, v___f_2267_);
return v___x_2268_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__3___boxed(lean_object* v_inst_2269_, lean_object* v_id_2270_, lean_object* v_allowEmpty_2271_, lean_object* v_toPure_2272_, lean_object* v_inst_2273_, lean_object* v_inst_2274_, lean_object* v_toBind_2275_, lean_object* v_____do__lift_2276_){
_start:
{
uint8_t v_allowEmpty_boxed_2277_; lean_object* v_res_2278_; 
v_allowEmpty_boxed_2277_ = lean_unbox(v_allowEmpty_2271_);
v_res_2278_ = l_Lean_resolveNamespaceCore___redArg___lam__3(v_inst_2269_, v_id_2270_, v_allowEmpty_boxed_2277_, v_toPure_2272_, v_inst_2273_, v_inst_2274_, v_toBind_2275_, v_____do__lift_2276_);
return v_res_2278_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg(lean_object* v_inst_2279_, lean_object* v_inst_2280_, lean_object* v_inst_2281_, lean_object* v_inst_2282_, lean_object* v_id_2283_, uint8_t v_allowEmpty_2284_){
_start:
{
lean_object* v_toApplicative_2285_; lean_object* v_toBind_2286_; lean_object* v_getEnv_2287_; lean_object* v_toPure_2288_; lean_object* v___x_2289_; lean_object* v___f_2290_; lean_object* v___x_2291_; 
v_toApplicative_2285_ = lean_ctor_get(v_inst_2279_, 0);
v_toBind_2286_ = lean_ctor_get(v_inst_2279_, 1);
lean_inc_n(v_toBind_2286_, 2);
v_getEnv_2287_ = lean_ctor_get(v_inst_2281_, 0);
lean_inc(v_getEnv_2287_);
lean_dec_ref(v_inst_2281_);
v_toPure_2288_ = lean_ctor_get(v_toApplicative_2285_, 1);
lean_inc(v_toPure_2288_);
v___x_2289_ = lean_box(v_allowEmpty_2284_);
v___f_2290_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_2290_, 0, v_inst_2280_);
lean_closure_set(v___f_2290_, 1, v_id_2283_);
lean_closure_set(v___f_2290_, 2, v___x_2289_);
lean_closure_set(v___f_2290_, 3, v_toPure_2288_);
lean_closure_set(v___f_2290_, 4, v_inst_2279_);
lean_closure_set(v___f_2290_, 5, v_inst_2282_);
lean_closure_set(v___f_2290_, 6, v_toBind_2286_);
v___x_2291_ = lean_apply_4(v_toBind_2286_, lean_box(0), lean_box(0), v_getEnv_2287_, v___f_2290_);
return v___x_2291_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___boxed(lean_object* v_inst_2292_, lean_object* v_inst_2293_, lean_object* v_inst_2294_, lean_object* v_inst_2295_, lean_object* v_id_2296_, lean_object* v_allowEmpty_2297_){
_start:
{
uint8_t v_allowEmpty_boxed_2298_; lean_object* v_res_2299_; 
v_allowEmpty_boxed_2298_ = lean_unbox(v_allowEmpty_2297_);
v_res_2299_ = l_Lean_resolveNamespaceCore___redArg(v_inst_2292_, v_inst_2293_, v_inst_2294_, v_inst_2295_, v_id_2296_, v_allowEmpty_boxed_2298_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore(lean_object* v_m_2300_, lean_object* v_inst_2301_, lean_object* v_inst_2302_, lean_object* v_inst_2303_, lean_object* v_inst_2304_, lean_object* v_id_2305_, uint8_t v_allowEmpty_2306_){
_start:
{
lean_object* v___x_2307_; 
v___x_2307_ = l_Lean_resolveNamespaceCore___redArg(v_inst_2301_, v_inst_2302_, v_inst_2303_, v_inst_2304_, v_id_2305_, v_allowEmpty_2306_);
return v___x_2307_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___boxed(lean_object* v_m_2308_, lean_object* v_inst_2309_, lean_object* v_inst_2310_, lean_object* v_inst_2311_, lean_object* v_inst_2312_, lean_object* v_id_2313_, lean_object* v_allowEmpty_2314_){
_start:
{
uint8_t v_allowEmpty_boxed_2315_; lean_object* v_res_2316_; 
v_allowEmpty_boxed_2315_ = lean_unbox(v_allowEmpty_2314_);
v_res_2316_ = l_Lean_resolveNamespaceCore(v_m_2308_, v_inst_2309_, v_inst_2310_, v_inst_2311_, v_inst_2312_, v_id_2313_, v_allowEmpty_boxed_2315_);
return v_res_2316_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__0(lean_object* v_x_2317_){
_start:
{
if (lean_obj_tag(v_x_2317_) == 0)
{
lean_object* v_ns_2318_; lean_object* v___x_2320_; uint8_t v_isShared_2321_; uint8_t v_isSharedCheck_2325_; 
v_ns_2318_ = lean_ctor_get(v_x_2317_, 0);
v_isSharedCheck_2325_ = !lean_is_exclusive(v_x_2317_);
if (v_isSharedCheck_2325_ == 0)
{
v___x_2320_ = v_x_2317_;
v_isShared_2321_ = v_isSharedCheck_2325_;
goto v_resetjp_2319_;
}
else
{
lean_inc(v_ns_2318_);
lean_dec(v_x_2317_);
v___x_2320_ = lean_box(0);
v_isShared_2321_ = v_isSharedCheck_2325_;
goto v_resetjp_2319_;
}
v_resetjp_2319_:
{
lean_object* v___x_2323_; 
if (v_isShared_2321_ == 0)
{
lean_ctor_set_tag(v___x_2320_, 1);
v___x_2323_ = v___x_2320_;
goto v_reusejp_2322_;
}
else
{
lean_object* v_reuseFailAlloc_2324_; 
v_reuseFailAlloc_2324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2324_, 0, v_ns_2318_);
v___x_2323_ = v_reuseFailAlloc_2324_;
goto v_reusejp_2322_;
}
v_reusejp_2322_:
{
return v___x_2323_;
}
}
}
else
{
lean_object* v___x_2326_; 
lean_dec_ref(v_x_2317_);
v___x_2326_ = lean_box(0);
return v___x_2326_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__1(lean_object* v_x_2327_, lean_object* v_withRef_2328_, lean_object* v___x_2329_, lean_object* v_oldRef_2330_){
_start:
{
lean_object* v_ref_2331_; lean_object* v___x_2332_; 
v_ref_2331_ = l_Lean_replaceRef(v_x_2327_, v_oldRef_2330_);
v___x_2332_ = lean_apply_3(v_withRef_2328_, lean_box(0), v_ref_2331_, v___x_2329_);
return v___x_2332_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__1___boxed(lean_object* v_x_2333_, lean_object* v_withRef_2334_, lean_object* v___x_2335_, lean_object* v_oldRef_2336_){
_start:
{
lean_object* v_res_2337_; 
v_res_2337_ = l_Lean_resolveNamespace___redArg___lam__1(v_x_2333_, v_withRef_2334_, v___x_2335_, v_oldRef_2336_);
lean_dec(v_oldRef_2336_);
lean_dec(v_x_2333_);
return v_res_2337_;
}
}
static lean_object* _init_l_Lean_resolveNamespace___redArg___closed__4(void){
_start:
{
lean_object* v___x_2344_; lean_object* v___x_2345_; 
v___x_2344_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__3));
v___x_2345_ = l_Lean_MessageData_ofFormat(v___x_2344_);
return v___x_2345_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg(lean_object* v_inst_2346_, lean_object* v_inst_2347_, lean_object* v_inst_2348_, lean_object* v_inst_2349_, lean_object* v_x_2350_){
_start:
{
if (lean_obj_tag(v_x_2350_) == 3)
{
lean_object* v_toApplicative_2351_; lean_object* v_toBind_2352_; lean_object* v_toPure_2353_; lean_object* v_toMonadRef_2354_; lean_object* v_val_2355_; lean_object* v_preresolved_2356_; lean_object* v___f_2357_; lean_object* v___x_2358_; lean_object* v_pre_2359_; uint8_t v___x_2360_; 
v_toApplicative_2351_ = lean_ctor_get(v_inst_2346_, 0);
v_toBind_2352_ = lean_ctor_get(v_inst_2346_, 1);
lean_inc(v_toBind_2352_);
v_toPure_2353_ = lean_ctor_get(v_toApplicative_2351_, 1);
v_toMonadRef_2354_ = lean_ctor_get(v_inst_2349_, 1);
v_val_2355_ = lean_ctor_get(v_x_2350_, 2);
v_preresolved_2356_ = lean_ctor_get(v_x_2350_, 3);
v___f_2357_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__0));
v___x_2358_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__1));
lean_inc(v_preresolved_2356_);
v_pre_2359_ = l_List_filterMapTR_go___redArg(v___f_2357_, v_preresolved_2356_, v___x_2358_);
v___x_2360_ = l_List_isEmpty___redArg(v_pre_2359_);
if (v___x_2360_ == 0)
{
lean_object* v___x_2361_; 
lean_inc(v_toPure_2353_);
lean_dec(v_toBind_2352_);
lean_dec_ref_known(v_x_2350_, 4);
lean_dec_ref(v_inst_2349_);
lean_dec_ref(v_inst_2348_);
lean_dec_ref(v_inst_2347_);
lean_dec_ref(v_inst_2346_);
v___x_2361_ = lean_apply_2(v_toPure_2353_, lean_box(0), v_pre_2359_);
return v___x_2361_;
}
else
{
lean_object* v_getRef_2362_; lean_object* v_withRef_2363_; uint8_t v___x_2364_; lean_object* v___x_2365_; lean_object* v___f_2366_; lean_object* v___x_2367_; 
lean_dec(v_pre_2359_);
v_getRef_2362_ = lean_ctor_get(v_toMonadRef_2354_, 0);
lean_inc(v_getRef_2362_);
v_withRef_2363_ = lean_ctor_get(v_toMonadRef_2354_, 1);
lean_inc(v_withRef_2363_);
v___x_2364_ = 0;
lean_inc(v_val_2355_);
v___x_2365_ = l_Lean_resolveNamespaceCore___redArg(v_inst_2346_, v_inst_2347_, v_inst_2348_, v_inst_2349_, v_val_2355_, v___x_2364_);
v___f_2366_ = lean_alloc_closure((void*)(l_Lean_resolveNamespace___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2366_, 0, v_x_2350_);
lean_closure_set(v___f_2366_, 1, v_withRef_2363_);
lean_closure_set(v___f_2366_, 2, v___x_2365_);
v___x_2367_ = lean_apply_4(v_toBind_2352_, lean_box(0), lean_box(0), v_getRef_2362_, v___f_2366_);
return v___x_2367_;
}
}
else
{
lean_object* v___x_2368_; lean_object* v___x_2369_; 
lean_dec_ref(v_inst_2348_);
lean_dec_ref(v_inst_2347_);
v___x_2368_ = lean_obj_once(&l_Lean_resolveNamespace___redArg___closed__4, &l_Lean_resolveNamespace___redArg___closed__4_once, _init_l_Lean_resolveNamespace___redArg___closed__4);
v___x_2369_ = l_Lean_throwErrorAt___redArg(v_inst_2346_, v_inst_2349_, v_x_2350_, v___x_2368_);
return v___x_2369_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace(lean_object* v_m_2370_, lean_object* v_inst_2371_, lean_object* v_inst_2372_, lean_object* v_inst_2373_, lean_object* v_inst_2374_, lean_object* v_x_2375_){
_start:
{
lean_object* v___x_2376_; 
v___x_2376_ = l_Lean_resolveNamespace___redArg(v_inst_2371_, v_inst_2372_, v_inst_2373_, v_inst_2374_, v_x_2375_);
return v___x_2376_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0(lean_object* v_id_2379_, lean_object* v___f_2380_, lean_object* v_inst_2381_, lean_object* v_inst_2382_, lean_object* v_toPure_2383_, lean_object* v_____do__lift_2384_){
_start:
{
if (lean_obj_tag(v_____do__lift_2384_) == 1)
{
lean_object* v_tail_2400_; 
v_tail_2400_ = lean_ctor_get(v_____do__lift_2384_, 1);
if (lean_obj_tag(v_tail_2400_) == 0)
{
lean_object* v_head_2401_; lean_object* v___x_2402_; 
lean_dec_ref(v_inst_2382_);
lean_dec_ref(v_inst_2381_);
lean_dec_ref(v___f_2380_);
v_head_2401_ = lean_ctor_get(v_____do__lift_2384_, 0);
lean_inc(v_head_2401_);
lean_dec_ref_known(v_____do__lift_2384_, 2);
v___x_2402_ = lean_apply_2(v_toPure_2383_, lean_box(0), v_head_2401_);
return v___x_2402_;
}
else
{
lean_dec(v_toPure_2383_);
goto v___jp_2385_;
}
}
else
{
lean_dec(v_toPure_2383_);
goto v___jp_2385_;
}
v___jp_2385_:
{
lean_object* v___x_2386_; lean_object* v___x_2387_; uint8_t v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; 
v___x_2386_ = ((lean_object*)(l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__0));
v___x_2387_ = l_Lean_TSyntax_getId(v_id_2379_);
v___x_2388_ = 1;
v___x_2389_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2387_, v___x_2388_);
v___x_2390_ = lean_string_append(v___x_2386_, v___x_2389_);
lean_dec_ref(v___x_2389_);
v___x_2391_ = ((lean_object*)(l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__1));
v___x_2392_ = lean_string_append(v___x_2390_, v___x_2391_);
v___x_2393_ = l_List_toString___redArg(v___f_2380_, v_____do__lift_2384_);
v___x_2394_ = lean_string_append(v___x_2392_, v___x_2393_);
lean_dec_ref(v___x_2393_);
v___x_2395_ = ((lean_object*)(l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1));
v___x_2396_ = lean_string_append(v___x_2394_, v___x_2395_);
v___x_2397_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2397_, 0, v___x_2396_);
v___x_2398_ = l_Lean_MessageData_ofFormat(v___x_2397_);
v___x_2399_ = l_Lean_throwError___redArg(v_inst_2381_, v_inst_2382_, v___x_2398_);
return v___x_2399_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0___boxed(lean_object* v_id_2403_, lean_object* v___f_2404_, lean_object* v_inst_2405_, lean_object* v_inst_2406_, lean_object* v_toPure_2407_, lean_object* v_____do__lift_2408_){
_start:
{
lean_object* v_res_2409_; 
v_res_2409_ = l_Lean_resolveUniqueNamespace___redArg___lam__0(v_id_2403_, v___f_2404_, v_inst_2405_, v_inst_2406_, v_toPure_2407_, v_____do__lift_2408_);
lean_dec(v_id_2403_);
return v_res_2409_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg(lean_object* v_inst_2411_, lean_object* v_inst_2412_, lean_object* v_inst_2413_, lean_object* v_inst_2414_, lean_object* v_id_2415_){
_start:
{
lean_object* v_toApplicative_2416_; lean_object* v_toBind_2417_; lean_object* v_toPure_2418_; lean_object* v___f_2419_; lean_object* v___x_2420_; lean_object* v___f_2421_; lean_object* v___x_2422_; 
v_toApplicative_2416_ = lean_ctor_get(v_inst_2411_, 0);
v_toBind_2417_ = lean_ctor_get(v_inst_2411_, 1);
lean_inc(v_toBind_2417_);
v_toPure_2418_ = lean_ctor_get(v_toApplicative_2416_, 1);
lean_inc(v_toPure_2418_);
v___f_2419_ = ((lean_object*)(l_Lean_resolveUniqueNamespace___redArg___closed__0));
lean_inc(v_id_2415_);
lean_inc_ref(v_inst_2414_);
lean_inc_ref(v_inst_2411_);
v___x_2420_ = l_Lean_resolveNamespace___redArg(v_inst_2411_, v_inst_2412_, v_inst_2413_, v_inst_2414_, v_id_2415_);
v___f_2421_ = lean_alloc_closure((void*)(l_Lean_resolveUniqueNamespace___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2421_, 0, v_id_2415_);
lean_closure_set(v___f_2421_, 1, v___f_2419_);
lean_closure_set(v___f_2421_, 2, v_inst_2411_);
lean_closure_set(v___f_2421_, 3, v_inst_2414_);
lean_closure_set(v___f_2421_, 4, v_toPure_2418_);
v___x_2422_ = lean_apply_4(v_toBind_2417_, lean_box(0), lean_box(0), v___x_2420_, v___f_2421_);
return v___x_2422_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace(lean_object* v_m_2423_, lean_object* v_inst_2424_, lean_object* v_inst_2425_, lean_object* v_inst_2426_, lean_object* v_inst_2427_, lean_object* v_id_2428_){
_start:
{
lean_object* v___x_2429_; 
v___x_2429_ = l_Lean_resolveUniqueNamespace___redArg(v_inst_2424_, v_inst_2425_, v_inst_2426_, v_inst_2427_, v_id_2428_);
return v___x_2429_;
}
}
LEAN_EXPORT uint8_t l_Lean_filterFieldList___redArg___lam__0(lean_object* v_x_2430_){
_start:
{
lean_object* v_snd_2431_; uint8_t v___x_2432_; 
v_snd_2431_ = lean_ctor_get(v_x_2430_, 1);
v___x_2432_ = l_List_isEmpty___redArg(v_snd_2431_);
return v___x_2432_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__0___boxed(lean_object* v_x_2433_){
_start:
{
uint8_t v_res_2434_; lean_object* v_r_2435_; 
v_res_2434_ = l_Lean_filterFieldList___redArg___lam__0(v_x_2433_);
lean_dec_ref(v_x_2433_);
v_r_2435_ = lean_box(v_res_2434_);
return v_r_2435_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__1(lean_object* v_x_2436_){
_start:
{
lean_object* v_fst_2437_; 
v_fst_2437_ = lean_ctor_get(v_x_2436_, 0);
lean_inc(v_fst_2437_);
return v_fst_2437_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__1___boxed(lean_object* v_x_2438_){
_start:
{
lean_object* v_res_2439_; 
v_res_2439_ = l_Lean_filterFieldList___redArg___lam__1(v_x_2438_);
lean_dec_ref(v_x_2438_);
return v_res_2439_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__2(lean_object* v___f_2440_, lean_object* v_cs_2441_, lean_object* v_toPure_2442_, lean_object* v_____r_2443_){
_start:
{
lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; 
v___x_2444_ = lean_box(0);
v___x_2445_ = l_List_mapTR_loop___redArg(v___f_2440_, v_cs_2441_, v___x_2444_);
v___x_2446_ = lean_apply_2(v_toPure_2442_, lean_box(0), v___x_2445_);
return v___x_2446_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__3(lean_object* v___f_2447_, lean_object* v_____r_2448_){
_start:
{
lean_object* v___x_2449_; 
v___x_2449_ = lean_apply_1(v___f_2447_, v_____r_2448_);
return v___x_2449_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__4(lean_object* v_inst_2450_, lean_object* v_inst_2451_, lean_object* v_inst_2452_, lean_object* v_n_2453_, lean_object* v_toBind_2454_, lean_object* v___f_2455_, lean_object* v_____do__lift_2456_){
_start:
{
lean_object* v___x_2457_; lean_object* v___x_2458_; 
v___x_2457_ = l_Lean_throwUnknownConstantAt___redArg(v_inst_2450_, v_inst_2451_, v_inst_2452_, v_____do__lift_2456_, v_n_2453_);
v___x_2458_ = lean_apply_4(v_toBind_2454_, lean_box(0), lean_box(0), v___x_2457_, v___f_2455_);
return v___x_2458_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg(lean_object* v_inst_2461_, lean_object* v_inst_2462_, lean_object* v_inst_2463_, lean_object* v_n_2464_, lean_object* v_cs_2465_){
_start:
{
lean_object* v_toApplicative_2466_; lean_object* v_toBind_2467_; lean_object* v_toPure_2468_; lean_object* v_toMonadRef_2469_; lean_object* v___f_2470_; lean_object* v___f_2471_; lean_object* v___x_2472_; lean_object* v_cs_2473_; lean_object* v___f_2474_; uint8_t v___x_2475_; 
v_toApplicative_2466_ = lean_ctor_get(v_inst_2461_, 0);
v_toBind_2467_ = lean_ctor_get(v_inst_2461_, 1);
lean_inc(v_toBind_2467_);
v_toPure_2468_ = lean_ctor_get(v_toApplicative_2466_, 1);
v_toMonadRef_2469_ = lean_ctor_get(v_inst_2463_, 1);
v___f_2470_ = ((lean_object*)(l_Lean_filterFieldList___redArg___closed__0));
v___f_2471_ = ((lean_object*)(l_Lean_filterFieldList___redArg___closed__1));
v___x_2472_ = lean_box(0);
v_cs_2473_ = l_List_filterTR_loop___redArg(v___f_2470_, v_cs_2465_, v___x_2472_);
lean_inc(v_toPure_2468_);
lean_inc(v_cs_2473_);
v___f_2474_ = lean_alloc_closure((void*)(l_Lean_filterFieldList___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2474_, 0, v___f_2471_);
lean_closure_set(v___f_2474_, 1, v_cs_2473_);
lean_closure_set(v___f_2474_, 2, v_toPure_2468_);
v___x_2475_ = l_List_isEmpty___redArg(v_cs_2473_);
if (v___x_2475_ == 0)
{
lean_object* v___x_2476_; lean_object* v___x_2477_; 
lean_inc(v_toPure_2468_);
lean_dec_ref(v___f_2474_);
lean_dec(v_toBind_2467_);
lean_dec(v_n_2464_);
lean_dec_ref(v_inst_2463_);
lean_dec_ref(v_inst_2462_);
lean_dec_ref(v_inst_2461_);
v___x_2476_ = lean_box(0);
v___x_2477_ = l_Lean_filterFieldList___redArg___lam__2(v___f_2471_, v_cs_2473_, v_toPure_2468_, v___x_2476_);
return v___x_2477_;
}
else
{
lean_object* v_getRef_2478_; lean_object* v___f_2479_; lean_object* v___f_2480_; lean_object* v___x_2481_; 
lean_dec(v_cs_2473_);
v_getRef_2478_ = lean_ctor_get(v_toMonadRef_2469_, 0);
lean_inc(v_getRef_2478_);
v___f_2479_ = lean_alloc_closure((void*)(l_Lean_filterFieldList___redArg___lam__3), 2, 1);
lean_closure_set(v___f_2479_, 0, v___f_2474_);
lean_inc(v_toBind_2467_);
v___f_2480_ = lean_alloc_closure((void*)(l_Lean_filterFieldList___redArg___lam__4), 7, 6);
lean_closure_set(v___f_2480_, 0, v_inst_2461_);
lean_closure_set(v___f_2480_, 1, v_inst_2462_);
lean_closure_set(v___f_2480_, 2, v_inst_2463_);
lean_closure_set(v___f_2480_, 3, v_n_2464_);
lean_closure_set(v___f_2480_, 4, v_toBind_2467_);
lean_closure_set(v___f_2480_, 5, v___f_2479_);
v___x_2481_ = lean_apply_4(v_toBind_2467_, lean_box(0), lean_box(0), v_getRef_2478_, v___f_2480_);
return v___x_2481_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList(lean_object* v_m_2482_, lean_object* v_inst_2483_, lean_object* v_inst_2484_, lean_object* v_inst_2485_, lean_object* v_n_2486_, lean_object* v_cs_2487_){
_start:
{
lean_object* v___x_2488_; 
v___x_2488_ = l_Lean_filterFieldList___redArg(v_inst_2483_, v_inst_2484_, v_inst_2485_, v_n_2486_, v_cs_2487_);
return v___x_2488_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg___lam__0(lean_object* v_inst_2489_, lean_object* v_inst_2490_, lean_object* v_inst_2491_, lean_object* v_n_2492_, lean_object* v_cs_2493_){
_start:
{
lean_object* v___x_2494_; 
v___x_2494_ = l_Lean_filterFieldList___redArg(v_inst_2489_, v_inst_2490_, v_inst_2491_, v_n_2492_, v_cs_2493_);
return v___x_2494_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(lean_object* v_inst_2495_, lean_object* v_inst_2496_, lean_object* v_inst_2497_, lean_object* v_inst_2498_, lean_object* v_inst_2499_, lean_object* v_inst_2500_, lean_object* v_inst_2501_, lean_object* v_n_2502_){
_start:
{
lean_object* v_toBind_2503_; lean_object* v___f_2504_; uint8_t v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; 
v_toBind_2503_ = lean_ctor_get(v_inst_2495_, 1);
lean_inc(v_toBind_2503_);
lean_inc(v_n_2502_);
lean_inc_ref(v_inst_2497_);
lean_inc_ref(v_inst_2495_);
v___f_2504_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg___lam__0), 5, 4);
lean_closure_set(v___f_2504_, 0, v_inst_2495_);
lean_closure_set(v___f_2504_, 1, v_inst_2497_);
lean_closure_set(v___f_2504_, 2, v_inst_2501_);
lean_closure_set(v___f_2504_, 3, v_n_2502_);
v___x_2505_ = 1;
v___x_2506_ = l_Lean_resolveGlobalName___redArg(v_inst_2495_, v_inst_2496_, v_inst_2497_, v_inst_2498_, v_inst_2499_, v_inst_2500_, v_n_2502_, v___x_2505_);
v___x_2507_ = lean_apply_4(v_toBind_2503_, lean_box(0), lean_box(0), v___x_2506_, v___f_2504_);
return v___x_2507_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore(lean_object* v_m_2508_, lean_object* v_inst_2509_, lean_object* v_inst_2510_, lean_object* v_inst_2511_, lean_object* v_inst_2512_, lean_object* v_inst_2513_, lean_object* v_inst_2514_, lean_object* v_inst_2515_, lean_object* v_n_2516_){
_start:
{
lean_object* v___x_2517_; 
v___x_2517_ = l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(v_inst_2509_, v_inst_2510_, v_inst_2511_, v_inst_2512_, v_inst_2513_, v_inst_2514_, v_inst_2515_, v_n_2516_);
return v___x_2517_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___redArg___lam__0(lean_object* v_declName_2518_){
_start:
{
lean_object* v___x_2519_; lean_object* v___x_2520_; 
v___x_2519_ = lean_box(0);
v___x_2520_ = l_Lean_mkConst(v_declName_2518_, v___x_2519_);
return v___x_2520_;
}
}
static lean_object* _init_l_Lean_ensureNoOverload___redArg___closed__2(void){
_start:
{
lean_object* v___x_2523_; lean_object* v___x_2524_; 
v___x_2523_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__1));
v___x_2524_ = l_Lean_stringToMessageData(v___x_2523_);
return v___x_2524_;
}
}
static lean_object* _init_l_Lean_ensureNoOverload___redArg___closed__4(void){
_start:
{
lean_object* v___x_2526_; lean_object* v___x_2527_; 
v___x_2526_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__3));
v___x_2527_ = l_Lean_stringToMessageData(v___x_2526_);
return v___x_2527_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___redArg(lean_object* v_inst_2529_, lean_object* v_inst_2530_, lean_object* v_n_2531_, lean_object* v_cs_2532_){
_start:
{
lean_object* v_toApplicative_2533_; lean_object* v_toPure_2534_; lean_object* v___f_2535_; 
v_toApplicative_2533_ = lean_ctor_get(v_inst_2529_, 0);
v_toPure_2534_ = lean_ctor_get(v_toApplicative_2533_, 1);
v___f_2535_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__0));
if (lean_obj_tag(v_cs_2532_) == 1)
{
lean_object* v_tail_2549_; 
v_tail_2549_ = lean_ctor_get(v_cs_2532_, 1);
if (lean_obj_tag(v_tail_2549_) == 0)
{
lean_object* v_head_2550_; lean_object* v___x_2551_; 
lean_inc(v_toPure_2534_);
lean_dec(v_n_2531_);
lean_dec_ref(v_inst_2530_);
lean_dec_ref(v_inst_2529_);
v_head_2550_ = lean_ctor_get(v_cs_2532_, 0);
lean_inc(v_head_2550_);
lean_dec_ref_known(v_cs_2532_, 2);
v___x_2551_ = lean_apply_2(v_toPure_2534_, lean_box(0), v_head_2550_);
return v___x_2551_;
}
else
{
goto v___jp_2536_;
}
}
else
{
goto v___jp_2536_;
}
v___jp_2536_:
{
lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; 
v___x_2537_ = lean_obj_once(&l_Lean_ensureNoOverload___redArg___closed__2, &l_Lean_ensureNoOverload___redArg___closed__2_once, _init_l_Lean_ensureNoOverload___redArg___closed__2);
v___x_2538_ = l_Lean_MessageData_ofName(v_n_2531_);
v___x_2539_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2539_, 0, v___x_2537_);
lean_ctor_set(v___x_2539_, 1, v___x_2538_);
v___x_2540_ = lean_obj_once(&l_Lean_ensureNoOverload___redArg___closed__4, &l_Lean_ensureNoOverload___redArg___closed__4_once, _init_l_Lean_ensureNoOverload___redArg___closed__4);
v___x_2541_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2541_, 0, v___x_2539_);
lean_ctor_set(v___x_2541_, 1, v___x_2540_);
v___x_2542_ = lean_box(0);
v___x_2543_ = l_List_mapTR_loop___redArg(v___f_2535_, v_cs_2532_, v___x_2542_);
v___x_2544_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__5));
v___x_2545_ = l_List_mapTR_loop___redArg(v___x_2544_, v___x_2543_, v___x_2542_);
v___x_2546_ = l_Lean_MessageData_ofList(v___x_2545_);
v___x_2547_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2547_, 0, v___x_2541_);
lean_ctor_set(v___x_2547_, 1, v___x_2546_);
v___x_2548_ = l_Lean_throwError___redArg(v_inst_2529_, v_inst_2530_, v___x_2547_);
return v___x_2548_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload(lean_object* v_m_2552_, lean_object* v_inst_2553_, lean_object* v_inst_2554_, lean_object* v_n_2555_, lean_object* v_cs_2556_){
_start:
{
lean_object* v___x_2557_; 
v___x_2557_ = l_Lean_ensureNoOverload___redArg(v_inst_2553_, v_inst_2554_, v_n_2555_, v_cs_2556_);
return v___x_2557_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore___redArg___lam__0(lean_object* v_inst_2558_, lean_object* v_inst_2559_, lean_object* v_n_2560_, lean_object* v_____do__lift_2561_){
_start:
{
lean_object* v___x_2562_; 
v___x_2562_ = l_Lean_ensureNoOverload___redArg(v_inst_2558_, v_inst_2559_, v_n_2560_, v_____do__lift_2561_);
return v___x_2562_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore___redArg(lean_object* v_inst_2563_, lean_object* v_inst_2564_, lean_object* v_inst_2565_, lean_object* v_inst_2566_, lean_object* v_inst_2567_, lean_object* v_inst_2568_, lean_object* v_inst_2569_, lean_object* v_n_2570_){
_start:
{
lean_object* v_toBind_2571_; lean_object* v___f_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; 
v_toBind_2571_ = lean_ctor_get(v_inst_2563_, 1);
lean_inc(v_toBind_2571_);
lean_inc(v_n_2570_);
lean_inc_ref(v_inst_2569_);
lean_inc_ref(v_inst_2563_);
v___f_2572_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalConstNoOverloadCore___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2572_, 0, v_inst_2563_);
lean_closure_set(v___f_2572_, 1, v_inst_2569_);
lean_closure_set(v___f_2572_, 2, v_n_2570_);
v___x_2573_ = l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(v_inst_2563_, v_inst_2564_, v_inst_2565_, v_inst_2566_, v_inst_2567_, v_inst_2568_, v_inst_2569_, v_n_2570_);
v___x_2574_ = lean_apply_4(v_toBind_2571_, lean_box(0), lean_box(0), v___x_2573_, v___f_2572_);
return v___x_2574_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore(lean_object* v_m_2575_, lean_object* v_inst_2576_, lean_object* v_inst_2577_, lean_object* v_inst_2578_, lean_object* v_inst_2579_, lean_object* v_inst_2580_, lean_object* v_inst_2581_, lean_object* v_inst_2582_, lean_object* v_n_2583_){
_start:
{
lean_object* v___x_2584_; 
v___x_2584_ = l_Lean_resolveGlobalConstNoOverloadCore___redArg(v_inst_2576_, v_inst_2577_, v_inst_2578_, v_inst_2579_, v_inst_2580_, v_inst_2581_, v_inst_2582_, v_n_2583_);
return v___x_2584_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__0(lean_object* v_x_2585_){
_start:
{
if (lean_obj_tag(v_x_2585_) == 1)
{
lean_object* v_fields_2586_; 
v_fields_2586_ = lean_ctor_get(v_x_2585_, 1);
if (lean_obj_tag(v_fields_2586_) == 0)
{
lean_object* v_n_2587_; lean_object* v___x_2588_; 
v_n_2587_ = lean_ctor_get(v_x_2585_, 0);
lean_inc(v_n_2587_);
v___x_2588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2588_, 0, v_n_2587_);
return v___x_2588_;
}
else
{
lean_object* v___x_2589_; 
v___x_2589_ = lean_box(0);
return v___x_2589_;
}
}
else
{
lean_object* v___x_2590_; 
v___x_2590_ = lean_box(0);
return v___x_2590_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__0___boxed(lean_object* v_x_2591_){
_start:
{
lean_object* v_res_2592_; 
v_res_2592_ = l_Lean_preprocessSyntaxAndResolve___redArg___lam__0(v_x_2591_);
lean_dec_ref(v_x_2591_);
return v_res_2592_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__1(lean_object* v_stx_2593_, lean_object* v_withRef_2594_, lean_object* v___x_2595_, lean_object* v_oldRef_2596_){
_start:
{
lean_object* v_ref_2597_; lean_object* v___x_2598_; 
v_ref_2597_ = l_Lean_replaceRef(v_stx_2593_, v_oldRef_2596_);
v___x_2598_ = lean_apply_3(v_withRef_2594_, lean_box(0), v_ref_2597_, v___x_2595_);
return v___x_2598_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__1___boxed(lean_object* v_stx_2599_, lean_object* v_withRef_2600_, lean_object* v___x_2601_, lean_object* v_oldRef_2602_){
_start:
{
lean_object* v_res_2603_; 
v_res_2603_ = l_Lean_preprocessSyntaxAndResolve___redArg___lam__1(v_stx_2599_, v_withRef_2600_, v___x_2601_, v_oldRef_2602_);
lean_dec(v_oldRef_2602_);
lean_dec(v_stx_2599_);
return v_res_2603_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg(lean_object* v_inst_2605_, lean_object* v_inst_2606_, lean_object* v_stx_2607_, lean_object* v_k_2608_){
_start:
{
if (lean_obj_tag(v_stx_2607_) == 3)
{
lean_object* v_toApplicative_2609_; lean_object* v_toBind_2610_; lean_object* v_toPure_2611_; lean_object* v_toMonadRef_2612_; lean_object* v_val_2613_; lean_object* v_preresolved_2614_; lean_object* v___f_2615_; lean_object* v___x_2616_; lean_object* v_pre_2617_; uint8_t v___x_2618_; 
v_toApplicative_2609_ = lean_ctor_get(v_inst_2605_, 0);
lean_inc_ref(v_toApplicative_2609_);
v_toBind_2610_ = lean_ctor_get(v_inst_2605_, 1);
lean_inc(v_toBind_2610_);
lean_dec_ref(v_inst_2605_);
v_toPure_2611_ = lean_ctor_get(v_toApplicative_2609_, 1);
lean_inc(v_toPure_2611_);
lean_dec_ref(v_toApplicative_2609_);
v_toMonadRef_2612_ = lean_ctor_get(v_inst_2606_, 1);
lean_inc_ref(v_toMonadRef_2612_);
lean_dec_ref(v_inst_2606_);
v_val_2613_ = lean_ctor_get(v_stx_2607_, 2);
v_preresolved_2614_ = lean_ctor_get(v_stx_2607_, 3);
v___f_2615_ = ((lean_object*)(l_Lean_preprocessSyntaxAndResolve___redArg___closed__0));
v___x_2616_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__1));
lean_inc(v_preresolved_2614_);
v_pre_2617_ = l_List_filterMapTR_go___redArg(v___f_2615_, v_preresolved_2614_, v___x_2616_);
v___x_2618_ = l_List_isEmpty___redArg(v_pre_2617_);
if (v___x_2618_ == 0)
{
lean_object* v___x_2619_; 
lean_dec_ref(v_toMonadRef_2612_);
lean_dec(v_toBind_2610_);
lean_dec_ref_known(v_stx_2607_, 4);
lean_dec(v_k_2608_);
v___x_2619_ = lean_apply_2(v_toPure_2611_, lean_box(0), v_pre_2617_);
return v___x_2619_;
}
else
{
lean_object* v_getRef_2620_; lean_object* v_withRef_2621_; lean_object* v___x_2622_; lean_object* v___f_2623_; lean_object* v___x_2624_; 
lean_dec(v_pre_2617_);
lean_dec(v_toPure_2611_);
v_getRef_2620_ = lean_ctor_get(v_toMonadRef_2612_, 0);
lean_inc(v_getRef_2620_);
v_withRef_2621_ = lean_ctor_get(v_toMonadRef_2612_, 1);
lean_inc(v_withRef_2621_);
lean_dec_ref(v_toMonadRef_2612_);
lean_inc(v_val_2613_);
v___x_2622_ = lean_apply_1(v_k_2608_, v_val_2613_);
v___f_2623_ = lean_alloc_closure((void*)(l_Lean_preprocessSyntaxAndResolve___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2623_, 0, v_stx_2607_);
lean_closure_set(v___f_2623_, 1, v_withRef_2621_);
lean_closure_set(v___f_2623_, 2, v___x_2622_);
v___x_2624_ = lean_apply_4(v_toBind_2610_, lean_box(0), lean_box(0), v_getRef_2620_, v___f_2623_);
return v___x_2624_;
}
}
else
{
lean_object* v___x_2625_; lean_object* v___x_2626_; 
lean_dec(v_k_2608_);
v___x_2625_ = lean_obj_once(&l_Lean_resolveNamespace___redArg___closed__4, &l_Lean_resolveNamespace___redArg___closed__4_once, _init_l_Lean_resolveNamespace___redArg___closed__4);
v___x_2626_ = l_Lean_throwErrorAt___redArg(v_inst_2605_, v_inst_2606_, v_stx_2607_, v___x_2625_);
return v___x_2626_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve(lean_object* v_m_2627_, lean_object* v_inst_2628_, lean_object* v_inst_2629_, lean_object* v_stx_2630_, lean_object* v_k_2631_){
_start:
{
lean_object* v___x_2632_; 
v___x_2632_ = l_Lean_preprocessSyntaxAndResolve___redArg(v_inst_2628_, v_inst_2629_, v_stx_2630_, v_k_2631_);
return v___x_2632_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst___redArg(lean_object* v_inst_2633_, lean_object* v_inst_2634_, lean_object* v_inst_2635_, lean_object* v_inst_2636_, lean_object* v_inst_2637_, lean_object* v_inst_2638_, lean_object* v_inst_2639_, lean_object* v_stx_2640_){
_start:
{
lean_object* v___x_2641_; lean_object* v___x_2642_; 
lean_inc_ref(v_inst_2639_);
lean_inc_ref(v_inst_2633_);
v___x_2641_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore), 9, 8);
lean_closure_set(v___x_2641_, 0, lean_box(0));
lean_closure_set(v___x_2641_, 1, v_inst_2633_);
lean_closure_set(v___x_2641_, 2, v_inst_2634_);
lean_closure_set(v___x_2641_, 3, v_inst_2635_);
lean_closure_set(v___x_2641_, 4, v_inst_2636_);
lean_closure_set(v___x_2641_, 5, v_inst_2637_);
lean_closure_set(v___x_2641_, 6, v_inst_2638_);
lean_closure_set(v___x_2641_, 7, v_inst_2639_);
v___x_2642_ = l_Lean_preprocessSyntaxAndResolve___redArg(v_inst_2633_, v_inst_2639_, v_stx_2640_, v___x_2641_);
return v___x_2642_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst(lean_object* v_m_2643_, lean_object* v_inst_2644_, lean_object* v_inst_2645_, lean_object* v_inst_2646_, lean_object* v_inst_2647_, lean_object* v_inst_2648_, lean_object* v_inst_2649_, lean_object* v_inst_2650_, lean_object* v_stx_2651_){
_start:
{
lean_object* v___x_2652_; 
v___x_2652_ = l_Lean_resolveGlobalConst___redArg(v_inst_2644_, v_inst_2645_, v_inst_2646_, v_inst_2647_, v_inst_2648_, v_inst_2649_, v_inst_2650_, v_stx_2651_);
return v___x_2652_;
}
}
static lean_object* _init_l_Lean_ensureNonAmbiguous___redArg___closed__1(void){
_start:
{
lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; 
v___x_2654_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2));
v___x_2655_ = lean_unsigned_to_nat(11u);
v___x_2656_ = lean_unsigned_to_nat(457u);
v___x_2657_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__0));
v___x_2658_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0));
v___x_2659_ = l_mkPanicMessageWithDecl(v___x_2658_, v___x_2657_, v___x_2656_, v___x_2655_, v___x_2654_);
return v___x_2659_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous___redArg(lean_object* v_inst_2663_, lean_object* v_inst_2664_, lean_object* v_id_2665_, lean_object* v_cs_2666_){
_start:
{
if (lean_obj_tag(v_cs_2666_) == 0)
{
lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; 
lean_dec(v_id_2665_);
lean_dec_ref(v_inst_2664_);
v___x_2667_ = lean_box(0);
v___x_2668_ = l_instInhabitedOfMonad___redArg(v_inst_2663_, v___x_2667_);
v___x_2669_ = lean_obj_once(&l_Lean_ensureNonAmbiguous___redArg___closed__1, &l_Lean_ensureNonAmbiguous___redArg___closed__1_once, _init_l_Lean_ensureNonAmbiguous___redArg___closed__1);
v___x_2670_ = l_panic___redArg(v___x_2668_, v___x_2669_);
lean_dec(v___x_2668_);
return v___x_2670_;
}
else
{
lean_object* v_tail_2671_; 
v_tail_2671_ = lean_ctor_get(v_cs_2666_, 1);
if (lean_obj_tag(v_tail_2671_) == 0)
{
lean_object* v_toApplicative_2672_; lean_object* v_toPure_2673_; lean_object* v_head_2674_; lean_object* v___x_2675_; 
v_toApplicative_2672_ = lean_ctor_get(v_inst_2663_, 0);
lean_inc_ref(v_toApplicative_2672_);
lean_dec(v_id_2665_);
lean_dec_ref(v_inst_2664_);
lean_dec_ref(v_inst_2663_);
v_toPure_2673_ = lean_ctor_get(v_toApplicative_2672_, 1);
lean_inc(v_toPure_2673_);
lean_dec_ref(v_toApplicative_2672_);
v_head_2674_ = lean_ctor_get(v_cs_2666_, 0);
lean_inc(v_head_2674_);
lean_dec_ref_known(v_cs_2666_, 2);
v___x_2675_ = lean_apply_2(v_toPure_2673_, lean_box(0), v_head_2674_);
return v___x_2675_;
}
else
{
lean_object* v___f_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; uint8_t v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; 
v___f_2676_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__0));
v___x_2677_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__2));
v___x_2678_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__3));
v___x_2679_ = lean_box(0);
v___x_2680_ = 0;
lean_inc(v_id_2665_);
v___x_2681_ = l_Lean_Syntax_formatStx(v_id_2665_, v___x_2679_, v___x_2680_);
v___x_2682_ = l_Std_Format_defWidth;
v___x_2683_ = lean_unsigned_to_nat(0u);
v___x_2684_ = l_Std_Format_pretty(v___x_2681_, v___x_2682_, v___x_2683_, v___x_2683_);
v___x_2685_ = lean_string_append(v___x_2678_, v___x_2684_);
lean_dec_ref(v___x_2684_);
v___x_2686_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__4));
v___x_2687_ = lean_string_append(v___x_2685_, v___x_2686_);
v___x_2688_ = lean_box(0);
v___x_2689_ = l_List_mapTR_loop___redArg(v___f_2676_, v_cs_2666_, v___x_2688_);
v___x_2690_ = l_List_toString___redArg(v___x_2677_, v___x_2689_);
v___x_2691_ = lean_string_append(v___x_2687_, v___x_2690_);
lean_dec_ref(v___x_2690_);
v___x_2692_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2692_, 0, v___x_2691_);
v___x_2693_ = l_Lean_MessageData_ofFormat(v___x_2692_);
v___x_2694_ = l_Lean_throwErrorAt___redArg(v_inst_2663_, v_inst_2664_, v_id_2665_, v___x_2693_);
return v___x_2694_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous(lean_object* v_m_2695_, lean_object* v_inst_2696_, lean_object* v_inst_2697_, lean_object* v_id_2698_, lean_object* v_cs_2699_){
_start:
{
lean_object* v___x_2700_; 
v___x_2700_ = l_Lean_ensureNonAmbiguous___redArg(v_inst_2696_, v_inst_2697_, v_id_2698_, v_cs_2699_);
return v___x_2700_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload___redArg___lam__0(lean_object* v_inst_2701_, lean_object* v_inst_2702_, lean_object* v_id_2703_, lean_object* v_____do__lift_2704_){
_start:
{
lean_object* v___x_2705_; 
v___x_2705_ = l_Lean_ensureNonAmbiguous___redArg(v_inst_2701_, v_inst_2702_, v_id_2703_, v_____do__lift_2704_);
return v___x_2705_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload___redArg(lean_object* v_inst_2706_, lean_object* v_inst_2707_, lean_object* v_inst_2708_, lean_object* v_inst_2709_, lean_object* v_inst_2710_, lean_object* v_inst_2711_, lean_object* v_inst_2712_, lean_object* v_id_2713_){
_start:
{
lean_object* v_toBind_2714_; lean_object* v___f_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; 
v_toBind_2714_ = lean_ctor_get(v_inst_2706_, 1);
lean_inc(v_toBind_2714_);
lean_inc(v_id_2713_);
lean_inc_ref(v_inst_2712_);
lean_inc_ref(v_inst_2706_);
v___f_2715_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalConstNoOverload___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2715_, 0, v_inst_2706_);
lean_closure_set(v___f_2715_, 1, v_inst_2712_);
lean_closure_set(v___f_2715_, 2, v_id_2713_);
v___x_2716_ = l_Lean_resolveGlobalConst___redArg(v_inst_2706_, v_inst_2707_, v_inst_2708_, v_inst_2709_, v_inst_2710_, v_inst_2711_, v_inst_2712_, v_id_2713_);
v___x_2717_ = lean_apply_4(v_toBind_2714_, lean_box(0), lean_box(0), v___x_2716_, v___f_2715_);
return v___x_2717_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload(lean_object* v_m_2718_, lean_object* v_inst_2719_, lean_object* v_inst_2720_, lean_object* v_inst_2721_, lean_object* v_inst_2722_, lean_object* v_inst_2723_, lean_object* v_inst_2724_, lean_object* v_inst_2725_, lean_object* v_id_2726_){
_start:
{
lean_object* v___x_2727_; 
v___x_2727_ = l_Lean_resolveGlobalConstNoOverload___redArg(v_inst_2719_, v_inst_2720_, v_inst_2721_, v_inst_2722_, v_inst_2723_, v_inst_2724_, v_inst_2725_, v_id_2726_);
return v___x_2727_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0(lean_object* v_fst_2728_, lean_object* v_snd_2729_, lean_object* v_toPure_2730_, lean_object* v_____r_2731_){
_start:
{
lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; 
v___x_2732_ = l_Lean_LocalDecl_toExpr(v_fst_2728_);
v___x_2733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2733_, 0, v___x_2732_);
lean_ctor_set(v___x_2733_, 1, v_snd_2729_);
v___x_2734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2734_, 0, v___x_2733_);
v___x_2735_ = lean_apply_2(v_toPure_2730_, lean_box(0), v___x_2734_);
return v___x_2735_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1(lean_object* v_snd_2736_, lean_object* v_x_2737_){
_start:
{
lean_object* v_snd_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; uint8_t v___x_2741_; 
v_snd_2738_ = lean_ctor_get(v_x_2737_, 1);
v___x_2739_ = l_List_lengthTR___redArg(v_snd_2738_);
v___x_2740_ = l_List_lengthTR___redArg(v_snd_2736_);
v___x_2741_ = lean_nat_dec_lt(v___x_2739_, v___x_2740_);
lean_dec(v___x_2740_);
lean_dec(v___x_2739_);
return v___x_2741_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1___boxed(lean_object* v_snd_2742_, lean_object* v_x_2743_){
_start:
{
uint8_t v_res_2744_; lean_object* v_r_2745_; 
v_res_2744_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1(v_snd_2742_, v_x_2743_);
lean_dec_ref(v_x_2743_);
lean_dec(v_snd_2742_);
v_r_2745_ = lean_box(v_res_2744_);
return v_r_2745_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__2(lean_object* v___f_2746_, lean_object* v___f_2747_, lean_object* v_toPure_2748_, lean_object* v_r_2749_){
_start:
{
uint8_t v___x_2750_; 
v___x_2750_ = l_List_any___redArg(v_r_2749_, v___f_2746_);
if (v___x_2750_ == 0)
{
lean_object* v___x_2751_; lean_object* v___x_2752_; 
lean_dec(v_toPure_2748_);
v___x_2751_ = lean_box(0);
v___x_2752_ = lean_apply_1(v___f_2747_, v___x_2751_);
return v___x_2752_;
}
else
{
lean_object* v___x_2753_; lean_object* v___x_2754_; 
lean_dec(v___f_2747_);
v___x_2753_ = lean_box(0);
v___x_2754_ = lean_apply_2(v_toPure_2748_, lean_box(0), v___x_2753_);
return v___x_2754_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(lean_object* v_inst_2755_, lean_object* v_inst_2756_, lean_object* v_inst_2757_, lean_object* v_inst_2758_, lean_object* v_inst_2759_, lean_object* v_inst_2760_, lean_object* v_view_2761_, lean_object* v_findLocalDecl_x3f_2762_, lean_object* v_n_2763_, lean_object* v_projs_2764_, lean_object* v_auxDecl_x3f_2765_){
_start:
{
lean_object* v_toApplicative_2766_; lean_object* v_toBind_2767_; lean_object* v_toPure_2768_; lean_object* v_auxDecl_x3f_2770_; lean_object* v_imported_2789_; lean_object* v_ctx_2790_; lean_object* v_scopes_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; 
v_toApplicative_2766_ = lean_ctor_get(v_inst_2755_, 0);
v_toBind_2767_ = lean_ctor_get(v_inst_2755_, 1);
v_toPure_2768_ = lean_ctor_get(v_toApplicative_2766_, 1);
v_imported_2789_ = lean_ctor_get(v_view_2761_, 1);
v_ctx_2790_ = lean_ctor_get(v_view_2761_, 2);
v_scopes_2791_ = lean_ctor_get(v_view_2761_, 3);
lean_inc(v_scopes_2791_);
lean_inc(v_ctx_2790_);
lean_inc(v_imported_2789_);
lean_inc(v_n_2763_);
v___x_2792_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2792_, 0, v_n_2763_);
lean_ctor_set(v___x_2792_, 1, v_imported_2789_);
lean_ctor_set(v___x_2792_, 2, v_ctx_2790_);
lean_ctor_set(v___x_2792_, 3, v_scopes_2791_);
lean_inc_ref(v_findLocalDecl_x3f_2762_);
v___x_2793_ = lean_apply_1(v_findLocalDecl_x3f_2762_, v___x_2792_);
if (lean_obj_tag(v___x_2793_) == 1)
{
lean_object* v_val_2794_; lean_object* v___x_2796_; uint8_t v_isShared_2797_; uint8_t v_isSharedCheck_2817_; 
v_val_2794_ = lean_ctor_get(v___x_2793_, 0);
v_isSharedCheck_2817_ = !lean_is_exclusive(v___x_2793_);
if (v_isSharedCheck_2817_ == 0)
{
v___x_2796_ = v___x_2793_;
v_isShared_2797_ = v_isSharedCheck_2817_;
goto v_resetjp_2795_;
}
else
{
lean_inc(v_val_2794_);
lean_dec(v___x_2793_);
v___x_2796_ = lean_box(0);
v_isShared_2797_ = v_isSharedCheck_2817_;
goto v_resetjp_2795_;
}
v_resetjp_2795_:
{
uint8_t v___x_2798_; 
v___x_2798_ = l_Lean_LocalDecl_isAuxDecl(v_val_2794_);
if (v___x_2798_ == 0)
{
lean_object* v___x_2800_; uint8_t v_isShared_2801_; uint8_t v_isSharedCheck_2810_; 
lean_inc(v_toPure_2768_);
lean_dec(v_auxDecl_x3f_2765_);
lean_dec(v_n_2763_);
lean_dec_ref(v_findLocalDecl_x3f_2762_);
lean_dec_ref(v_view_2761_);
lean_dec(v_inst_2760_);
lean_dec_ref(v_inst_2759_);
lean_dec_ref(v_inst_2758_);
lean_dec_ref(v_inst_2757_);
lean_dec_ref(v_inst_2756_);
v_isSharedCheck_2810_ = !lean_is_exclusive(v_inst_2755_);
if (v_isSharedCheck_2810_ == 0)
{
lean_object* v_unused_2811_; lean_object* v_unused_2812_; 
v_unused_2811_ = lean_ctor_get(v_inst_2755_, 1);
lean_dec(v_unused_2811_);
v_unused_2812_ = lean_ctor_get(v_inst_2755_, 0);
lean_dec(v_unused_2812_);
v___x_2800_ = v_inst_2755_;
v_isShared_2801_ = v_isSharedCheck_2810_;
goto v_resetjp_2799_;
}
else
{
lean_dec(v_inst_2755_);
v___x_2800_ = lean_box(0);
v_isShared_2801_ = v_isSharedCheck_2810_;
goto v_resetjp_2799_;
}
v_resetjp_2799_:
{
lean_object* v___x_2802_; lean_object* v___x_2804_; 
v___x_2802_ = l_Lean_LocalDecl_toExpr(v_val_2794_);
if (v_isShared_2801_ == 0)
{
lean_ctor_set(v___x_2800_, 1, v_projs_2764_);
lean_ctor_set(v___x_2800_, 0, v___x_2802_);
v___x_2804_ = v___x_2800_;
goto v_reusejp_2803_;
}
else
{
lean_object* v_reuseFailAlloc_2809_; 
v_reuseFailAlloc_2809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2809_, 0, v___x_2802_);
lean_ctor_set(v_reuseFailAlloc_2809_, 1, v_projs_2764_);
v___x_2804_ = v_reuseFailAlloc_2809_;
goto v_reusejp_2803_;
}
v_reusejp_2803_:
{
lean_object* v___x_2806_; 
if (v_isShared_2797_ == 0)
{
lean_ctor_set(v___x_2796_, 0, v___x_2804_);
v___x_2806_ = v___x_2796_;
goto v_reusejp_2805_;
}
else
{
lean_object* v_reuseFailAlloc_2808_; 
v_reuseFailAlloc_2808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2808_, 0, v___x_2804_);
v___x_2806_ = v_reuseFailAlloc_2808_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
lean_object* v___x_2807_; 
v___x_2807_ = lean_apply_2(v_toPure_2768_, lean_box(0), v___x_2806_);
return v___x_2807_;
}
}
}
}
else
{
if (lean_obj_tag(v_auxDecl_x3f_2765_) == 0)
{
lean_object* v___x_2813_; lean_object* v___x_2815_; 
lean_inc(v_projs_2764_);
v___x_2813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2813_, 0, v_val_2794_);
lean_ctor_set(v___x_2813_, 1, v_projs_2764_);
if (v_isShared_2797_ == 0)
{
lean_ctor_set(v___x_2796_, 0, v___x_2813_);
v___x_2815_ = v___x_2796_;
goto v_reusejp_2814_;
}
else
{
lean_object* v_reuseFailAlloc_2816_; 
v_reuseFailAlloc_2816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2816_, 0, v___x_2813_);
v___x_2815_ = v_reuseFailAlloc_2816_;
goto v_reusejp_2814_;
}
v_reusejp_2814_:
{
v_auxDecl_x3f_2770_ = v___x_2815_;
goto v___jp_2769_;
}
}
else
{
lean_del_object(v___x_2796_);
lean_dec(v_val_2794_);
v_auxDecl_x3f_2770_ = v_auxDecl_x3f_2765_;
goto v___jp_2769_;
}
}
}
}
else
{
lean_dec(v___x_2793_);
v_auxDecl_x3f_2770_ = v_auxDecl_x3f_2765_;
goto v___jp_2769_;
}
v___jp_2769_:
{
if (lean_obj_tag(v_n_2763_) == 1)
{
lean_object* v_pre_2771_; lean_object* v_str_2772_; lean_object* v___x_2773_; 
v_pre_2771_ = lean_ctor_get(v_n_2763_, 0);
lean_inc(v_pre_2771_);
v_str_2772_ = lean_ctor_get(v_n_2763_, 1);
lean_inc_ref(v_str_2772_);
lean_dec_ref_known(v_n_2763_, 2);
v___x_2773_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2773_, 0, v_str_2772_);
lean_ctor_set(v___x_2773_, 1, v_projs_2764_);
v_n_2763_ = v_pre_2771_;
v_projs_2764_ = v___x_2773_;
v_auxDecl_x3f_2765_ = v_auxDecl_x3f_2770_;
goto _start;
}
else
{
lean_inc(v_toBind_2767_);
lean_dec(v_projs_2764_);
lean_dec(v_n_2763_);
lean_dec_ref(v_findLocalDecl_x3f_2762_);
if (lean_obj_tag(v_auxDecl_x3f_2770_) == 1)
{
lean_object* v_val_2775_; lean_object* v_fst_2776_; lean_object* v_snd_2777_; lean_object* v___f_2778_; uint8_t v___x_2779_; 
v_val_2775_ = lean_ctor_get(v_auxDecl_x3f_2770_, 0);
lean_inc(v_val_2775_);
lean_dec_ref_known(v_auxDecl_x3f_2770_, 1);
v_fst_2776_ = lean_ctor_get(v_val_2775_, 0);
lean_inc_n(v_fst_2776_, 2);
v_snd_2777_ = lean_ctor_get(v_val_2775_, 1);
lean_inc_n(v_snd_2777_, 2);
lean_dec(v_val_2775_);
lean_inc(v_toPure_2768_);
v___f_2778_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2778_, 0, v_fst_2776_);
lean_closure_set(v___f_2778_, 1, v_snd_2777_);
lean_closure_set(v___f_2778_, 2, v_toPure_2768_);
v___x_2779_ = l_List_isEmpty___redArg(v_snd_2777_);
if (v___x_2779_ == 0)
{
lean_object* v___f_2780_; lean_object* v___f_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; 
lean_dec(v_fst_2776_);
v___f_2780_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2780_, 0, v_snd_2777_);
lean_inc(v_toPure_2768_);
v___f_2781_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2781_, 0, v___f_2780_);
lean_closure_set(v___f_2781_, 1, v___f_2778_);
lean_closure_set(v___f_2781_, 2, v_toPure_2768_);
v___x_2782_ = l_Lean_MacroScopesView_review(v_view_2761_);
v___x_2783_ = l_Lean_resolveGlobalName___redArg(v_inst_2755_, v_inst_2756_, v_inst_2757_, v_inst_2758_, v_inst_2759_, v_inst_2760_, v___x_2782_, v___x_2779_);
v___x_2784_ = lean_apply_4(v_toBind_2767_, lean_box(0), lean_box(0), v___x_2783_, v___f_2781_);
return v___x_2784_;
}
else
{
lean_object* v___x_2785_; lean_object* v___x_2786_; 
lean_inc(v_toPure_2768_);
lean_dec_ref(v___f_2778_);
lean_dec(v_toBind_2767_);
lean_dec_ref(v_view_2761_);
lean_dec(v_inst_2760_);
lean_dec_ref(v_inst_2759_);
lean_dec_ref(v_inst_2758_);
lean_dec_ref(v_inst_2757_);
lean_dec_ref(v_inst_2756_);
lean_dec_ref(v_inst_2755_);
v___x_2785_ = lean_box(0);
v___x_2786_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0(v_fst_2776_, v_snd_2777_, v_toPure_2768_, v___x_2785_);
return v___x_2786_;
}
}
else
{
lean_object* v___x_2787_; lean_object* v___x_2788_; 
lean_inc(v_toPure_2768_);
lean_dec(v_auxDecl_x3f_2770_);
lean_dec(v_toBind_2767_);
lean_dec_ref(v_view_2761_);
lean_dec(v_inst_2760_);
lean_dec_ref(v_inst_2759_);
lean_dec_ref(v_inst_2758_);
lean_dec_ref(v_inst_2757_);
lean_dec_ref(v_inst_2756_);
lean_dec_ref(v_inst_2755_);
v___x_2787_ = lean_box(0);
v___x_2788_ = lean_apply_2(v_toPure_2768_, lean_box(0), v___x_2787_);
return v___x_2788_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop(lean_object* v_m_2818_, lean_object* v_inst_2819_, lean_object* v_inst_2820_, lean_object* v_inst_2821_, lean_object* v_inst_2822_, lean_object* v_inst_2823_, lean_object* v_inst_2824_, lean_object* v_view_2825_, lean_object* v_findLocalDecl_x3f_2826_, lean_object* v_n_2827_, lean_object* v_projs_2828_, lean_object* v_auxDecl_x3f_2829_){
_start:
{
lean_object* v___x_2830_; 
v___x_2830_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(v_inst_2819_, v_inst_2820_, v_inst_2821_, v_inst_2822_, v_inst_2823_, v_inst_2824_, v_view_2825_, v_findLocalDecl_x3f_2826_, v_n_2827_, v_projs_2828_, v_auxDecl_x3f_2829_);
return v___x_2830_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(lean_object* v_localDecl_2831_, lean_object* v_givenNameView_2832_, lean_object* v_fullDeclName_2833_, lean_object* v_ns_2834_){
_start:
{
lean_object* v_name_2835_; lean_object* v_imported_2836_; lean_object* v_ctx_2837_; lean_object* v_scopes_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; uint8_t v___x_2842_; 
v_name_2835_ = lean_ctor_get(v_givenNameView_2832_, 0);
v_imported_2836_ = lean_ctor_get(v_givenNameView_2832_, 1);
v_ctx_2837_ = lean_ctor_get(v_givenNameView_2832_, 2);
v_scopes_2838_ = lean_ctor_get(v_givenNameView_2832_, 3);
lean_inc(v_name_2835_);
lean_inc(v_ns_2834_);
v___x_2839_ = l_Lean_Name_append(v_ns_2834_, v_name_2835_);
lean_inc(v_scopes_2838_);
lean_inc(v_ctx_2837_);
lean_inc(v_imported_2836_);
v___x_2840_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2840_, 0, v___x_2839_);
lean_ctor_set(v___x_2840_, 1, v_imported_2836_);
lean_ctor_set(v___x_2840_, 2, v_ctx_2837_);
lean_ctor_set(v___x_2840_, 3, v_scopes_2838_);
v___x_2841_ = l_Lean_MacroScopesView_review(v___x_2840_);
v___x_2842_ = lean_name_eq(v___x_2841_, v_fullDeclName_2833_);
lean_dec(v___x_2841_);
if (v___x_2842_ == 0)
{
if (lean_obj_tag(v_ns_2834_) == 1)
{
lean_object* v_pre_2843_; 
v_pre_2843_ = lean_ctor_get(v_ns_2834_, 0);
lean_inc(v_pre_2843_);
lean_dec_ref_known(v_ns_2834_, 2);
v_ns_2834_ = v_pre_2843_;
goto _start;
}
else
{
lean_object* v___x_2845_; 
lean_dec(v_ns_2834_);
lean_dec_ref(v_givenNameView_2832_);
lean_dec_ref(v_localDecl_2831_);
v___x_2845_ = lean_box(0);
return v___x_2845_;
}
}
else
{
lean_object* v___x_2846_; 
lean_dec(v_ns_2834_);
lean_dec_ref(v_givenNameView_2832_);
v___x_2846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2846_, 0, v_localDecl_2831_);
return v___x_2846_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go___boxed(lean_object* v_localDecl_2847_, lean_object* v_givenNameView_2848_, lean_object* v_fullDeclName_2849_, lean_object* v_ns_2850_){
_start:
{
lean_object* v_res_2851_; 
v_res_2851_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(v_localDecl_2847_, v_givenNameView_2848_, v_fullDeclName_2849_, v_ns_2850_);
lean_dec(v_fullDeclName_2849_);
return v_res_2851_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__0(lean_object* v_localDecl_2852_, lean_object* v_givenName_2853_){
_start:
{
lean_object* v___x_2854_; uint8_t v___x_2855_; 
v___x_2854_ = l_Lean_LocalDecl_userName(v_localDecl_2852_);
v___x_2855_ = lean_name_eq(v___x_2854_, v_givenName_2853_);
lean_dec(v___x_2854_);
if (v___x_2855_ == 0)
{
lean_object* v___x_2856_; 
lean_dec_ref(v_localDecl_2852_);
v___x_2856_ = lean_box(0);
return v___x_2856_;
}
else
{
lean_object* v___x_2857_; 
v___x_2857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2857_, 0, v_localDecl_2852_);
return v___x_2857_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__0___boxed(lean_object* v_localDecl_2858_, lean_object* v_givenName_2859_){
_start:
{
lean_object* v_res_2860_; 
v_res_2860_ = l_Lean_resolveLocalNameCore___redArg___lam__0(v_localDecl_2858_, v_givenName_2859_);
lean_dec(v_givenName_2859_);
return v_res_2860_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__1(lean_object* v_matchLocalDecl_x3f_2861_, lean_object* v_givenName_2862_, lean_object* v___f_2863_, lean_object* v_auxDeclToFullName_2864_, lean_object* v_currNamespace_2865_, lean_object* v_givenNameView_2866_, lean_object* v_x_2867_){
_start:
{
if (lean_obj_tag(v_x_2867_) == 0)
{
lean_dec_ref(v_givenNameView_2866_);
lean_dec(v_currNamespace_2865_);
lean_dec(v_auxDeclToFullName_2864_);
lean_dec_ref(v___f_2863_);
lean_dec(v_givenName_2862_);
lean_dec_ref(v_matchLocalDecl_x3f_2861_);
return v_x_2867_;
}
else
{
lean_object* v_val_2868_; uint8_t v___x_2869_; 
v_val_2868_ = lean_ctor_get(v_x_2867_, 0);
v___x_2869_ = l_Lean_LocalDecl_isAuxDecl(v_val_2868_);
if (v___x_2869_ == 0)
{
lean_object* v___x_2870_; 
lean_inc(v_val_2868_);
lean_dec_ref_known(v_x_2867_, 1);
lean_dec_ref(v_givenNameView_2866_);
lean_dec(v_currNamespace_2865_);
lean_dec(v_auxDeclToFullName_2864_);
lean_dec_ref(v___f_2863_);
v___x_2870_ = lean_apply_2(v_matchLocalDecl_x3f_2861_, v_val_2868_, v_givenName_2862_);
return v___x_2870_;
}
else
{
lean_object* v___x_2871_; lean_object* v___x_2872_; 
v___x_2871_ = l_Lean_LocalDecl_fvarId(v_val_2868_);
v___x_2872_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_2863_, v_auxDeclToFullName_2864_, v___x_2871_);
if (lean_obj_tag(v___x_2872_) == 1)
{
lean_object* v_val_2873_; lean_object* v_fullDeclView_2874_; lean_object* v_name_2875_; lean_object* v_imported_2876_; lean_object* v_ctx_2877_; lean_object* v_scopes_2878_; lean_object* v___x_2880_; uint8_t v_isShared_2881_; uint8_t v_isSharedCheck_2898_; 
lean_dec(v_givenName_2862_);
lean_dec_ref(v_matchLocalDecl_x3f_2861_);
v_val_2873_ = lean_ctor_get(v___x_2872_, 0);
lean_inc(v_val_2873_);
lean_dec_ref_known(v___x_2872_, 1);
v_fullDeclView_2874_ = l_Lean_extractMacroScopes(v_val_2873_);
v_name_2875_ = lean_ctor_get(v_fullDeclView_2874_, 0);
v_imported_2876_ = lean_ctor_get(v_fullDeclView_2874_, 1);
v_ctx_2877_ = lean_ctor_get(v_fullDeclView_2874_, 2);
v_scopes_2878_ = lean_ctor_get(v_fullDeclView_2874_, 3);
v_isSharedCheck_2898_ = !lean_is_exclusive(v_fullDeclView_2874_);
if (v_isSharedCheck_2898_ == 0)
{
v___x_2880_ = v_fullDeclView_2874_;
v_isShared_2881_ = v_isSharedCheck_2898_;
goto v_resetjp_2879_;
}
else
{
lean_inc(v_scopes_2878_);
lean_inc(v_ctx_2877_);
lean_inc(v_imported_2876_);
lean_inc(v_name_2875_);
lean_dec(v_fullDeclView_2874_);
v___x_2880_ = lean_box(0);
v_isShared_2881_ = v_isSharedCheck_2898_;
goto v_resetjp_2879_;
}
v_resetjp_2879_:
{
lean_object* v___y_2883_; lean_object* v___x_2896_; 
lean_inc(v_name_2875_);
v___x_2896_ = l_Lean_privateToUserName_x3f(v_name_2875_);
if (lean_obj_tag(v___x_2896_) == 0)
{
v___y_2883_ = v_name_2875_;
goto v___jp_2882_;
}
else
{
lean_object* v_val_2897_; 
lean_dec(v_name_2875_);
v_val_2897_ = lean_ctor_get(v___x_2896_, 0);
lean_inc(v_val_2897_);
lean_dec_ref_known(v___x_2896_, 1);
v___y_2883_ = v_val_2897_;
goto v___jp_2882_;
}
v___jp_2882_:
{
lean_object* v_fullDeclView_2885_; 
if (v_isShared_2881_ == 0)
{
lean_ctor_set(v___x_2880_, 0, v___y_2883_);
v_fullDeclView_2885_ = v___x_2880_;
goto v_reusejp_2884_;
}
else
{
lean_object* v_reuseFailAlloc_2895_; 
v_reuseFailAlloc_2895_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2895_, 0, v___y_2883_);
lean_ctor_set(v_reuseFailAlloc_2895_, 1, v_imported_2876_);
lean_ctor_set(v_reuseFailAlloc_2895_, 2, v_ctx_2877_);
lean_ctor_set(v_reuseFailAlloc_2895_, 3, v_scopes_2878_);
v_fullDeclView_2885_ = v_reuseFailAlloc_2895_;
goto v_reusejp_2884_;
}
v_reusejp_2884_:
{
lean_object* v_fullDeclName_2886_; uint8_t v___x_2887_; 
lean_inc_ref(v_fullDeclView_2885_);
v_fullDeclName_2886_ = l_Lean_MacroScopesView_review(v_fullDeclView_2885_);
v___x_2887_ = l_Lean_Name_isPrefixOf(v_currNamespace_2865_, v_fullDeclName_2886_);
if (v___x_2887_ == 0)
{
lean_object* v___x_2888_; 
lean_inc(v_val_2868_);
lean_dec_ref(v_fullDeclView_2885_);
lean_dec_ref_known(v_x_2867_, 1);
v___x_2888_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(v_val_2868_, v_givenNameView_2866_, v_fullDeclName_2886_, v_currNamespace_2865_);
lean_dec(v_fullDeclName_2886_);
return v___x_2888_;
}
else
{
lean_object* v___x_2889_; lean_object* v_localDeclNameView_2890_; uint8_t v___x_2891_; 
lean_dec(v_fullDeclName_2886_);
lean_dec(v_currNamespace_2865_);
v___x_2889_ = l_Lean_LocalDecl_userName(v_val_2868_);
v_localDeclNameView_2890_ = l_Lean_extractMacroScopes(v___x_2889_);
v___x_2891_ = l_Lean_MacroScopesView_isSuffixOf(v_localDeclNameView_2890_, v_givenNameView_2866_);
lean_dec_ref(v_localDeclNameView_2890_);
if (v___x_2891_ == 0)
{
lean_object* v___x_2892_; 
lean_dec_ref(v_fullDeclView_2885_);
lean_dec_ref_known(v_x_2867_, 1);
lean_dec_ref(v_givenNameView_2866_);
v___x_2892_ = lean_box(0);
return v___x_2892_;
}
else
{
uint8_t v___x_2893_; 
v___x_2893_ = l_Lean_MacroScopesView_isSuffixOf(v_givenNameView_2866_, v_fullDeclView_2885_);
lean_dec_ref(v_fullDeclView_2885_);
lean_dec_ref(v_givenNameView_2866_);
if (v___x_2893_ == 0)
{
lean_object* v___x_2894_; 
lean_dec_ref_known(v_x_2867_, 1);
v___x_2894_ = lean_box(0);
return v___x_2894_;
}
else
{
return v_x_2867_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2899_; 
lean_inc(v_val_2868_);
lean_dec(v___x_2872_);
lean_dec_ref_known(v_x_2867_, 1);
lean_dec_ref(v_givenNameView_2866_);
lean_dec(v_currNamespace_2865_);
v___x_2899_ = lean_apply_2(v_matchLocalDecl_x3f_2861_, v_val_2868_, v_givenName_2862_);
return v___x_2899_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__2(lean_object* v_localDecl_x3f_2900_, lean_object* v_matchLocalDecl_x3f_2901_, lean_object* v_givenName_2902_, lean_object* v_x_2903_){
_start:
{
if (lean_obj_tag(v_x_2903_) == 0)
{
lean_dec(v_givenName_2902_);
lean_dec_ref(v_matchLocalDecl_x3f_2901_);
return v_x_2903_;
}
else
{
lean_object* v_val_2904_; uint8_t v___x_2905_; 
v_val_2904_ = lean_ctor_get(v_x_2903_, 0);
lean_inc(v_val_2904_);
lean_dec_ref_known(v_x_2903_, 1);
v___x_2905_ = l_Lean_LocalDecl_isAuxDecl(v_val_2904_);
if (v___x_2905_ == 0)
{
lean_dec(v_val_2904_);
lean_dec(v_givenName_2902_);
lean_dec_ref(v_matchLocalDecl_x3f_2901_);
lean_inc(v_localDecl_x3f_2900_);
return v_localDecl_x3f_2900_;
}
else
{
lean_object* v___x_2906_; 
v___x_2906_ = lean_apply_2(v_matchLocalDecl_x3f_2901_, v_val_2904_, v_givenName_2902_);
return v___x_2906_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__2___boxed(lean_object* v_localDecl_x3f_2907_, lean_object* v_matchLocalDecl_x3f_2908_, lean_object* v_givenName_2909_, lean_object* v_x_2910_){
_start:
{
lean_object* v_res_2911_; 
v_res_2911_ = l_Lean_resolveLocalNameCore___redArg___lam__2(v_localDecl_x3f_2907_, v_matchLocalDecl_x3f_2908_, v_givenName_2909_, v_x_2910_);
lean_dec(v_localDecl_x3f_2907_);
return v_res_2911_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3(lean_object* v_matchLocalDecl_x3f_2931_, lean_object* v___f_2932_, lean_object* v_auxDeclToFullName_2933_, lean_object* v_currNamespace_2934_, lean_object* v_decls_2935_, lean_object* v_givenNameView_2936_){
_start:
{
lean_object* v_givenName_2937_; lean_object* v___f_2938_; lean_object* v___x_2939_; lean_object* v_localDecl_x3f_2940_; 
lean_inc_ref(v_givenNameView_2936_);
v_givenName_2937_ = l_Lean_MacroScopesView_review(v_givenNameView_2936_);
lean_inc(v_givenName_2937_);
lean_inc_ref(v_matchLocalDecl_x3f_2931_);
v___f_2938_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2938_, 0, v_matchLocalDecl_x3f_2931_);
lean_closure_set(v___f_2938_, 1, v_givenName_2937_);
lean_closure_set(v___f_2938_, 2, v___f_2932_);
lean_closure_set(v___f_2938_, 3, v_auxDeclToFullName_2933_);
lean_closure_set(v___f_2938_, 4, v_currNamespace_2934_);
lean_closure_set(v___f_2938_, 5, v_givenNameView_2936_);
v___x_2939_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9));
lean_inc_ref(v_decls_2935_);
v_localDecl_x3f_2940_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v___x_2939_, v_decls_2935_, v___f_2938_);
if (lean_obj_tag(v_localDecl_x3f_2940_) == 0)
{
lean_object* v___f_2941_; lean_object* v___x_2942_; 
v___f_2941_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2941_, 0, v_localDecl_x3f_2940_);
lean_closure_set(v___f_2941_, 1, v_matchLocalDecl_x3f_2931_);
lean_closure_set(v___f_2941_, 2, v_givenName_2937_);
v___x_2942_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v___x_2939_, v_decls_2935_, v___f_2941_);
return v___x_2942_;
}
else
{
lean_dec(v_givenName_2937_);
lean_dec_ref(v_decls_2935_);
lean_dec_ref(v_matchLocalDecl_x3f_2931_);
return v_localDecl_x3f_2940_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__4(lean_object* v_view_2943_, lean_object* v_matchLocalDecl_x3f_2944_, lean_object* v___f_2945_, lean_object* v_auxDeclToFullName_2946_, lean_object* v_decls_2947_, lean_object* v_inst_2948_, lean_object* v_inst_2949_, lean_object* v_inst_2950_, lean_object* v_inst_2951_, lean_object* v_inst_2952_, lean_object* v_inst_2953_, lean_object* v_currNamespace_2954_){
_start:
{
lean_object* v_name_2955_; lean_object* v_findLocalDecl_x3f_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; 
v_name_2955_ = lean_ctor_get(v_view_2943_, 0);
lean_inc(v_name_2955_);
v_findLocalDecl_x3f_2956_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__3), 6, 5);
lean_closure_set(v_findLocalDecl_x3f_2956_, 0, v_matchLocalDecl_x3f_2944_);
lean_closure_set(v_findLocalDecl_x3f_2956_, 1, v___f_2945_);
lean_closure_set(v_findLocalDecl_x3f_2956_, 2, v_auxDeclToFullName_2946_);
lean_closure_set(v_findLocalDecl_x3f_2956_, 3, v_currNamespace_2954_);
lean_closure_set(v_findLocalDecl_x3f_2956_, 4, v_decls_2947_);
v___x_2957_ = lean_box(0);
v___x_2958_ = lean_box(0);
v___x_2959_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(v_inst_2948_, v_inst_2949_, v_inst_2950_, v_inst_2951_, v_inst_2952_, v_inst_2953_, v_view_2943_, v_findLocalDecl_x3f_2956_, v_name_2955_, v___x_2957_, v___x_2958_);
return v___x_2959_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg(lean_object* v_inst_2962_, lean_object* v_inst_2963_, lean_object* v_inst_2964_, lean_object* v_inst_2965_, lean_object* v_inst_2966_, lean_object* v_inst_2967_, lean_object* v_view_2968_, lean_object* v_decls_2969_, lean_object* v_auxDeclToFullName_2970_){
_start:
{
lean_object* v_toBind_2971_; lean_object* v_getCurrNamespace_2972_; lean_object* v___f_2973_; lean_object* v_matchLocalDecl_x3f_2974_; lean_object* v___f_2975_; lean_object* v___x_2976_; 
v_toBind_2971_ = lean_ctor_get(v_inst_2962_, 1);
lean_inc(v_toBind_2971_);
v_getCurrNamespace_2972_ = lean_ctor_get(v_inst_2963_, 0);
lean_inc(v_getCurrNamespace_2972_);
v___f_2973_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___closed__0));
v_matchLocalDecl_x3f_2974_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___closed__1));
v___f_2975_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__4), 12, 11);
lean_closure_set(v___f_2975_, 0, v_view_2968_);
lean_closure_set(v___f_2975_, 1, v_matchLocalDecl_x3f_2974_);
lean_closure_set(v___f_2975_, 2, v___f_2973_);
lean_closure_set(v___f_2975_, 3, v_auxDeclToFullName_2970_);
lean_closure_set(v___f_2975_, 4, v_decls_2969_);
lean_closure_set(v___f_2975_, 5, v_inst_2962_);
lean_closure_set(v___f_2975_, 6, v_inst_2963_);
lean_closure_set(v___f_2975_, 7, v_inst_2964_);
lean_closure_set(v___f_2975_, 8, v_inst_2965_);
lean_closure_set(v___f_2975_, 9, v_inst_2966_);
lean_closure_set(v___f_2975_, 10, v_inst_2967_);
v___x_2976_ = lean_apply_4(v_toBind_2971_, lean_box(0), lean_box(0), v_getCurrNamespace_2972_, v___f_2975_);
return v___x_2976_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore(lean_object* v_m_2977_, lean_object* v_inst_2978_, lean_object* v_inst_2979_, lean_object* v_inst_2980_, lean_object* v_inst_2981_, lean_object* v_inst_2982_, lean_object* v_inst_2983_, lean_object* v_view_2984_, lean_object* v_decls_2985_, lean_object* v_auxDeclToFullName_2986_){
_start:
{
lean_object* v___x_2987_; 
v___x_2987_ = l_Lean_resolveLocalNameCore___redArg(v_inst_2978_, v_inst_2979_, v_inst_2980_, v_inst_2981_, v_inst_2982_, v_inst_2983_, v_view_2984_, v_decls_2985_, v_auxDeclToFullName_2986_);
return v___x_2987_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___redArg___lam__0(lean_object* v_n_2988_, lean_object* v_inst_2989_, lean_object* v_inst_2990_, lean_object* v_inst_2991_, lean_object* v_inst_2992_, lean_object* v_inst_2993_, lean_object* v_inst_2994_, lean_object* v_lctx_2995_){
_start:
{
lean_object* v_decls_2996_; lean_object* v_auxDeclToFullName_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; 
v_decls_2996_ = lean_ctor_get(v_lctx_2995_, 1);
lean_inc_ref(v_decls_2996_);
v_auxDeclToFullName_2997_ = lean_ctor_get(v_lctx_2995_, 2);
lean_inc(v_auxDeclToFullName_2997_);
lean_dec_ref(v_lctx_2995_);
v___x_2998_ = l_Lean_extractMacroScopes(v_n_2988_);
v___x_2999_ = l_Lean_resolveLocalNameCore___redArg(v_inst_2989_, v_inst_2990_, v_inst_2991_, v_inst_2992_, v_inst_2993_, v_inst_2994_, v___x_2998_, v_decls_2996_, v_auxDeclToFullName_2997_);
return v___x_2999_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___redArg(lean_object* v_inst_3000_, lean_object* v_inst_3001_, lean_object* v_inst_3002_, lean_object* v_inst_3003_, lean_object* v_inst_3004_, lean_object* v_inst_3005_, lean_object* v_inst_3006_, lean_object* v_n_3007_){
_start:
{
lean_object* v_toBind_3008_; lean_object* v___f_3009_; lean_object* v___x_3010_; 
v_toBind_3008_ = lean_ctor_get(v_inst_3000_, 1);
lean_inc(v_toBind_3008_);
v___f_3009_ = lean_alloc_closure((void*)(l_Lean_resolveLocalName___redArg___lam__0), 8, 7);
lean_closure_set(v___f_3009_, 0, v_n_3007_);
lean_closure_set(v___f_3009_, 1, v_inst_3000_);
lean_closure_set(v___f_3009_, 2, v_inst_3001_);
lean_closure_set(v___f_3009_, 3, v_inst_3002_);
lean_closure_set(v___f_3009_, 4, v_inst_3003_);
lean_closure_set(v___f_3009_, 5, v_inst_3004_);
lean_closure_set(v___f_3009_, 6, v_inst_3005_);
v___x_3010_ = lean_apply_4(v_toBind_3008_, lean_box(0), lean_box(0), v_inst_3006_, v___f_3009_);
return v___x_3010_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName(lean_object* v_m_3011_, lean_object* v_inst_3012_, lean_object* v_inst_3013_, lean_object* v_inst_3014_, lean_object* v_inst_3015_, lean_object* v_inst_3016_, lean_object* v_inst_3017_, lean_object* v_inst_3018_, lean_object* v_n_3019_){
_start:
{
lean_object* v___x_3020_; 
v___x_3020_ = l_Lean_resolveLocalName___redArg(v_inst_3012_, v_inst_3013_, v_inst_3014_, v_inst_3015_, v_inst_3016_, v_inst_3017_, v_inst_3018_, v_n_3019_);
return v___x_3020_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0(lean_object* v_toPure_3021_, uint8_t v_____do__lift_3022_){
_start:
{
lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; 
v___x_3023_ = lean_box(v_____do__lift_3022_);
v___x_3024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3024_, 0, v___x_3023_);
v___x_3025_ = lean_apply_2(v_toPure_3021_, lean_box(0), v___x_3024_);
return v___x_3025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0___boxed(lean_object* v_toPure_3026_, lean_object* v_____do__lift_3027_){
_start:
{
uint8_t v_____do__lift_1060__boxed_3028_; lean_object* v_res_3029_; 
v_____do__lift_1060__boxed_3028_ = lean_unbox(v_____do__lift_3027_);
v_res_3029_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0(v_toPure_3026_, v_____do__lift_1060__boxed_3028_);
return v_res_3029_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__1(lean_object* v_toPure_3030_, lean_object* v___y_3031_, lean_object* v_____do__lift_3032_){
_start:
{
if (lean_obj_tag(v_____do__lift_3032_) == 0)
{
lean_object* v___x_3033_; lean_object* v___x_3034_; 
lean_dec(v___y_3031_);
v___x_3033_ = lean_box(0);
v___x_3034_ = lean_apply_2(v_toPure_3030_, lean_box(0), v___x_3033_);
return v___x_3034_;
}
else
{
lean_object* v___x_3036_; uint8_t v_isShared_3037_; uint8_t v_isSharedCheck_3042_; 
v_isSharedCheck_3042_ = !lean_is_exclusive(v_____do__lift_3032_);
if (v_isSharedCheck_3042_ == 0)
{
lean_object* v_unused_3043_; 
v_unused_3043_ = lean_ctor_get(v_____do__lift_3032_, 0);
lean_dec(v_unused_3043_);
v___x_3036_ = v_____do__lift_3032_;
v_isShared_3037_ = v_isSharedCheck_3042_;
goto v_resetjp_3035_;
}
else
{
lean_dec(v_____do__lift_3032_);
v___x_3036_ = lean_box(0);
v_isShared_3037_ = v_isSharedCheck_3042_;
goto v_resetjp_3035_;
}
v_resetjp_3035_:
{
lean_object* v___x_3039_; 
if (v_isShared_3037_ == 0)
{
lean_ctor_set(v___x_3036_, 0, v___y_3031_);
v___x_3039_ = v___x_3036_;
goto v_reusejp_3038_;
}
else
{
lean_object* v_reuseFailAlloc_3041_; 
v_reuseFailAlloc_3041_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3041_, 0, v___y_3031_);
v___x_3039_ = v_reuseFailAlloc_3041_;
goto v_reusejp_3038_;
}
v_reusejp_3038_:
{
lean_object* v___x_3040_; 
v___x_3040_ = lean_apply_2(v_toPure_3030_, lean_box(0), v___x_3039_);
return v___x_3040_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2(lean_object* v_toPure_3046_, lean_object* v_toBind_3047_, lean_object* v___f_3048_, lean_object* v_____do__lift_3049_){
_start:
{
if (lean_obj_tag(v_____do__lift_3049_) == 0)
{
lean_object* v___x_3050_; lean_object* v___x_3051_; 
lean_dec(v___f_3048_);
lean_dec(v_toBind_3047_);
v___x_3050_ = lean_box(0);
v___x_3051_ = lean_apply_2(v_toPure_3046_, lean_box(0), v___x_3050_);
return v___x_3051_;
}
else
{
lean_object* v_val_3052_; uint8_t v___x_3053_; 
v_val_3052_ = lean_ctor_get(v_____do__lift_3049_, 0);
v___x_3053_ = lean_unbox(v_val_3052_);
if (v___x_3053_ == 0)
{
lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; 
v___x_3054_ = lean_box(0);
v___x_3055_ = lean_apply_2(v_toPure_3046_, lean_box(0), v___x_3054_);
v___x_3056_ = lean_apply_4(v_toBind_3047_, lean_box(0), lean_box(0), v___x_3055_, v___f_3048_);
return v___x_3056_;
}
else
{
lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; 
v___x_3057_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0));
v___x_3058_ = lean_apply_2(v_toPure_3046_, lean_box(0), v___x_3057_);
v___x_3059_ = lean_apply_4(v_toBind_3047_, lean_box(0), lean_box(0), v___x_3058_, v___f_3048_);
return v___x_3059_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___boxed(lean_object* v_toPure_3060_, lean_object* v_toBind_3061_, lean_object* v___f_3062_, lean_object* v_____do__lift_3063_){
_start:
{
lean_object* v_res_3064_; 
v_res_3064_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2(v_toPure_3060_, v_toBind_3061_, v___f_3062_, v_____do__lift_3063_);
lean_dec(v_____do__lift_3063_);
return v_res_3064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3(lean_object* v_toPure_3065_, lean_object* v_filter_3066_, lean_object* v___y_3067_, lean_object* v_toBind_3068_, lean_object* v___f_3069_, lean_object* v___f_3070_, lean_object* v_____do__lift_3071_){
_start:
{
if (lean_obj_tag(v_____do__lift_3071_) == 0)
{
lean_object* v___x_3072_; lean_object* v___x_3073_; 
lean_dec(v___f_3070_);
lean_dec(v___f_3069_);
lean_dec(v_toBind_3068_);
lean_dec(v___y_3067_);
lean_dec(v_filter_3066_);
v___x_3072_ = lean_box(0);
v___x_3073_ = lean_apply_2(v_toPure_3065_, lean_box(0), v___x_3072_);
return v___x_3073_;
}
else
{
lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; 
lean_dec(v_toPure_3065_);
v___x_3074_ = lean_apply_1(v_filter_3066_, v___y_3067_);
lean_inc(v_toBind_3068_);
v___x_3075_ = lean_apply_4(v_toBind_3068_, lean_box(0), lean_box(0), v___x_3074_, v___f_3069_);
v___x_3076_ = lean_apply_4(v_toBind_3068_, lean_box(0), lean_box(0), v___x_3075_, v___f_3070_);
return v___x_3076_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3___boxed(lean_object* v_toPure_3077_, lean_object* v_filter_3078_, lean_object* v___y_3079_, lean_object* v_toBind_3080_, lean_object* v___f_3081_, lean_object* v___f_3082_, lean_object* v_____do__lift_3083_){
_start:
{
lean_object* v_res_3084_; 
v_res_3084_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3(v_toPure_3077_, v_filter_3078_, v___y_3079_, v_toBind_3080_, v___f_3081_, v___f_3082_, v_____do__lift_3083_);
lean_dec(v_____do__lift_3083_);
return v_res_3084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4(lean_object* v_toPure_3085_, lean_object* v_n_u2080_3086_, lean_object* v_toBind_3087_, lean_object* v___f_3088_, lean_object* v_____do__lift_3089_){
_start:
{
if (lean_obj_tag(v_____do__lift_3089_) == 0)
{
lean_object* v___x_3093_; lean_object* v___x_3094_; 
lean_dec(v___f_3088_);
lean_dec(v_toBind_3087_);
v___x_3093_ = lean_box(0);
v___x_3094_ = lean_apply_2(v_toPure_3085_, lean_box(0), v___x_3093_);
return v___x_3094_;
}
else
{
lean_object* v_val_3095_; 
v_val_3095_ = lean_ctor_get(v_____do__lift_3089_, 0);
if (lean_obj_tag(v_val_3095_) == 1)
{
lean_object* v_tail_3096_; 
v_tail_3096_ = lean_ctor_get(v_val_3095_, 1);
if (lean_obj_tag(v_tail_3096_) == 0)
{
lean_object* v_head_3097_; lean_object* v_fst_3098_; uint8_t v___x_3099_; 
v_head_3097_ = lean_ctor_get(v_val_3095_, 0);
v_fst_3098_ = lean_ctor_get(v_head_3097_, 0);
v___x_3099_ = lean_name_eq(v_fst_3098_, v_n_u2080_3086_);
if (v___x_3099_ == 0)
{
lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; 
v___x_3100_ = lean_box(0);
v___x_3101_ = lean_apply_2(v_toPure_3085_, lean_box(0), v___x_3100_);
v___x_3102_ = lean_apply_4(v_toBind_3087_, lean_box(0), lean_box(0), v___x_3101_, v___f_3088_);
return v___x_3102_;
}
else
{
lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; 
v___x_3103_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0));
v___x_3104_ = lean_apply_2(v_toPure_3085_, lean_box(0), v___x_3103_);
v___x_3105_ = lean_apply_4(v_toBind_3087_, lean_box(0), lean_box(0), v___x_3104_, v___f_3088_);
return v___x_3105_;
}
}
else
{
lean_dec(v___f_3088_);
lean_dec(v_toBind_3087_);
goto v___jp_3090_;
}
}
else
{
lean_dec(v___f_3088_);
lean_dec(v_toBind_3087_);
goto v___jp_3090_;
}
}
v___jp_3090_:
{
lean_object* v___x_3091_; lean_object* v___x_3092_; 
v___x_3091_ = lean_box(0);
v___x_3092_ = lean_apply_2(v_toPure_3085_, lean_box(0), v___x_3091_);
return v___x_3092_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4___boxed(lean_object* v_toPure_3106_, lean_object* v_n_u2080_3107_, lean_object* v_toBind_3108_, lean_object* v___f_3109_, lean_object* v_____do__lift_3110_){
_start:
{
lean_object* v_res_3111_; 
v_res_3111_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4(v_toPure_3106_, v_n_u2080_3107_, v_toBind_3108_, v___f_3109_, v_____do__lift_3110_);
lean_dec(v_____do__lift_3110_);
lean_dec(v_n_u2080_3107_);
return v_res_3111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(lean_object* v_inst_3112_, lean_object* v_inst_3113_, lean_object* v_inst_3114_, lean_object* v_inst_3115_, lean_object* v_inst_3116_, lean_object* v_inst_3117_, lean_object* v_n_u2080_3118_, lean_object* v_filter_3119_, lean_object* v_view_x3f_3120_, lean_object* v_n_3121_){
_start:
{
lean_object* v___f_3122_; lean_object* v___f_3123_; lean_object* v___f_3124_; lean_object* v___f_3125_; lean_object* v___f_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v_toApplicative_3134_; lean_object* v_getEnv_3135_; lean_object* v_modifyEnv_3136_; lean_object* v___x_3138_; uint8_t v_isShared_3139_; uint8_t v_isSharedCheck_3174_; 
lean_inc_ref_n(v_inst_3112_, 8);
v___f_3122_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_3122_, 0, v_inst_3112_);
v___f_3123_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_3123_, 0, v_inst_3112_);
v___f_3124_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__6), 5, 1);
lean_closure_set(v___f_3124_, 0, v_inst_3112_);
v___f_3125_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_3125_, 0, v_inst_3112_);
v___f_3126_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__11), 5, 1);
lean_closure_set(v___f_3126_, 0, v_inst_3112_);
v___x_3127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3127_, 0, v___f_3122_);
lean_ctor_set(v___x_3127_, 1, v___f_3123_);
v___x_3128_ = lean_alloc_closure((void*)(l_OptionT_pure), 4, 2);
lean_closure_set(v___x_3128_, 0, lean_box(0));
lean_closure_set(v___x_3128_, 1, v_inst_3112_);
v___x_3129_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3129_, 0, v___x_3127_);
lean_ctor_set(v___x_3129_, 1, v___x_3128_);
lean_ctor_set(v___x_3129_, 2, v___f_3124_);
lean_ctor_set(v___x_3129_, 3, v___f_3125_);
lean_ctor_set(v___x_3129_, 4, v___f_3126_);
v___x_3130_ = lean_alloc_closure((void*)(l_OptionT_bind), 6, 2);
lean_closure_set(v___x_3130_, 0, lean_box(0));
lean_closure_set(v___x_3130_, 1, v_inst_3112_);
v___x_3131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3131_, 0, v___x_3129_);
lean_ctor_set(v___x_3131_, 1, v___x_3130_);
v___x_3132_ = lean_alloc_closure((void*)(l_OptionT_lift), 4, 2);
lean_closure_set(v___x_3132_, 0, lean_box(0));
lean_closure_set(v___x_3132_, 1, v_inst_3112_);
lean_inc_ref(v___x_3132_);
v___x_3133_ = l_Lean_instMonadResolveNameOfMonadLift___redArg(v___x_3132_, v_inst_3113_);
v_toApplicative_3134_ = lean_ctor_get(v_inst_3112_, 0);
lean_inc_ref(v_toApplicative_3134_);
v_getEnv_3135_ = lean_ctor_get(v_inst_3114_, 0);
v_modifyEnv_3136_ = lean_ctor_get(v_inst_3114_, 1);
v_isSharedCheck_3174_ = !lean_is_exclusive(v_inst_3114_);
if (v_isSharedCheck_3174_ == 0)
{
v___x_3138_ = v_inst_3114_;
v_isShared_3139_ = v_isSharedCheck_3174_;
goto v_resetjp_3137_;
}
else
{
lean_inc(v_modifyEnv_3136_);
lean_inc(v_getEnv_3135_);
lean_dec(v_inst_3114_);
v___x_3138_ = lean_box(0);
v_isShared_3139_ = v_isSharedCheck_3174_;
goto v_resetjp_3137_;
}
v_resetjp_3137_:
{
lean_object* v_toBind_3140_; lean_object* v_toPure_3141_; lean_object* v___f_3142_; lean_object* v___f_3143_; lean_object* v___f_3144_; lean_object* v___x_3145_; lean_object* v___x_3147_; 
v_toBind_3140_ = lean_ctor_get(v_inst_3112_, 1);
lean_inc_n(v_toBind_3140_, 2);
lean_dec_ref(v_inst_3112_);
v_toPure_3141_ = lean_ctor_get(v_toApplicative_3134_, 1);
lean_inc_n(v_toPure_3141_, 3);
lean_dec_ref(v_toApplicative_3134_);
lean_inc_ref(v___x_3132_);
v___f_3142_ = lean_alloc_closure((void*)(l_Lean_instMonadEnvOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3142_, 0, v_modifyEnv_3136_);
lean_closure_set(v___f_3142_, 1, v___x_3132_);
v___f_3143_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3143_, 0, v_toPure_3141_);
v___f_3144_ = lean_alloc_closure((void*)(l_OptionT_lift___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3144_, 0, v_toPure_3141_);
v___x_3145_ = lean_apply_4(v_toBind_3140_, lean_box(0), lean_box(0), v_getEnv_3135_, v___f_3144_);
if (v_isShared_3139_ == 0)
{
lean_ctor_set(v___x_3138_, 1, v___f_3142_);
lean_ctor_set(v___x_3138_, 0, v___x_3145_);
v___x_3147_ = v___x_3138_;
goto v_reusejp_3146_;
}
else
{
lean_object* v_reuseFailAlloc_3173_; 
v_reuseFailAlloc_3173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3173_, 0, v___x_3145_);
lean_ctor_set(v_reuseFailAlloc_3173_, 1, v___f_3142_);
v___x_3147_ = v_reuseFailAlloc_3173_;
goto v_reusejp_3146_;
}
v_reusejp_3146_:
{
lean_object* v___x_3148_; lean_object* v___x_3149_; lean_object* v___f_3150_; lean_object* v___y_3152_; 
lean_inc_ref_n(v___x_3132_, 2);
v___x_3148_ = l_Lean_instMonadOptionsOfMonadLift___redArg(v___x_3132_, v_inst_3115_);
v___x_3149_ = l_Lean_instMonadLogOfMonadLift___redArg(v___x_3132_, v_inst_3116_);
v___f_3150_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3150_, 0, v_inst_3117_);
lean_closure_set(v___f_3150_, 1, v___x_3132_);
if (lean_obj_tag(v_view_x3f_3120_) == 1)
{
lean_object* v_val_3160_; lean_object* v_imported_3161_; lean_object* v_ctx_3162_; lean_object* v_scopes_3163_; lean_object* v___x_3165_; uint8_t v_isShared_3166_; uint8_t v_isSharedCheck_3171_; 
v_val_3160_ = lean_ctor_get(v_view_x3f_3120_, 0);
lean_inc(v_val_3160_);
lean_dec_ref_known(v_view_x3f_3120_, 1);
v_imported_3161_ = lean_ctor_get(v_val_3160_, 1);
v_ctx_3162_ = lean_ctor_get(v_val_3160_, 2);
v_scopes_3163_ = lean_ctor_get(v_val_3160_, 3);
v_isSharedCheck_3171_ = !lean_is_exclusive(v_val_3160_);
if (v_isSharedCheck_3171_ == 0)
{
lean_object* v_unused_3172_; 
v_unused_3172_ = lean_ctor_get(v_val_3160_, 0);
lean_dec(v_unused_3172_);
v___x_3165_ = v_val_3160_;
v_isShared_3166_ = v_isSharedCheck_3171_;
goto v_resetjp_3164_;
}
else
{
lean_inc(v_scopes_3163_);
lean_inc(v_ctx_3162_);
lean_inc(v_imported_3161_);
lean_dec(v_val_3160_);
v___x_3165_ = lean_box(0);
v_isShared_3166_ = v_isSharedCheck_3171_;
goto v_resetjp_3164_;
}
v_resetjp_3164_:
{
lean_object* v___x_3168_; 
if (v_isShared_3166_ == 0)
{
lean_ctor_set(v___x_3165_, 0, v_n_3121_);
v___x_3168_ = v___x_3165_;
goto v_reusejp_3167_;
}
else
{
lean_object* v_reuseFailAlloc_3170_; 
v_reuseFailAlloc_3170_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3170_, 0, v_n_3121_);
lean_ctor_set(v_reuseFailAlloc_3170_, 1, v_imported_3161_);
lean_ctor_set(v_reuseFailAlloc_3170_, 2, v_ctx_3162_);
lean_ctor_set(v_reuseFailAlloc_3170_, 3, v_scopes_3163_);
v___x_3168_ = v_reuseFailAlloc_3170_;
goto v_reusejp_3167_;
}
v_reusejp_3167_:
{
lean_object* v___x_3169_; 
v___x_3169_ = l_Lean_MacroScopesView_review(v___x_3168_);
v___y_3152_ = v___x_3169_;
goto v___jp_3151_;
}
}
}
else
{
lean_dec(v_view_x3f_3120_);
v___y_3152_ = v_n_3121_;
goto v___jp_3151_;
}
v___jp_3151_:
{
lean_object* v___f_3153_; lean_object* v___f_3154_; lean_object* v___f_3155_; lean_object* v___f_3156_; uint8_t v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; 
lean_inc_n(v___y_3152_, 2);
lean_inc_n(v_toPure_3141_, 3);
v___f_3153_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3153_, 0, v_toPure_3141_);
lean_closure_set(v___f_3153_, 1, v___y_3152_);
lean_inc_n(v_toBind_3140_, 3);
v___f_3154_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_3154_, 0, v_toPure_3141_);
lean_closure_set(v___f_3154_, 1, v_toBind_3140_);
lean_closure_set(v___f_3154_, 2, v___f_3153_);
v___f_3155_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3___boxed), 7, 6);
lean_closure_set(v___f_3155_, 0, v_toPure_3141_);
lean_closure_set(v___f_3155_, 1, v_filter_3119_);
lean_closure_set(v___f_3155_, 2, v___y_3152_);
lean_closure_set(v___f_3155_, 3, v_toBind_3140_);
lean_closure_set(v___f_3155_, 4, v___f_3143_);
lean_closure_set(v___f_3155_, 5, v___f_3154_);
v___f_3156_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4___boxed), 5, 4);
lean_closure_set(v___f_3156_, 0, v_toPure_3141_);
lean_closure_set(v___f_3156_, 1, v_n_u2080_3118_);
lean_closure_set(v___f_3156_, 2, v_toBind_3140_);
lean_closure_set(v___f_3156_, 3, v___f_3155_);
v___x_3157_ = 0;
v___x_3158_ = l_Lean_resolveGlobalName___redArg(v___x_3131_, v___x_3133_, v___x_3147_, v___x_3148_, v___x_3149_, v___f_3150_, v___y_3152_, v___x_3157_);
v___x_3159_ = lean_apply_4(v_toBind_3140_, lean_box(0), lean_box(0), v___x_3158_, v___f_3156_);
return v___x_3159_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve(lean_object* v_m_3175_, lean_object* v_inst_3176_, lean_object* v_inst_3177_, lean_object* v_inst_3178_, lean_object* v_inst_3179_, lean_object* v_inst_3180_, lean_object* v_inst_3181_, lean_object* v_n_u2080_3182_, lean_object* v_filter_3183_, lean_object* v_view_x3f_3184_, lean_object* v_n_3185_){
_start:
{
lean_object* v___x_3186_; 
v___x_3186_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3176_, v_inst_3177_, v_inst_3178_, v_inst_3179_, v_inst_3180_, v_inst_3181_, v_n_u2080_3182_, v_filter_3183_, v_view_x3f_3184_, v_n_3185_);
return v___x_3186_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__0(lean_object* v_toPure_3187_, lean_object* v_____do__lift_3188_){
_start:
{
if (lean_obj_tag(v_____do__lift_3188_) == 0)
{
lean_object* v___x_3189_; lean_object* v___x_3190_; 
v___x_3189_ = lean_box(0);
v___x_3190_ = lean_apply_2(v_toPure_3187_, lean_box(0), v___x_3189_);
return v___x_3190_;
}
else
{
lean_object* v_val_3191_; lean_object* v___x_3193_; uint8_t v_isShared_3194_; uint8_t v_isSharedCheck_3199_; 
v_val_3191_ = lean_ctor_get(v_____do__lift_3188_, 0);
v_isSharedCheck_3199_ = !lean_is_exclusive(v_____do__lift_3188_);
if (v_isSharedCheck_3199_ == 0)
{
v___x_3193_ = v_____do__lift_3188_;
v_isShared_3194_ = v_isSharedCheck_3199_;
goto v_resetjp_3192_;
}
else
{
lean_inc(v_val_3191_);
lean_dec(v_____do__lift_3188_);
v___x_3193_ = lean_box(0);
v_isShared_3194_ = v_isSharedCheck_3199_;
goto v_resetjp_3192_;
}
v_resetjp_3192_:
{
lean_object* v___x_3196_; 
if (v_isShared_3194_ == 0)
{
v___x_3196_ = v___x_3193_;
goto v_reusejp_3195_;
}
else
{
lean_object* v_reuseFailAlloc_3198_; 
v_reuseFailAlloc_3198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3198_, 0, v_val_3191_);
v___x_3196_ = v_reuseFailAlloc_3198_;
goto v_reusejp_3195_;
}
v_reusejp_3195_:
{
lean_object* v___x_3197_; 
v___x_3197_ = lean_apply_2(v_toPure_3187_, lean_box(0), v___x_3196_);
return v___x_3197_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1(lean_object* v_toPure_3204_, lean_object* v_____x_3205_){
_start:
{
if (lean_obj_tag(v_____x_3205_) == 0)
{
lean_object* v___x_3206_; lean_object* v___x_3207_; 
v___x_3206_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__1));
v___x_3207_ = lean_apply_2(v_toPure_3204_, lean_box(0), v___x_3206_);
return v___x_3207_;
}
else
{
lean_object* v___x_3208_; 
v___x_3208_ = lean_apply_2(v_toPure_3204_, lean_box(0), v_____x_3205_);
return v___x_3208_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__2(lean_object* v_toPure_3209_, lean_object* v_____do__lift_3210_){
_start:
{
if (lean_obj_tag(v_____do__lift_3210_) == 0)
{
lean_object* v___x_3211_; lean_object* v___x_3212_; 
v___x_3211_ = lean_box(0);
v___x_3212_ = lean_apply_2(v_toPure_3209_, lean_box(0), v___x_3211_);
return v___x_3212_;
}
else
{
lean_object* v_val_3213_; lean_object* v___x_3215_; uint8_t v_isShared_3216_; uint8_t v_isSharedCheck_3222_; 
v_val_3213_ = lean_ctor_get(v_____do__lift_3210_, 0);
v_isSharedCheck_3222_ = !lean_is_exclusive(v_____do__lift_3210_);
if (v_isSharedCheck_3222_ == 0)
{
v___x_3215_ = v_____do__lift_3210_;
v_isShared_3216_ = v_isSharedCheck_3222_;
goto v_resetjp_3214_;
}
else
{
lean_inc(v_val_3213_);
lean_dec(v_____do__lift_3210_);
v___x_3215_ = lean_box(0);
v_isShared_3216_ = v_isSharedCheck_3222_;
goto v_resetjp_3214_;
}
v_resetjp_3214_:
{
lean_object* v___x_3217_; lean_object* v___x_3219_; 
v___x_3217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3217_, 0, v_val_3213_);
if (v_isShared_3216_ == 0)
{
lean_ctor_set(v___x_3215_, 0, v___x_3217_);
v___x_3219_ = v___x_3215_;
goto v_reusejp_3218_;
}
else
{
lean_object* v_reuseFailAlloc_3221_; 
v_reuseFailAlloc_3221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3221_, 0, v___x_3217_);
v___x_3219_ = v_reuseFailAlloc_3221_;
goto v_reusejp_3218_;
}
v_reusejp_3218_:
{
lean_object* v___x_3220_; 
v___x_3220_ = lean_apply_2(v_toPure_3209_, lean_box(0), v___x_3219_);
return v___x_3220_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__3(lean_object* v_toPure_3223_, lean_object* v___x_3224_, lean_object* v_____do__lift_3225_){
_start:
{
if (lean_obj_tag(v_____do__lift_3225_) == 0)
{
lean_object* v___x_3226_; 
v___x_3226_ = lean_apply_2(v_toPure_3223_, lean_box(0), v___x_3224_);
return v___x_3226_;
}
else
{
lean_object* v_val_3227_; lean_object* v_fst_3228_; lean_object* v___x_3229_; 
lean_dec(v___x_3224_);
v_val_3227_ = lean_ctor_get(v_____do__lift_3225_, 0);
lean_inc(v_val_3227_);
lean_dec_ref_known(v_____do__lift_3225_, 1);
v_fst_3228_ = lean_ctor_get(v_val_3227_, 0);
lean_inc(v_fst_3228_);
lean_dec(v_val_3227_);
v___x_3229_ = lean_apply_2(v_toPure_3223_, lean_box(0), v_fst_3228_);
return v___x_3229_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__4(lean_object* v_toPure_3230_, lean_object* v_recur_3231_, lean_object* v_it_3232_, lean_object* v_____do__lift_3233_){
_start:
{
if (lean_obj_tag(v_____do__lift_3233_) == 0)
{
lean_object* v___x_3234_; lean_object* v___x_3235_; 
lean_dec(v_it_3232_);
lean_dec(v_recur_3231_);
v___x_3234_ = lean_box(0);
v___x_3235_ = lean_apply_2(v_toPure_3230_, lean_box(0), v___x_3234_);
return v___x_3235_;
}
else
{
lean_object* v_val_3236_; lean_object* v___x_3238_; uint8_t v_isShared_3239_; uint8_t v_isSharedCheck_3247_; 
v_val_3236_ = lean_ctor_get(v_____do__lift_3233_, 0);
v_isSharedCheck_3247_ = !lean_is_exclusive(v_____do__lift_3233_);
if (v_isSharedCheck_3247_ == 0)
{
v___x_3238_ = v_____do__lift_3233_;
v_isShared_3239_ = v_isSharedCheck_3247_;
goto v_resetjp_3237_;
}
else
{
lean_inc(v_val_3236_);
lean_dec(v_____do__lift_3233_);
v___x_3238_ = lean_box(0);
v_isShared_3239_ = v_isSharedCheck_3247_;
goto v_resetjp_3237_;
}
v_resetjp_3237_:
{
if (lean_obj_tag(v_val_3236_) == 0)
{
lean_object* v_a_3240_; lean_object* v___x_3242_; 
lean_dec(v_it_3232_);
lean_dec(v_recur_3231_);
v_a_3240_ = lean_ctor_get(v_val_3236_, 0);
lean_inc(v_a_3240_);
lean_dec_ref_known(v_val_3236_, 1);
if (v_isShared_3239_ == 0)
{
lean_ctor_set(v___x_3238_, 0, v_a_3240_);
v___x_3242_ = v___x_3238_;
goto v_reusejp_3241_;
}
else
{
lean_object* v_reuseFailAlloc_3244_; 
v_reuseFailAlloc_3244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3244_, 0, v_a_3240_);
v___x_3242_ = v_reuseFailAlloc_3244_;
goto v_reusejp_3241_;
}
v_reusejp_3241_:
{
lean_object* v___x_3243_; 
v___x_3243_ = lean_apply_2(v_toPure_3230_, lean_box(0), v___x_3242_);
return v___x_3243_;
}
}
else
{
lean_object* v_a_3245_; lean_object* v___x_3246_; 
lean_del_object(v___x_3238_);
lean_dec(v_toPure_3230_);
v_a_3245_ = lean_ctor_get(v_val_3236_, 0);
lean_inc(v_a_3245_);
lean_dec_ref_known(v_val_3236_, 1);
v___x_3246_ = lean_apply_4(v_recur_3231_, v_it_3232_, v_a_3245_, lean_box(0), lean_box(0));
return v___x_3246_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__5(lean_object* v_toPure_3248_, lean_object* v___x_3249_, lean_object* v___x_3250_, lean_object* v_____do__lift_3251_){
_start:
{
if (lean_obj_tag(v_____do__lift_3251_) == 0)
{
lean_object* v___x_3252_; lean_object* v___x_3253_; 
lean_dec(v___x_3250_);
lean_dec(v___x_3249_);
v___x_3252_ = lean_box(0);
v___x_3253_ = lean_apply_2(v_toPure_3248_, lean_box(0), v___x_3252_);
return v___x_3253_;
}
else
{
lean_object* v_val_3254_; lean_object* v___x_3256_; uint8_t v_isShared_3257_; uint8_t v_isSharedCheck_3285_; 
v_val_3254_ = lean_ctor_get(v_____do__lift_3251_, 0);
v_isSharedCheck_3285_ = !lean_is_exclusive(v_____do__lift_3251_);
if (v_isSharedCheck_3285_ == 0)
{
v___x_3256_ = v_____do__lift_3251_;
v_isShared_3257_ = v_isSharedCheck_3285_;
goto v_resetjp_3255_;
}
else
{
lean_inc(v_val_3254_);
lean_dec(v_____do__lift_3251_);
v___x_3256_ = lean_box(0);
v_isShared_3257_ = v_isSharedCheck_3285_;
goto v_resetjp_3255_;
}
v_resetjp_3255_:
{
if (lean_obj_tag(v_val_3254_) == 0)
{
lean_object* v_a_3258_; lean_object* v___x_3260_; uint8_t v_isShared_3261_; uint8_t v_isSharedCheck_3271_; 
lean_dec(v___x_3250_);
v_a_3258_ = lean_ctor_get(v_val_3254_, 0);
v_isSharedCheck_3271_ = !lean_is_exclusive(v_val_3254_);
if (v_isSharedCheck_3271_ == 0)
{
v___x_3260_ = v_val_3254_;
v_isShared_3261_ = v_isSharedCheck_3271_;
goto v_resetjp_3259_;
}
else
{
lean_inc(v_a_3258_);
lean_dec(v_val_3254_);
v___x_3260_ = lean_box(0);
v_isShared_3261_ = v_isSharedCheck_3271_;
goto v_resetjp_3259_;
}
v_resetjp_3259_:
{
lean_object* v___x_3263_; 
if (v_isShared_3257_ == 0)
{
lean_ctor_set(v___x_3256_, 0, v_a_3258_);
v___x_3263_ = v___x_3256_;
goto v_reusejp_3262_;
}
else
{
lean_object* v_reuseFailAlloc_3270_; 
v_reuseFailAlloc_3270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3270_, 0, v_a_3258_);
v___x_3263_ = v_reuseFailAlloc_3270_;
goto v_reusejp_3262_;
}
v_reusejp_3262_:
{
lean_object* v___x_3264_; lean_object* v___x_3266_; 
v___x_3264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3264_, 0, v___x_3263_);
lean_ctor_set(v___x_3264_, 1, v___x_3249_);
if (v_isShared_3261_ == 0)
{
lean_ctor_set(v___x_3260_, 0, v___x_3264_);
v___x_3266_ = v___x_3260_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3269_; 
v_reuseFailAlloc_3269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3269_, 0, v___x_3264_);
v___x_3266_ = v_reuseFailAlloc_3269_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
lean_object* v___x_3267_; lean_object* v___x_3268_; 
v___x_3267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3267_, 0, v___x_3266_);
v___x_3268_ = lean_apply_2(v_toPure_3248_, lean_box(0), v___x_3267_);
return v___x_3268_;
}
}
}
}
else
{
lean_object* v___x_3273_; uint8_t v_isShared_3274_; uint8_t v_isSharedCheck_3283_; 
v_isSharedCheck_3283_ = !lean_is_exclusive(v_val_3254_);
if (v_isSharedCheck_3283_ == 0)
{
lean_object* v_unused_3284_; 
v_unused_3284_ = lean_ctor_get(v_val_3254_, 0);
lean_dec(v_unused_3284_);
v___x_3273_ = v_val_3254_;
v_isShared_3274_ = v_isSharedCheck_3283_;
goto v_resetjp_3272_;
}
else
{
lean_dec(v_val_3254_);
v___x_3273_ = lean_box(0);
v_isShared_3274_ = v_isSharedCheck_3283_;
goto v_resetjp_3272_;
}
v_resetjp_3272_:
{
lean_object* v___x_3275_; lean_object* v___x_3277_; 
v___x_3275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3275_, 0, v___x_3250_);
lean_ctor_set(v___x_3275_, 1, v___x_3249_);
if (v_isShared_3274_ == 0)
{
lean_ctor_set(v___x_3273_, 0, v___x_3275_);
v___x_3277_ = v___x_3273_;
goto v_reusejp_3276_;
}
else
{
lean_object* v_reuseFailAlloc_3282_; 
v_reuseFailAlloc_3282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3282_, 0, v___x_3275_);
v___x_3277_ = v_reuseFailAlloc_3282_;
goto v_reusejp_3276_;
}
v_reusejp_3276_:
{
lean_object* v___x_3279_; 
if (v_isShared_3257_ == 0)
{
lean_ctor_set(v___x_3256_, 0, v___x_3277_);
v___x_3279_ = v___x_3256_;
goto v_reusejp_3278_;
}
else
{
lean_object* v_reuseFailAlloc_3281_; 
v_reuseFailAlloc_3281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3281_, 0, v___x_3277_);
v___x_3279_ = v_reuseFailAlloc_3281_;
goto v_reusejp_3278_;
}
v_reusejp_3278_:
{
lean_object* v___x_3280_; 
v___x_3280_ = lean_apply_2(v_toPure_3248_, lean_box(0), v___x_3279_);
return v___x_3280_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6(lean_object* v_toPure_3286_, lean_object* v___x_3287_, lean_object* v_inst_3288_, lean_object* v_inst_3289_, lean_object* v_inst_3290_, lean_object* v_inst_3291_, lean_object* v_inst_3292_, lean_object* v_inst_3293_, lean_object* v_n_u2080_3294_, lean_object* v_filter_3295_, lean_object* v_view_x3f_3296_, lean_object* v_toBind_3297_, lean_object* v___f_3298_, lean_object* v___f_3299_, lean_object* v___f_3300_, lean_object* v___x_3301_, lean_object* v_it_3302_, lean_object* v_acc_3303_, lean_object* v_hP_3304_, lean_object* v_recur_3305_){
_start:
{
lean_object* v_it_3307_; lean_object* v_out_3308_; 
switch(lean_obj_tag(v_it_3302_))
{
case 0:
{
lean_object* v___x_3319_; lean_object* v___x_3320_; 
lean_dec(v_recur_3305_);
lean_dec(v___x_3301_);
lean_dec(v___f_3300_);
lean_dec(v___f_3299_);
lean_dec(v___f_3298_);
lean_dec(v_toBind_3297_);
lean_dec(v_view_x3f_3296_);
lean_dec(v_filter_3295_);
lean_dec(v_n_u2080_3294_);
lean_dec(v_inst_3293_);
lean_dec_ref(v_inst_3292_);
lean_dec_ref(v_inst_3291_);
lean_dec_ref(v_inst_3290_);
lean_dec_ref(v_inst_3289_);
lean_dec_ref(v_inst_3288_);
lean_dec(v___x_3287_);
v___x_3319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3319_, 0, v_acc_3303_);
v___x_3320_ = lean_apply_2(v_toPure_3286_, lean_box(0), v___x_3319_);
return v___x_3320_;
}
case 1:
{
lean_object* v_pre_3321_; lean_object* v_str_3322_; lean_object* v___x_3323_; 
v_pre_3321_ = lean_ctor_get(v_it_3302_, 0);
lean_inc(v_pre_3321_);
v_str_3322_ = lean_ctor_get(v_it_3302_, 1);
lean_inc_ref(v_str_3322_);
lean_dec_ref_known(v_it_3302_, 2);
v___x_3323_ = l_Lean_Name_str___override(v___x_3301_, v_str_3322_);
v_it_3307_ = v_pre_3321_;
v_out_3308_ = v___x_3323_;
goto v___jp_3306_;
}
default: 
{
lean_object* v_pre_3324_; lean_object* v_i_3325_; lean_object* v___x_3326_; 
v_pre_3324_ = lean_ctor_get(v_it_3302_, 0);
lean_inc(v_pre_3324_);
v_i_3325_ = lean_ctor_get(v_it_3302_, 1);
lean_inc(v_i_3325_);
lean_dec_ref_known(v_it_3302_, 2);
v___x_3326_ = l_Lean_Name_num___override(v___x_3301_, v_i_3325_);
v_it_3307_ = v_pre_3324_;
v_out_3308_ = v___x_3326_;
goto v___jp_3306_;
}
}
v___jp_3306_:
{
lean_object* v_snd_3309_; lean_object* v___f_3310_; lean_object* v___x_3311_; lean_object* v___f_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; 
v_snd_3309_ = lean_ctor_get(v_acc_3303_, 1);
lean_inc(v_snd_3309_);
lean_dec_ref(v_acc_3303_);
lean_inc(v_toPure_3286_);
v___f_3310_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__4), 4, 3);
lean_closure_set(v___f_3310_, 0, v_toPure_3286_);
lean_closure_set(v___f_3310_, 1, v_recur_3305_);
lean_closure_set(v___f_3310_, 2, v_it_3307_);
v___x_3311_ = l_Lean_Name_appendCore(v_out_3308_, v_snd_3309_);
lean_dec(v_out_3308_);
lean_inc(v___x_3311_);
v___f_3312_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__5), 4, 3);
lean_closure_set(v___f_3312_, 0, v_toPure_3286_);
lean_closure_set(v___f_3312_, 1, v___x_3311_);
lean_closure_set(v___f_3312_, 2, v___x_3287_);
v___x_3313_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3288_, v_inst_3289_, v_inst_3290_, v_inst_3291_, v_inst_3292_, v_inst_3293_, v_n_u2080_3294_, v_filter_3295_, v_view_x3f_3296_, v___x_3311_);
lean_inc_n(v_toBind_3297_, 4);
v___x_3314_ = lean_apply_4(v_toBind_3297_, lean_box(0), lean_box(0), v___x_3313_, v___f_3298_);
v___x_3315_ = lean_apply_4(v_toBind_3297_, lean_box(0), lean_box(0), v___x_3314_, v___f_3299_);
v___x_3316_ = lean_apply_4(v_toBind_3297_, lean_box(0), lean_box(0), v___x_3315_, v___f_3312_);
v___x_3317_ = lean_apply_4(v_toBind_3297_, lean_box(0), lean_box(0), v___x_3316_, v___f_3300_);
v___x_3318_ = lean_apply_4(v_toBind_3297_, lean_box(0), lean_box(0), v___x_3317_, v___f_3310_);
return v___x_3318_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6___boxed(lean_object** _args){
lean_object* v_toPure_3327_ = _args[0];
lean_object* v___x_3328_ = _args[1];
lean_object* v_inst_3329_ = _args[2];
lean_object* v_inst_3330_ = _args[3];
lean_object* v_inst_3331_ = _args[4];
lean_object* v_inst_3332_ = _args[5];
lean_object* v_inst_3333_ = _args[6];
lean_object* v_inst_3334_ = _args[7];
lean_object* v_n_u2080_3335_ = _args[8];
lean_object* v_filter_3336_ = _args[9];
lean_object* v_view_x3f_3337_ = _args[10];
lean_object* v_toBind_3338_ = _args[11];
lean_object* v___f_3339_ = _args[12];
lean_object* v___f_3340_ = _args[13];
lean_object* v___f_3341_ = _args[14];
lean_object* v___x_3342_ = _args[15];
lean_object* v_it_3343_ = _args[16];
lean_object* v_acc_3344_ = _args[17];
lean_object* v_hP_3345_ = _args[18];
lean_object* v_recur_3346_ = _args[19];
_start:
{
lean_object* v_res_3347_; 
v_res_3347_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6(v_toPure_3327_, v___x_3328_, v_inst_3329_, v_inst_3330_, v_inst_3331_, v_inst_3332_, v_inst_3333_, v_inst_3334_, v_n_u2080_3335_, v_filter_3336_, v_view_x3f_3337_, v_toBind_3338_, v___f_3339_, v___f_3340_, v___f_3341_, v___x_3342_, v_it_3343_, v_acc_3344_, v_hP_3345_, v_recur_3346_);
return v_res_3347_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7(lean_object* v_toPure_3351_, lean_object* v_n_3352_, lean_object* v_inst_3353_, lean_object* v_inst_3354_, lean_object* v_inst_3355_, lean_object* v_inst_3356_, lean_object* v_inst_3357_, lean_object* v_inst_3358_, lean_object* v_n_u2080_3359_, lean_object* v_filter_3360_, lean_object* v_view_x3f_3361_, lean_object* v_toBind_3362_, lean_object* v___f_3363_, lean_object* v___f_3364_, lean_object* v___f_3365_, lean_object* v_____do__lift_3366_){
_start:
{
if (lean_obj_tag(v_____do__lift_3366_) == 0)
{
lean_object* v___x_3367_; lean_object* v___x_3368_; 
lean_dec(v___f_3365_);
lean_dec(v___f_3364_);
lean_dec(v___f_3363_);
lean_dec(v_toBind_3362_);
lean_dec(v_view_x3f_3361_);
lean_dec(v_filter_3360_);
lean_dec(v_n_u2080_3359_);
lean_dec(v_inst_3358_);
lean_dec_ref(v_inst_3357_);
lean_dec_ref(v_inst_3356_);
lean_dec_ref(v_inst_3355_);
lean_dec_ref(v_inst_3354_);
lean_dec_ref(v_inst_3353_);
lean_dec(v_n_3352_);
v___x_3367_ = lean_box(0);
v___x_3368_ = lean_apply_2(v_toPure_3351_, lean_box(0), v___x_3367_);
return v___x_3368_;
}
else
{
lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___f_3373_; lean_object* v___f_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; 
v___x_3369_ = l_Lean_privateToUserName(v_n_3352_);
v___x_3370_ = lean_box(0);
v___x_3371_ = l_Lean_Name_revIter(v___x_3369_);
lean_dec(v___x_3369_);
v___x_3372_ = lean_box(0);
lean_inc(v_toPure_3351_);
v___f_3373_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__3), 3, 2);
lean_closure_set(v___f_3373_, 0, v_toPure_3351_);
lean_closure_set(v___f_3373_, 1, v___x_3372_);
lean_inc(v_toBind_3362_);
v___f_3374_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6___boxed), 20, 16);
lean_closure_set(v___f_3374_, 0, v_toPure_3351_);
lean_closure_set(v___f_3374_, 1, v___x_3372_);
lean_closure_set(v___f_3374_, 2, v_inst_3353_);
lean_closure_set(v___f_3374_, 3, v_inst_3354_);
lean_closure_set(v___f_3374_, 4, v_inst_3355_);
lean_closure_set(v___f_3374_, 5, v_inst_3356_);
lean_closure_set(v___f_3374_, 6, v_inst_3357_);
lean_closure_set(v___f_3374_, 7, v_inst_3358_);
lean_closure_set(v___f_3374_, 8, v_n_u2080_3359_);
lean_closure_set(v___f_3374_, 9, v_filter_3360_);
lean_closure_set(v___f_3374_, 10, v_view_x3f_3361_);
lean_closure_set(v___f_3374_, 11, v_toBind_3362_);
lean_closure_set(v___f_3374_, 12, v___f_3363_);
lean_closure_set(v___f_3374_, 13, v___f_3364_);
lean_closure_set(v___f_3374_, 14, v___f_3365_);
lean_closure_set(v___f_3374_, 15, v___x_3370_);
v___x_3375_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___closed__0));
v___x_3376_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_3374_, v___x_3371_, v___x_3375_, lean_box(0));
v___x_3377_ = lean_apply_4(v_toBind_3362_, lean_box(0), lean_box(0), v___x_3376_, v___f_3373_);
return v___x_3377_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___boxed(lean_object* v_toPure_3378_, lean_object* v_n_3379_, lean_object* v_inst_3380_, lean_object* v_inst_3381_, lean_object* v_inst_3382_, lean_object* v_inst_3383_, lean_object* v_inst_3384_, lean_object* v_inst_3385_, lean_object* v_n_u2080_3386_, lean_object* v_filter_3387_, lean_object* v_view_x3f_3388_, lean_object* v_toBind_3389_, lean_object* v___f_3390_, lean_object* v___f_3391_, lean_object* v___f_3392_, lean_object* v_____do__lift_3393_){
_start:
{
lean_object* v_res_3394_; 
v_res_3394_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7(v_toPure_3378_, v_n_3379_, v_inst_3380_, v_inst_3381_, v_inst_3382_, v_inst_3383_, v_inst_3384_, v_inst_3385_, v_n_u2080_3386_, v_filter_3387_, v_view_x3f_3388_, v_toBind_3389_, v___f_3390_, v___f_3391_, v___f_3392_, v_____do__lift_3393_);
lean_dec(v_____do__lift_3393_);
return v_res_3394_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(lean_object* v_inst_3395_, lean_object* v_inst_3396_, lean_object* v_inst_3397_, lean_object* v_inst_3398_, lean_object* v_inst_3399_, lean_object* v_inst_3400_, lean_object* v_n_u2080_3401_, lean_object* v_filter_3402_, lean_object* v_view_x3f_3403_, lean_object* v_n_3404_){
_start:
{
lean_object* v___y_3406_; uint8_t v___x_3415_; 
v___x_3415_ = l_Lean_Name_hasMacroScopes(v_n_3404_);
if (v___x_3415_ == 0)
{
lean_object* v_toApplicative_3416_; lean_object* v_toPure_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; 
v_toApplicative_3416_ = lean_ctor_get(v_inst_3395_, 0);
v_toPure_3417_ = lean_ctor_get(v_toApplicative_3416_, 1);
v___x_3418_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0));
lean_inc(v_toPure_3417_);
v___x_3419_ = lean_apply_2(v_toPure_3417_, lean_box(0), v___x_3418_);
v___y_3406_ = v___x_3419_;
goto v___jp_3405_;
}
else
{
lean_object* v_toApplicative_3420_; lean_object* v_toPure_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; 
v_toApplicative_3420_ = lean_ctor_get(v_inst_3395_, 0);
v_toPure_3421_ = lean_ctor_get(v_toApplicative_3420_, 1);
v___x_3422_ = lean_box(0);
lean_inc(v_toPure_3421_);
v___x_3423_ = lean_apply_2(v_toPure_3421_, lean_box(0), v___x_3422_);
v___y_3406_ = v___x_3423_;
goto v___jp_3405_;
}
v___jp_3405_:
{
lean_object* v_toApplicative_3407_; lean_object* v_toBind_3408_; lean_object* v_toPure_3409_; lean_object* v___f_3410_; lean_object* v___f_3411_; lean_object* v___f_3412_; lean_object* v___f_3413_; lean_object* v___x_3414_; 
v_toApplicative_3407_ = lean_ctor_get(v_inst_3395_, 0);
v_toBind_3408_ = lean_ctor_get(v_inst_3395_, 1);
lean_inc_n(v_toBind_3408_, 2);
v_toPure_3409_ = lean_ctor_get(v_toApplicative_3407_, 1);
lean_inc_n(v_toPure_3409_, 4);
v___f_3410_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3410_, 0, v_toPure_3409_);
v___f_3411_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1), 2, 1);
lean_closure_set(v___f_3411_, 0, v_toPure_3409_);
v___f_3412_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3412_, 0, v_toPure_3409_);
v___f_3413_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___boxed), 16, 15);
lean_closure_set(v___f_3413_, 0, v_toPure_3409_);
lean_closure_set(v___f_3413_, 1, v_n_3404_);
lean_closure_set(v___f_3413_, 2, v_inst_3395_);
lean_closure_set(v___f_3413_, 3, v_inst_3396_);
lean_closure_set(v___f_3413_, 4, v_inst_3397_);
lean_closure_set(v___f_3413_, 5, v_inst_3398_);
lean_closure_set(v___f_3413_, 6, v_inst_3399_);
lean_closure_set(v___f_3413_, 7, v_inst_3400_);
lean_closure_set(v___f_3413_, 8, v_n_u2080_3401_);
lean_closure_set(v___f_3413_, 9, v_filter_3402_);
lean_closure_set(v___f_3413_, 10, v_view_x3f_3403_);
lean_closure_set(v___f_3413_, 11, v_toBind_3408_);
lean_closure_set(v___f_3413_, 12, v___f_3412_);
lean_closure_set(v___f_3413_, 13, v___f_3411_);
lean_closure_set(v___f_3413_, 14, v___f_3410_);
v___x_3414_ = lean_apply_4(v_toBind_3408_, lean_box(0), lean_box(0), v___y_3406_, v___f_3413_);
return v___x_3414_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore(lean_object* v_m_3424_, lean_object* v_inst_3425_, lean_object* v_inst_3426_, lean_object* v_inst_3427_, lean_object* v_inst_3428_, lean_object* v_inst_3429_, lean_object* v_inst_3430_, lean_object* v_n_u2080_3431_, lean_object* v_filter_3432_, lean_object* v_view_x3f_3433_, lean_object* v_n_3434_){
_start:
{
lean_object* v___x_3435_; 
v___x_3435_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(v_inst_3425_, v_inst_3426_, v_inst_3427_, v_inst_3428_, v_inst_3429_, v_inst_3430_, v_n_u2080_3431_, v_filter_3432_, v_view_x3f_3433_, v_n_3434_);
return v___x_3435_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__0(lean_object* v_n_u2081_3436_, lean_object* v_x1_3437_, lean_object* v_x2_3438_){
_start:
{
lean_object* v___x_3439_; lean_object* v___x_3440_; uint8_t v___x_3441_; 
v___x_3439_ = l_Lean_Name_getPrefix(v_x2_3438_);
v___x_3440_ = l_Lean_Name_getPrefix(v_n_u2081_3436_);
v___x_3441_ = l_Lean_Name_isPrefixOf(v___x_3439_, v___x_3440_);
lean_dec(v___x_3440_);
lean_dec(v___x_3439_);
if (v___x_3441_ == 0)
{
lean_dec(v_x2_3438_);
return v_x1_3437_;
}
else
{
lean_object* v___x_3442_; 
v___x_3442_ = lean_array_push(v_x1_3437_, v_x2_3438_);
return v___x_3442_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__0___boxed(lean_object* v_n_u2081_3443_, lean_object* v_x1_3444_, lean_object* v_x2_3445_){
_start:
{
lean_object* v_res_3446_; 
v_res_3446_ = l_Lean_unresolveNameGlobal_x3f___redArg___lam__0(v_n_u2081_3443_, v_x1_3444_, v_x2_3445_);
lean_dec(v_n_u2081_3443_);
return v_res_3446_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__1(lean_object* v_view_3447_, lean_object* v_n_u2081_3448_, lean_object* v_inst_3449_, lean_object* v_inst_3450_, lean_object* v_inst_3451_, lean_object* v_inst_3452_, lean_object* v_inst_3453_, lean_object* v_inst_3454_, lean_object* v_n_u2080_3455_, lean_object* v_filter_3456_, lean_object* v_toPure_3457_, lean_object* v_____do__lift_3458_){
_start:
{
if (lean_obj_tag(v_____do__lift_3458_) == 0)
{
lean_object* v___x_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; 
lean_dec(v_toPure_3457_);
v___x_3459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3459_, 0, v_view_3447_);
v___x_3460_ = l_Lean_rootNamespace;
v___x_3461_ = l_Lean_Name_append(v___x_3460_, v_n_u2081_3448_);
v___x_3462_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(v_inst_3449_, v_inst_3450_, v_inst_3451_, v_inst_3452_, v_inst_3453_, v_inst_3454_, v_n_u2080_3455_, v_filter_3456_, v___x_3459_, v___x_3461_);
return v___x_3462_;
}
else
{
lean_object* v___x_3463_; 
lean_dec(v_filter_3456_);
lean_dec(v_n_u2080_3455_);
lean_dec(v_inst_3454_);
lean_dec_ref(v_inst_3453_);
lean_dec_ref(v_inst_3452_);
lean_dec_ref(v_inst_3451_);
lean_dec_ref(v_inst_3450_);
lean_dec_ref(v_inst_3449_);
lean_dec(v_n_u2081_3448_);
lean_dec_ref(v_view_3447_);
v___x_3463_ = lean_apply_2(v_toPure_3457_, lean_box(0), v_____do__lift_3458_);
return v___x_3463_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__2(lean_object* v_toPure_3464_, lean_object* v_inst_3465_, lean_object* v_inst_3466_, lean_object* v_inst_3467_, lean_object* v_inst_3468_, lean_object* v_inst_3469_, lean_object* v_inst_3470_, lean_object* v_n_u2080_3471_, lean_object* v_filter_3472_, lean_object* v___x_3473_, lean_object* v_toBind_3474_, lean_object* v___f_3475_, uint8_t v_allowHorizAliases_3476_, lean_object* v___f_3477_, lean_object* v_____do__lift_3478_){
_start:
{
lean_object* v_aliases_3480_; 
if (lean_obj_tag(v_____do__lift_3478_) == 0)
{
lean_object* v___x_3486_; lean_object* v___x_3487_; 
lean_dec_ref(v___f_3477_);
lean_dec(v___f_3475_);
lean_dec(v_toBind_3474_);
lean_dec_ref(v___x_3473_);
lean_dec(v_filter_3472_);
lean_dec(v_n_u2080_3471_);
lean_dec(v_inst_3470_);
lean_dec_ref(v_inst_3469_);
lean_dec_ref(v_inst_3468_);
lean_dec_ref(v_inst_3467_);
lean_dec_ref(v_inst_3466_);
lean_dec_ref(v_inst_3465_);
v___x_3486_ = lean_box(0);
v___x_3487_ = lean_apply_2(v_toPure_3464_, lean_box(0), v___x_3486_);
return v___x_3487_;
}
else
{
lean_object* v_val_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; 
lean_dec(v_toPure_3464_);
v_val_3488_ = lean_ctor_get(v_____do__lift_3478_, 0);
lean_inc(v_n_u2080_3471_);
v___x_3489_ = l_Lean_getRevAliases(v_val_3488_, v_n_u2080_3471_);
v___x_3490_ = lean_array_mk(v___x_3489_);
if (v_allowHorizAliases_3476_ == 0)
{
lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; uint8_t v___x_3495_; 
v___x_3491_ = lean_unsigned_to_nat(0u);
v___x_3492_ = lean_array_get_size(v___x_3490_);
v___x_3493_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__1));
v___x_3494_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9));
v___x_3495_ = lean_nat_dec_lt(v___x_3491_, v___x_3492_);
if (v___x_3495_ == 0)
{
lean_dec_ref(v___x_3490_);
lean_dec_ref(v___f_3477_);
v_aliases_3480_ = v___x_3493_;
goto v___jp_3479_;
}
else
{
size_t v___x_3496_; size_t v___x_3497_; lean_object* v___x_3498_; 
v___x_3496_ = ((size_t)0ULL);
v___x_3497_ = lean_usize_of_nat(v___x_3492_);
v___x_3498_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3494_, v___f_3477_, v___x_3490_, v___x_3496_, v___x_3497_, v___x_3493_);
v_aliases_3480_ = v___x_3498_;
goto v___jp_3479_;
}
}
else
{
lean_dec_ref(v___f_3477_);
v_aliases_3480_ = v___x_3490_;
goto v___jp_3479_;
}
}
v___jp_3479_:
{
lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; lean_object* v___x_3484_; lean_object* v___x_3485_; 
v___x_3481_ = lean_box(0);
v___x_3482_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore), 11, 10);
lean_closure_set(v___x_3482_, 0, lean_box(0));
lean_closure_set(v___x_3482_, 1, v_inst_3465_);
lean_closure_set(v___x_3482_, 2, v_inst_3466_);
lean_closure_set(v___x_3482_, 3, v_inst_3467_);
lean_closure_set(v___x_3482_, 4, v_inst_3468_);
lean_closure_set(v___x_3482_, 5, v_inst_3469_);
lean_closure_set(v___x_3482_, 6, v_inst_3470_);
lean_closure_set(v___x_3482_, 7, v_n_u2080_3471_);
lean_closure_set(v___x_3482_, 8, v_filter_3472_);
lean_closure_set(v___x_3482_, 9, v___x_3481_);
v___x_3483_ = lean_unsigned_to_nat(0u);
v___x_3484_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_box(0), lean_box(0), lean_box(0), v___x_3473_, v___x_3482_, v_aliases_3480_, v___x_3483_);
v___x_3485_ = lean_apply_4(v_toBind_3474_, lean_box(0), lean_box(0), v___x_3484_, v___f_3475_);
return v___x_3485_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__2___boxed(lean_object* v_toPure_3499_, lean_object* v_inst_3500_, lean_object* v_inst_3501_, lean_object* v_inst_3502_, lean_object* v_inst_3503_, lean_object* v_inst_3504_, lean_object* v_inst_3505_, lean_object* v_n_u2080_3506_, lean_object* v_filter_3507_, lean_object* v___x_3508_, lean_object* v_toBind_3509_, lean_object* v___f_3510_, lean_object* v_allowHorizAliases_3511_, lean_object* v___f_3512_, lean_object* v_____do__lift_3513_){
_start:
{
uint8_t v_allowHorizAliases_boxed_3514_; lean_object* v_res_3515_; 
v_allowHorizAliases_boxed_3514_ = lean_unbox(v_allowHorizAliases_3511_);
v_res_3515_ = l_Lean_unresolveNameGlobal_x3f___redArg___lam__2(v_toPure_3499_, v_inst_3500_, v_inst_3501_, v_inst_3502_, v_inst_3503_, v_inst_3504_, v_inst_3505_, v_n_u2080_3506_, v_filter_3507_, v___x_3508_, v_toBind_3509_, v___f_3510_, v_allowHorizAliases_boxed_3514_, v___f_3512_, v_____do__lift_3513_);
lean_dec(v_____do__lift_3513_);
return v_res_3515_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__3(lean_object* v_toPure_3516_, lean_object* v_____do__lift_3517_){
_start:
{
lean_object* v___x_3518_; lean_object* v___x_3519_; 
v___x_3518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3518_, 0, v_____do__lift_3517_);
v___x_3519_ = lean_apply_2(v_toPure_3516_, lean_box(0), v___x_3518_);
return v___x_3519_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__4(lean_object* v_n_u2081_3520_, lean_object* v_inst_3521_, lean_object* v_inst_3522_, lean_object* v_inst_3523_, lean_object* v_inst_3524_, lean_object* v_inst_3525_, lean_object* v_inst_3526_, lean_object* v_n_u2080_3527_, lean_object* v_filter_3528_, lean_object* v___x_3529_, lean_object* v_toPure_3530_, lean_object* v_____do__lift_3531_){
_start:
{
if (lean_obj_tag(v_____do__lift_3531_) == 0)
{
lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; 
lean_dec(v_toPure_3530_);
v___x_3532_ = l_Lean_rootNamespace;
v___x_3533_ = l_Lean_Name_append(v___x_3532_, v_n_u2081_3520_);
v___x_3534_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3521_, v_inst_3522_, v_inst_3523_, v_inst_3524_, v_inst_3525_, v_inst_3526_, v_n_u2080_3527_, v_filter_3528_, v___x_3529_, v___x_3533_);
return v___x_3534_;
}
else
{
lean_object* v___x_3535_; 
lean_dec(v___x_3529_);
lean_dec(v_filter_3528_);
lean_dec(v_n_u2080_3527_);
lean_dec(v_inst_3526_);
lean_dec_ref(v_inst_3525_);
lean_dec_ref(v_inst_3524_);
lean_dec_ref(v_inst_3523_);
lean_dec_ref(v_inst_3522_);
lean_dec_ref(v_inst_3521_);
lean_dec(v_n_u2081_3520_);
v___x_3535_ = lean_apply_2(v_toPure_3530_, lean_box(0), v_____do__lift_3531_);
return v___x_3535_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg(lean_object* v_inst_3536_, lean_object* v_inst_3537_, lean_object* v_inst_3538_, lean_object* v_inst_3539_, lean_object* v_inst_3540_, lean_object* v_inst_3541_, lean_object* v_n_u2080_3542_, uint8_t v_fullNames_3543_, uint8_t v_allowHorizAliases_3544_, lean_object* v_filter_3545_){
_start:
{
lean_object* v_view_3546_; lean_object* v_name_3547_; lean_object* v_n_u2081_3548_; lean_object* v___x_3549_; 
lean_inc(v_n_u2080_3542_);
v_view_3546_ = l_Lean_extractMacroScopes(v_n_u2080_3542_);
v_name_3547_ = lean_ctor_get(v_view_3546_, 0);
lean_inc(v_name_3547_);
v_n_u2081_3548_ = l_Lean_privateToUserName(v_name_3547_);
lean_inc_ref(v_inst_3536_);
v___x_3549_ = l_OptionT_instAlternative___redArg(v_inst_3536_);
if (v_fullNames_3543_ == 0)
{
lean_object* v_toApplicative_3550_; lean_object* v_getEnv_3551_; lean_object* v_toBind_3552_; lean_object* v_toPure_3553_; lean_object* v___f_3554_; lean_object* v___f_3555_; lean_object* v___x_3556_; lean_object* v___f_3557_; lean_object* v___f_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; 
v_toApplicative_3550_ = lean_ctor_get(v_inst_3536_, 0);
v_getEnv_3551_ = lean_ctor_get(v_inst_3538_, 0);
lean_inc(v_getEnv_3551_);
v_toBind_3552_ = lean_ctor_get(v_inst_3536_, 1);
lean_inc_n(v_toBind_3552_, 3);
v_toPure_3553_ = lean_ctor_get(v_toApplicative_3550_, 1);
lean_inc_n(v_toPure_3553_, 3);
lean_inc(v_n_u2081_3548_);
v___f_3554_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3554_, 0, v_n_u2081_3548_);
lean_inc(v_filter_3545_);
lean_inc(v_n_u2080_3542_);
lean_inc(v_inst_3541_);
lean_inc_ref(v_inst_3540_);
lean_inc_ref(v_inst_3539_);
lean_inc_ref(v_inst_3538_);
lean_inc_ref(v_inst_3537_);
lean_inc_ref(v_inst_3536_);
v___f_3555_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__1), 12, 11);
lean_closure_set(v___f_3555_, 0, v_view_3546_);
lean_closure_set(v___f_3555_, 1, v_n_u2081_3548_);
lean_closure_set(v___f_3555_, 2, v_inst_3536_);
lean_closure_set(v___f_3555_, 3, v_inst_3537_);
lean_closure_set(v___f_3555_, 4, v_inst_3538_);
lean_closure_set(v___f_3555_, 5, v_inst_3539_);
lean_closure_set(v___f_3555_, 6, v_inst_3540_);
lean_closure_set(v___f_3555_, 7, v_inst_3541_);
lean_closure_set(v___f_3555_, 8, v_n_u2080_3542_);
lean_closure_set(v___f_3555_, 9, v_filter_3545_);
lean_closure_set(v___f_3555_, 10, v_toPure_3553_);
v___x_3556_ = lean_box(v_allowHorizAliases_3544_);
v___f_3557_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__2___boxed), 15, 14);
lean_closure_set(v___f_3557_, 0, v_toPure_3553_);
lean_closure_set(v___f_3557_, 1, v_inst_3536_);
lean_closure_set(v___f_3557_, 2, v_inst_3537_);
lean_closure_set(v___f_3557_, 3, v_inst_3538_);
lean_closure_set(v___f_3557_, 4, v_inst_3539_);
lean_closure_set(v___f_3557_, 5, v_inst_3540_);
lean_closure_set(v___f_3557_, 6, v_inst_3541_);
lean_closure_set(v___f_3557_, 7, v_n_u2080_3542_);
lean_closure_set(v___f_3557_, 8, v_filter_3545_);
lean_closure_set(v___f_3557_, 9, v___x_3549_);
lean_closure_set(v___f_3557_, 10, v_toBind_3552_);
lean_closure_set(v___f_3557_, 11, v___f_3555_);
lean_closure_set(v___f_3557_, 12, v___x_3556_);
lean_closure_set(v___f_3557_, 13, v___f_3554_);
v___f_3558_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3558_, 0, v_toPure_3553_);
v___x_3559_ = lean_apply_4(v_toBind_3552_, lean_box(0), lean_box(0), v_getEnv_3551_, v___f_3558_);
v___x_3560_ = lean_apply_4(v_toBind_3552_, lean_box(0), lean_box(0), v___x_3559_, v___f_3557_);
return v___x_3560_;
}
else
{
lean_object* v_toApplicative_3561_; lean_object* v_toBind_3562_; lean_object* v_toPure_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___f_3566_; lean_object* v___x_3567_; 
lean_dec_ref(v___x_3549_);
v_toApplicative_3561_ = lean_ctor_get(v_inst_3536_, 0);
v_toBind_3562_ = lean_ctor_get(v_inst_3536_, 1);
lean_inc(v_toBind_3562_);
v_toPure_3563_ = lean_ctor_get(v_toApplicative_3561_, 1);
lean_inc(v_toPure_3563_);
v___x_3564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3564_, 0, v_view_3546_);
lean_inc(v_n_u2081_3548_);
lean_inc_ref(v___x_3564_);
lean_inc(v_filter_3545_);
lean_inc(v_n_u2080_3542_);
lean_inc(v_inst_3541_);
lean_inc_ref(v_inst_3540_);
lean_inc_ref(v_inst_3539_);
lean_inc_ref(v_inst_3538_);
lean_inc_ref(v_inst_3537_);
lean_inc_ref(v_inst_3536_);
v___x_3565_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3536_, v_inst_3537_, v_inst_3538_, v_inst_3539_, v_inst_3540_, v_inst_3541_, v_n_u2080_3542_, v_filter_3545_, v___x_3564_, v_n_u2081_3548_);
v___f_3566_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__4), 12, 11);
lean_closure_set(v___f_3566_, 0, v_n_u2081_3548_);
lean_closure_set(v___f_3566_, 1, v_inst_3536_);
lean_closure_set(v___f_3566_, 2, v_inst_3537_);
lean_closure_set(v___f_3566_, 3, v_inst_3538_);
lean_closure_set(v___f_3566_, 4, v_inst_3539_);
lean_closure_set(v___f_3566_, 5, v_inst_3540_);
lean_closure_set(v___f_3566_, 6, v_inst_3541_);
lean_closure_set(v___f_3566_, 7, v_n_u2080_3542_);
lean_closure_set(v___f_3566_, 8, v_filter_3545_);
lean_closure_set(v___f_3566_, 9, v___x_3564_);
lean_closure_set(v___f_3566_, 10, v_toPure_3563_);
v___x_3567_ = lean_apply_4(v_toBind_3562_, lean_box(0), lean_box(0), v___x_3565_, v___f_3566_);
return v___x_3567_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___boxed(lean_object* v_inst_3568_, lean_object* v_inst_3569_, lean_object* v_inst_3570_, lean_object* v_inst_3571_, lean_object* v_inst_3572_, lean_object* v_inst_3573_, lean_object* v_n_u2080_3574_, lean_object* v_fullNames_3575_, lean_object* v_allowHorizAliases_3576_, lean_object* v_filter_3577_){
_start:
{
uint8_t v_fullNames_boxed_3578_; uint8_t v_allowHorizAliases_boxed_3579_; lean_object* v_res_3580_; 
v_fullNames_boxed_3578_ = lean_unbox(v_fullNames_3575_);
v_allowHorizAliases_boxed_3579_ = lean_unbox(v_allowHorizAliases_3576_);
v_res_3580_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3568_, v_inst_3569_, v_inst_3570_, v_inst_3571_, v_inst_3572_, v_inst_3573_, v_n_u2080_3574_, v_fullNames_boxed_3578_, v_allowHorizAliases_boxed_3579_, v_filter_3577_);
return v_res_3580_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f(lean_object* v_m_3581_, lean_object* v_inst_3582_, lean_object* v_inst_3583_, lean_object* v_inst_3584_, lean_object* v_inst_3585_, lean_object* v_inst_3586_, lean_object* v_inst_3587_, lean_object* v_n_u2080_3588_, uint8_t v_fullNames_3589_, uint8_t v_allowHorizAliases_3590_, lean_object* v_filter_3591_){
_start:
{
lean_object* v___x_3592_; 
v___x_3592_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3582_, v_inst_3583_, v_inst_3584_, v_inst_3585_, v_inst_3586_, v_inst_3587_, v_n_u2080_3588_, v_fullNames_3589_, v_allowHorizAliases_3590_, v_filter_3591_);
return v___x_3592_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___boxed(lean_object* v_m_3593_, lean_object* v_inst_3594_, lean_object* v_inst_3595_, lean_object* v_inst_3596_, lean_object* v_inst_3597_, lean_object* v_inst_3598_, lean_object* v_inst_3599_, lean_object* v_n_u2080_3600_, lean_object* v_fullNames_3601_, lean_object* v_allowHorizAliases_3602_, lean_object* v_filter_3603_){
_start:
{
uint8_t v_fullNames_boxed_3604_; uint8_t v_allowHorizAliases_boxed_3605_; lean_object* v_res_3606_; 
v_fullNames_boxed_3604_ = lean_unbox(v_fullNames_3601_);
v_allowHorizAliases_boxed_3605_ = lean_unbox(v_allowHorizAliases_3602_);
v_res_3606_ = l_Lean_unresolveNameGlobal_x3f(v_m_3593_, v_inst_3594_, v_inst_3595_, v_inst_3596_, v_inst_3597_, v_inst_3598_, v_inst_3599_, v_n_u2080_3600_, v_fullNames_boxed_3604_, v_allowHorizAliases_boxed_3605_, v_filter_3603_);
return v_res_3606_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg___lam__0(lean_object* v_toPure_3607_, lean_object* v_n_u2080_3608_, lean_object* v_n_x3f_3609_){
_start:
{
if (lean_obj_tag(v_n_x3f_3609_) == 0)
{
lean_object* v___x_3610_; 
v___x_3610_ = lean_apply_2(v_toPure_3607_, lean_box(0), v_n_u2080_3608_);
return v___x_3610_;
}
else
{
lean_object* v_val_3611_; lean_object* v___x_3612_; 
lean_dec(v_n_u2080_3608_);
v_val_3611_ = lean_ctor_get(v_n_x3f_3609_, 0);
lean_inc(v_val_3611_);
lean_dec_ref_known(v_n_x3f_3609_, 1);
v___x_3612_ = lean_apply_2(v_toPure_3607_, lean_box(0), v_val_3611_);
return v___x_3612_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg(lean_object* v_inst_3613_, lean_object* v_inst_3614_, lean_object* v_inst_3615_, lean_object* v_inst_3616_, lean_object* v_inst_3617_, lean_object* v_inst_3618_, lean_object* v_n_u2080_3619_, uint8_t v_fullNames_3620_, uint8_t v_allowHorizAliases_3621_, lean_object* v_filter_3622_){
_start:
{
lean_object* v_toApplicative_3623_; lean_object* v_toBind_3624_; lean_object* v_toPure_3625_; lean_object* v___x_3626_; lean_object* v___f_3627_; lean_object* v___x_3628_; 
v_toApplicative_3623_ = lean_ctor_get(v_inst_3613_, 0);
v_toBind_3624_ = lean_ctor_get(v_inst_3613_, 1);
lean_inc(v_toBind_3624_);
v_toPure_3625_ = lean_ctor_get(v_toApplicative_3623_, 1);
lean_inc(v_toPure_3625_);
lean_inc(v_n_u2080_3619_);
v___x_3626_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3613_, v_inst_3614_, v_inst_3615_, v_inst_3616_, v_inst_3617_, v_inst_3618_, v_n_u2080_3619_, v_fullNames_3620_, v_allowHorizAliases_3621_, v_filter_3622_);
v___f_3627_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3627_, 0, v_toPure_3625_);
lean_closure_set(v___f_3627_, 1, v_n_u2080_3619_);
v___x_3628_ = lean_apply_4(v_toBind_3624_, lean_box(0), lean_box(0), v___x_3626_, v___f_3627_);
return v___x_3628_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg___boxed(lean_object* v_inst_3629_, lean_object* v_inst_3630_, lean_object* v_inst_3631_, lean_object* v_inst_3632_, lean_object* v_inst_3633_, lean_object* v_inst_3634_, lean_object* v_n_u2080_3635_, lean_object* v_fullNames_3636_, lean_object* v_allowHorizAliases_3637_, lean_object* v_filter_3638_){
_start:
{
uint8_t v_fullNames_boxed_3639_; uint8_t v_allowHorizAliases_boxed_3640_; lean_object* v_res_3641_; 
v_fullNames_boxed_3639_ = lean_unbox(v_fullNames_3636_);
v_allowHorizAliases_boxed_3640_ = lean_unbox(v_allowHorizAliases_3637_);
v_res_3641_ = l_Lean_unresolveNameGlobal___redArg(v_inst_3629_, v_inst_3630_, v_inst_3631_, v_inst_3632_, v_inst_3633_, v_inst_3634_, v_n_u2080_3635_, v_fullNames_boxed_3639_, v_allowHorizAliases_boxed_3640_, v_filter_3638_);
return v_res_3641_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal(lean_object* v_m_3642_, lean_object* v_inst_3643_, lean_object* v_inst_3644_, lean_object* v_inst_3645_, lean_object* v_inst_3646_, lean_object* v_inst_3647_, lean_object* v_inst_3648_, lean_object* v_n_u2080_3649_, uint8_t v_fullNames_3650_, uint8_t v_allowHorizAliases_3651_, lean_object* v_filter_3652_){
_start:
{
lean_object* v___x_3653_; 
v___x_3653_ = l_Lean_unresolveNameGlobal___redArg(v_inst_3643_, v_inst_3644_, v_inst_3645_, v_inst_3646_, v_inst_3647_, v_inst_3648_, v_n_u2080_3649_, v_fullNames_3650_, v_allowHorizAliases_3651_, v_filter_3652_);
return v___x_3653_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___boxed(lean_object* v_m_3654_, lean_object* v_inst_3655_, lean_object* v_inst_3656_, lean_object* v_inst_3657_, lean_object* v_inst_3658_, lean_object* v_inst_3659_, lean_object* v_inst_3660_, lean_object* v_n_u2080_3661_, lean_object* v_fullNames_3662_, lean_object* v_allowHorizAliases_3663_, lean_object* v_filter_3664_){
_start:
{
uint8_t v_fullNames_boxed_3665_; uint8_t v_allowHorizAliases_boxed_3666_; lean_object* v_res_3667_; 
v_fullNames_boxed_3665_ = lean_unbox(v_fullNames_3662_);
v_allowHorizAliases_boxed_3666_ = lean_unbox(v_allowHorizAliases_3663_);
v_res_3667_ = l_Lean_unresolveNameGlobal(v_m_3654_, v_inst_3655_, v_inst_3656_, v_inst_3657_, v_inst_3658_, v_inst_3659_, v_inst_3660_, v_n_u2080_3661_, v_fullNames_boxed_3665_, v_allowHorizAliases_boxed_3666_, v_filter_3664_);
return v_res_3667_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0(lean_object* v_toFunctor_3669_, lean_object* v_inst_3670_, lean_object* v_inst_3671_, lean_object* v_inst_3672_, lean_object* v_inst_3673_, lean_object* v_inst_3674_, lean_object* v_inst_3675_, lean_object* v_inst_3676_, lean_object* v_n_3677_){
_start:
{
lean_object* v_map_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; 
v_map_3678_ = lean_ctor_get(v_toFunctor_3669_, 0);
lean_inc(v_map_3678_);
lean_dec_ref(v_toFunctor_3669_);
v___x_3679_ = ((lean_object*)(l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0___closed__0));
v___x_3680_ = l_Lean_resolveLocalName___redArg(v_inst_3670_, v_inst_3671_, v_inst_3672_, v_inst_3673_, v_inst_3674_, v_inst_3675_, v_inst_3676_, v_n_3677_);
v___x_3681_ = lean_apply_4(v_map_3678_, lean_box(0), lean_box(0), v___x_3679_, v___x_3680_);
return v___x_3681_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(lean_object* v_inst_3682_, lean_object* v_inst_3683_, lean_object* v_inst_3684_, lean_object* v_inst_3685_, lean_object* v_inst_3686_, lean_object* v_inst_3687_, lean_object* v_inst_3688_, lean_object* v_n_u2080_3689_, uint8_t v_fullNames_3690_){
_start:
{
lean_object* v_toApplicative_3691_; lean_object* v_toFunctor_3692_; uint8_t v___x_3693_; lean_object* v___f_3694_; lean_object* v___x_3695_; 
v_toApplicative_3691_ = lean_ctor_get(v_inst_3682_, 0);
v_toFunctor_3692_ = lean_ctor_get(v_toApplicative_3691_, 0);
v___x_3693_ = 0;
lean_inc(v_inst_3687_);
lean_inc_ref(v_inst_3686_);
lean_inc_ref(v_inst_3685_);
lean_inc_ref(v_inst_3684_);
lean_inc_ref(v_inst_3683_);
lean_inc_ref(v_inst_3682_);
lean_inc_ref(v_toFunctor_3692_);
v___f_3694_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0), 9, 8);
lean_closure_set(v___f_3694_, 0, v_toFunctor_3692_);
lean_closure_set(v___f_3694_, 1, v_inst_3682_);
lean_closure_set(v___f_3694_, 2, v_inst_3683_);
lean_closure_set(v___f_3694_, 3, v_inst_3684_);
lean_closure_set(v___f_3694_, 4, v_inst_3685_);
lean_closure_set(v___f_3694_, 5, v_inst_3686_);
lean_closure_set(v___f_3694_, 6, v_inst_3687_);
lean_closure_set(v___f_3694_, 7, v_inst_3688_);
v___x_3695_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3682_, v_inst_3683_, v_inst_3684_, v_inst_3685_, v_inst_3686_, v_inst_3687_, v_n_u2080_3689_, v_fullNames_3690_, v___x_3693_, v___f_3694_);
return v___x_3695_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___boxed(lean_object* v_inst_3696_, lean_object* v_inst_3697_, lean_object* v_inst_3698_, lean_object* v_inst_3699_, lean_object* v_inst_3700_, lean_object* v_inst_3701_, lean_object* v_inst_3702_, lean_object* v_n_u2080_3703_, lean_object* v_fullNames_3704_){
_start:
{
uint8_t v_fullNames_boxed_3705_; lean_object* v_res_3706_; 
v_fullNames_boxed_3705_ = lean_unbox(v_fullNames_3704_);
v_res_3706_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(v_inst_3696_, v_inst_3697_, v_inst_3698_, v_inst_3699_, v_inst_3700_, v_inst_3701_, v_inst_3702_, v_n_u2080_3703_, v_fullNames_boxed_3705_);
return v_res_3706_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f(lean_object* v_m_3707_, lean_object* v_inst_3708_, lean_object* v_inst_3709_, lean_object* v_inst_3710_, lean_object* v_inst_3711_, lean_object* v_inst_3712_, lean_object* v_inst_3713_, lean_object* v_inst_3714_, lean_object* v_n_u2080_3715_, uint8_t v_fullNames_3716_){
_start:
{
lean_object* v___x_3717_; 
v___x_3717_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(v_inst_3708_, v_inst_3709_, v_inst_3710_, v_inst_3711_, v_inst_3712_, v_inst_3713_, v_inst_3714_, v_n_u2080_3715_, v_fullNames_3716_);
return v___x_3717_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___boxed(lean_object* v_m_3718_, lean_object* v_inst_3719_, lean_object* v_inst_3720_, lean_object* v_inst_3721_, lean_object* v_inst_3722_, lean_object* v_inst_3723_, lean_object* v_inst_3724_, lean_object* v_inst_3725_, lean_object* v_n_u2080_3726_, lean_object* v_fullNames_3727_){
_start:
{
uint8_t v_fullNames_boxed_3728_; lean_object* v_res_3729_; 
v_fullNames_boxed_3728_ = lean_unbox(v_fullNames_3727_);
v_res_3729_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f(v_m_3718_, v_inst_3719_, v_inst_3720_, v_inst_3721_, v_inst_3722_, v_inst_3723_, v_inst_3724_, v_inst_3725_, v_n_u2080_3726_, v_fullNames_boxed_3728_);
return v_res_3729_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___redArg(lean_object* v_inst_3730_, lean_object* v_inst_3731_, lean_object* v_inst_3732_, lean_object* v_inst_3733_, lean_object* v_inst_3734_, lean_object* v_inst_3735_, lean_object* v_inst_3736_, lean_object* v_n_u2080_3737_, uint8_t v_fullNames_3738_){
_start:
{
lean_object* v_toApplicative_3739_; lean_object* v_toBind_3740_; lean_object* v_toPure_3741_; lean_object* v___x_3742_; lean_object* v___f_3743_; lean_object* v___x_3744_; 
v_toApplicative_3739_ = lean_ctor_get(v_inst_3730_, 0);
v_toBind_3740_ = lean_ctor_get(v_inst_3730_, 1);
lean_inc(v_toBind_3740_);
v_toPure_3741_ = lean_ctor_get(v_toApplicative_3739_, 1);
lean_inc(v_toPure_3741_);
lean_inc(v_n_u2080_3737_);
v___x_3742_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(v_inst_3730_, v_inst_3731_, v_inst_3732_, v_inst_3733_, v_inst_3734_, v_inst_3735_, v_inst_3736_, v_n_u2080_3737_, v_fullNames_3738_);
v___f_3743_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3743_, 0, v_toPure_3741_);
lean_closure_set(v___f_3743_, 1, v_n_u2080_3737_);
v___x_3744_ = lean_apply_4(v_toBind_3740_, lean_box(0), lean_box(0), v___x_3742_, v___f_3743_);
return v___x_3744_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___redArg___boxed(lean_object* v_inst_3745_, lean_object* v_inst_3746_, lean_object* v_inst_3747_, lean_object* v_inst_3748_, lean_object* v_inst_3749_, lean_object* v_inst_3750_, lean_object* v_inst_3751_, lean_object* v_n_u2080_3752_, lean_object* v_fullNames_3753_){
_start:
{
uint8_t v_fullNames_boxed_3754_; lean_object* v_res_3755_; 
v_fullNames_boxed_3754_ = lean_unbox(v_fullNames_3753_);
v_res_3755_ = l_Lean_unresolveNameGlobalAvoidingLocals___redArg(v_inst_3745_, v_inst_3746_, v_inst_3747_, v_inst_3748_, v_inst_3749_, v_inst_3750_, v_inst_3751_, v_n_u2080_3752_, v_fullNames_boxed_3754_);
return v_res_3755_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals(lean_object* v_m_3756_, lean_object* v_inst_3757_, lean_object* v_inst_3758_, lean_object* v_inst_3759_, lean_object* v_inst_3760_, lean_object* v_inst_3761_, lean_object* v_inst_3762_, lean_object* v_inst_3763_, lean_object* v_n_u2080_3764_, uint8_t v_fullNames_3765_){
_start:
{
lean_object* v___x_3766_; 
v___x_3766_ = l_Lean_unresolveNameGlobalAvoidingLocals___redArg(v_inst_3757_, v_inst_3758_, v_inst_3759_, v_inst_3760_, v_inst_3761_, v_inst_3762_, v_inst_3763_, v_n_u2080_3764_, v_fullNames_3765_);
return v___x_3766_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___boxed(lean_object* v_m_3767_, lean_object* v_inst_3768_, lean_object* v_inst_3769_, lean_object* v_inst_3770_, lean_object* v_inst_3771_, lean_object* v_inst_3772_, lean_object* v_inst_3773_, lean_object* v_inst_3774_, lean_object* v_n_u2080_3775_, lean_object* v_fullNames_3776_){
_start:
{
uint8_t v_fullNames_boxed_3777_; lean_object* v_res_3778_; 
v_fullNames_boxed_3777_ = lean_unbox(v_fullNames_3776_);
v_res_3778_ = l_Lean_unresolveNameGlobalAvoidingLocals(v_m_3767_, v_inst_3768_, v_inst_3769_, v_inst_3770_, v_inst_3771_, v_inst_3772_, v_inst_3773_, v_inst_3774_, v_n_u2080_3775_, v_fullNames_boxed_3777_);
return v_res_3778_;
}
}
lean_object* runtime_initialize_Lean_Modifiers(uint8_t builtin);
lean_object* runtime_initialize_Lean_Exception(uint8_t builtin);
lean_object* runtime_initialize_Lean_Namespace(uint8_t builtin);
lean_object* runtime_initialize_Lean_Log(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_ResolveName(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Modifiers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Exception(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Namespace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef);
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt);
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_aliasExtension = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_aliasExtension);
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_ResolveName_backward_privateInPublic = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_ResolveName_backward_privateInPublic);
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_ResolveName_backward_privateInPublic_warn = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_ResolveName_backward_privateInPublic_warn);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_ResolveName(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Modifiers(uint8_t builtin);
lean_object* initialize_Lean_Exception(uint8_t builtin);
lean_object* initialize_Lean_Namespace(uint8_t builtin);
lean_object* initialize_Lean_Log(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_ResolveName(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Modifiers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Exception(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Namespace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ResolveName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_ResolveName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_ResolveName(builtin);
}
#ifdef __cplusplus
}
#endif
