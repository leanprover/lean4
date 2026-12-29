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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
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
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_fget(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_ptr_tag(v_x_264_) == 0)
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
lean_object* v___x_276_; uint8_t v_isShared_277_; uint8_t v_isSharedCheck_314_; 
lean_inc_ref(v_es_269_);
v_isSharedCheck_314_ = !lean_is_exclusive(v_x_264_);
if (v_isSharedCheck_314_ == 0)
{
lean_object* v_unused_315_; 
v_unused_315_ = lean_ctor_get(v_x_264_, 0);
lean_dec(v_unused_315_);
v___x_276_ = v_x_264_;
v_isShared_277_ = v_isSharedCheck_314_;
goto v_resetjp_275_;
}
else
{
lean_dec(v_x_264_);
v___x_276_ = lean_box(0);
v_isShared_277_ = v_isSharedCheck_314_;
goto v_resetjp_275_;
}
v_resetjp_275_:
{
lean_object* v_xs_278_; lean_object* v_v_279_; lean_object* v___x_280_; lean_object* v_xs_x27_281_; lean_object* v___y_283_; 
v_xs_278_ = lean_ensure_exclusive_array(v_es_269_);
v_v_279_ = lean_array_fget_borrowed(v_xs_278_, v_j_272_);
v___x_280_ = lean_box(0);
v_xs_x27_281_ = lean_array_fset_exclusive_no_dec(v_xs_278_, v_j_272_, v___x_280_);
switch(lean_obj_tag(v_v_279_))
{
case 0:
{
lean_object* v_key_288_; lean_object* v_val_289_; lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_299_; 
v_key_288_ = lean_ctor_get(v_v_279_, 0);
v_val_289_ = lean_ctor_get(v_v_279_, 1);
v_isSharedCheck_299_ = !lean_is_exclusive(v_v_279_);
if (v_isSharedCheck_299_ == 0)
{
v___x_291_ = v_v_279_;
v_isShared_292_ = v_isSharedCheck_299_;
goto v_resetjp_290_;
}
else
{
lean_inc(v_val_289_);
lean_inc(v_key_288_);
lean_dec(v_v_279_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_299_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
uint8_t v___x_293_; 
v___x_293_ = lean_name_eq(v_x_267_, v_key_288_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; lean_object* v___x_295_; 
lean_del_object(v___x_291_);
v___x_294_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_288_, v_val_289_, v_x_267_, v_x_268_);
v___x_295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_295_, 0, v___x_294_);
v___y_283_ = v___x_295_;
goto v___jp_282_;
}
else
{
lean_object* v___x_297_; 
lean_dec(v_val_289_);
lean_dec(v_key_288_);
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 1, v_x_268_);
lean_ctor_set(v___x_291_, 0, v_x_267_);
v___x_297_ = v___x_291_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v_x_267_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v_x_268_);
v___x_297_ = v_reuseFailAlloc_298_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
v___y_283_ = v___x_297_;
goto v___jp_282_;
}
}
}
}
case 1:
{
lean_object* v_node_300_; lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_312_; 
v_node_300_ = lean_ctor_get(v_v_279_, 0);
v_isSharedCheck_312_ = !lean_is_exclusive(v_v_279_);
if (v_isSharedCheck_312_ == 0)
{
v___x_302_ = v_v_279_;
v_isShared_303_ = v_isSharedCheck_312_;
goto v_resetjp_301_;
}
else
{
lean_inc(v_node_300_);
lean_dec(v_v_279_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_312_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
size_t v___x_304_; size_t v___x_305_; size_t v___x_306_; size_t v___x_307_; lean_object* v___x_308_; lean_object* v___x_310_; 
v___x_304_ = ((size_t)5ULL);
v___x_305_ = lean_usize_shift_right(v_x_265_, v___x_304_);
v___x_306_ = ((size_t)1ULL);
v___x_307_ = lean_usize_add(v_x_266_, v___x_306_);
v___x_308_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_node_300_, v___x_305_, v___x_307_, v_x_267_, v_x_268_);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 0, v___x_308_);
v___x_310_ = v___x_302_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v___x_308_);
v___x_310_ = v_reuseFailAlloc_311_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
v___y_283_ = v___x_310_;
goto v___jp_282_;
}
}
}
case 2:
{
lean_object* v___x_313_; 
v___x_313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_313_, 0, v_x_267_);
lean_ctor_set(v___x_313_, 1, v_x_268_);
v___y_283_ = v___x_313_;
goto v___jp_282_;
}
default: LEAN_UNREACHABLE();
}
v___jp_282_:
{
lean_object* v___x_284_; lean_object* v___x_286_; 
v___x_284_ = lean_array_fset(v_xs_x27_281_, v_j_272_, v___y_283_);
lean_dec(v_j_272_);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 0, v___x_284_);
v___x_286_ = v___x_276_;
goto v_reusejp_285_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v___x_284_);
v___x_286_ = v_reuseFailAlloc_287_;
goto v_reusejp_285_;
}
v_reusejp_285_:
{
return v___x_286_;
}
}
}
}
}
else
{
lean_object* v_ks_316_; lean_object* v_vs_317_; lean_object* v___x_319_; uint8_t v_isShared_320_; uint8_t v_isSharedCheck_335_; 
v_ks_316_ = lean_ctor_get(v_x_264_, 0);
v_vs_317_ = lean_ctor_get(v_x_264_, 1);
v_isSharedCheck_335_ = !lean_is_exclusive(v_x_264_);
if (v_isSharedCheck_335_ == 0)
{
v___x_319_ = v_x_264_;
v_isShared_320_ = v_isSharedCheck_335_;
goto v_resetjp_318_;
}
else
{
lean_inc(v_vs_317_);
lean_inc(v_ks_316_);
lean_dec(v_x_264_);
v___x_319_ = lean_box(0);
v_isShared_320_ = v_isSharedCheck_335_;
goto v_resetjp_318_;
}
v_resetjp_318_:
{
lean_object* v___x_322_; 
if (v_isShared_320_ == 0)
{
v___x_322_ = v___x_319_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v_ks_316_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_vs_317_);
v___x_322_ = v_reuseFailAlloc_334_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
lean_object* v_newNode_323_; size_t v___x_324_; uint8_t v___x_325_; 
v_newNode_323_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9___redArg(v___x_322_, v_x_267_, v_x_268_);
v___x_324_ = ((size_t)7ULL);
v___x_325_ = lean_usize_dec_le(v___x_324_, v_x_266_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v___x_326_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_323_);
v___x_327_ = lean_unsigned_to_nat(4u);
v___x_328_ = lean_nat_dec_lt(v___x_326_, v___x_327_);
lean_dec(v___x_326_);
if (v___x_328_ == 0)
{
lean_object* v_ks_329_; lean_object* v_vs_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v_ks_329_ = lean_ctor_get(v_newNode_323_, 0);
lean_inc_ref(v_ks_329_);
v_vs_330_ = lean_ctor_get(v_newNode_323_, 1);
lean_inc_ref(v_vs_330_);
lean_dec_ref(v_newNode_323_);
v___x_331_ = lean_unsigned_to_nat(0u);
v___x_332_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0);
v___x_333_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(v_x_266_, v_ks_329_, v_vs_330_, v___x_331_, v___x_332_);
lean_dec_ref(v_vs_330_);
lean_dec_ref(v_ks_329_);
return v___x_333_;
}
else
{
return v_newNode_323_;
}
}
else
{
return v_newNode_323_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(size_t v_depth_336_, lean_object* v_keys_337_, lean_object* v_vals_338_, lean_object* v_i_339_, lean_object* v_entries_340_){
_start:
{
lean_object* v___x_341_; uint8_t v___x_342_; 
v___x_341_ = lean_array_get_size(v_keys_337_);
v___x_342_ = lean_nat_dec_lt(v_i_339_, v___x_341_);
if (v___x_342_ == 0)
{
lean_dec(v_i_339_);
return v_entries_340_;
}
else
{
lean_object* v_k_343_; lean_object* v_v_344_; uint64_t v___y_346_; 
v_k_343_ = lean_array_fget_borrowed(v_keys_337_, v_i_339_);
v_v_344_ = lean_array_fget_borrowed(v_vals_338_, v_i_339_);
if (lean_obj_tag(v_k_343_) == 0)
{
uint64_t v___x_357_; 
v___x_357_ = 1723ULL;
v___y_346_ = v___x_357_;
goto v___jp_345_;
}
else
{
uint64_t v_hash_358_; 
v_hash_358_ = lean_ctor_get_uint64(v_k_343_, sizeof(void*)*2);
v___y_346_ = v_hash_358_;
goto v___jp_345_;
}
v___jp_345_:
{
size_t v_h_347_; size_t v___x_348_; lean_object* v___x_349_; size_t v___x_350_; size_t v___x_351_; size_t v___x_352_; size_t v_h_353_; lean_object* v___x_354_; lean_object* v___x_355_; 
v_h_347_ = lean_uint64_to_usize(v___y_346_);
v___x_348_ = ((size_t)5ULL);
v___x_349_ = lean_unsigned_to_nat(1u);
v___x_350_ = ((size_t)1ULL);
v___x_351_ = lean_usize_sub(v_depth_336_, v___x_350_);
v___x_352_ = lean_usize_mul(v___x_348_, v___x_351_);
v_h_353_ = lean_usize_shift_right(v_h_347_, v___x_352_);
v___x_354_ = lean_nat_add(v_i_339_, v___x_349_);
lean_dec(v_i_339_);
lean_inc(v_v_344_);
lean_inc(v_k_343_);
v___x_355_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_entries_340_, v_h_353_, v_depth_336_, v_k_343_, v_v_344_);
v_i_339_ = v___x_354_;
v_entries_340_ = v___x_355_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg___boxed(lean_object* v_depth_359_, lean_object* v_keys_360_, lean_object* v_vals_361_, lean_object* v_i_362_, lean_object* v_entries_363_){
_start:
{
size_t v_depth_boxed_364_; lean_object* v_res_365_; 
v_depth_boxed_364_ = lean_unbox_usize(v_depth_359_);
lean_dec(v_depth_359_);
v_res_365_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(v_depth_boxed_364_, v_keys_360_, v_vals_361_, v_i_362_, v_entries_363_);
lean_dec_ref(v_vals_361_);
lean_dec_ref(v_keys_360_);
return v_res_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_x_366_, lean_object* v_x_367_, lean_object* v_x_368_, lean_object* v_x_369_, lean_object* v_x_370_){
_start:
{
size_t v_x_1033__boxed_371_; size_t v_x_1034__boxed_372_; lean_object* v_res_373_; 
v_x_1033__boxed_371_ = lean_unbox_usize(v_x_367_);
lean_dec(v_x_367_);
v_x_1034__boxed_372_ = lean_unbox_usize(v_x_368_);
lean_dec(v_x_368_);
v_res_373_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_x_366_, v_x_1033__boxed_371_, v_x_1034__boxed_372_, v_x_369_, v_x_370_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(lean_object* v_x_374_, lean_object* v_x_375_, lean_object* v_x_376_){
_start:
{
uint64_t v___y_378_; 
if (lean_obj_tag(v_x_375_) == 0)
{
uint64_t v___x_382_; 
v___x_382_ = 1723ULL;
v___y_378_ = v___x_382_;
goto v___jp_377_;
}
else
{
uint64_t v_hash_383_; 
v_hash_383_ = lean_ctor_get_uint64(v_x_375_, sizeof(void*)*2);
v___y_378_ = v_hash_383_;
goto v___jp_377_;
}
v___jp_377_:
{
size_t v___x_379_; size_t v___x_380_; lean_object* v___x_381_; 
v___x_379_ = lean_uint64_to_usize(v___y_378_);
v___x_380_ = ((size_t)1ULL);
v___x_381_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_x_374_, v___x_379_, v___x_380_, v_x_375_, v_x_376_);
return v___x_381_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(lean_object* v_x_384_, lean_object* v_x_385_){
_start:
{
if (!lean_is_scalar(v_x_385_))
{
lean_object* v_key_386_; lean_object* v_value_387_; lean_object* v_tail_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_414_; 
v_key_386_ = lean_ctor_get(v_x_385_, 0);
v_value_387_ = lean_ctor_get(v_x_385_, 1);
v_tail_388_ = lean_ctor_get(v_x_385_, 2);
v_isSharedCheck_414_ = !lean_is_exclusive(v_x_385_);
if (v_isSharedCheck_414_ == 0)
{
v___x_390_ = v_x_385_;
v_isShared_391_ = v_isSharedCheck_414_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_tail_388_);
lean_inc(v_value_387_);
lean_inc(v_key_386_);
lean_dec(v_x_385_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_414_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v___x_392_; uint64_t v___y_394_; 
v___x_392_ = lean_array_get_size(v_x_384_);
if (lean_obj_tag(v_key_386_) == 0)
{
uint64_t v___x_412_; 
v___x_412_ = 1723ULL;
v___y_394_ = v___x_412_;
goto v___jp_393_;
}
else
{
uint64_t v_hash_413_; 
v_hash_413_ = lean_ctor_get_uint64(v_key_386_, sizeof(void*)*2);
v___y_394_ = v_hash_413_;
goto v___jp_393_;
}
v___jp_393_:
{
uint64_t v___x_395_; uint64_t v___x_396_; uint64_t v_fold_397_; uint64_t v___x_398_; uint64_t v___x_399_; uint64_t v___x_400_; size_t v___x_401_; size_t v___x_402_; size_t v___x_403_; size_t v___x_404_; size_t v___x_405_; lean_object* v___x_406_; lean_object* v___x_408_; 
v___x_395_ = 32ULL;
v___x_396_ = lean_uint64_shift_right(v___y_394_, v___x_395_);
v_fold_397_ = lean_uint64_xor(v___y_394_, v___x_396_);
v___x_398_ = 16ULL;
v___x_399_ = lean_uint64_shift_right(v_fold_397_, v___x_398_);
v___x_400_ = lean_uint64_xor(v_fold_397_, v___x_399_);
v___x_401_ = lean_uint64_to_usize(v___x_400_);
v___x_402_ = lean_usize_of_nat(v___x_392_);
v___x_403_ = ((size_t)1ULL);
v___x_404_ = lean_usize_sub(v___x_402_, v___x_403_);
v___x_405_ = lean_usize_land(v___x_401_, v___x_404_);
v___x_406_ = lean_array_uget_borrowed(v_x_384_, v___x_405_);
lean_inc(v___x_406_);
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 2, v___x_406_);
v___x_408_ = v___x_390_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v_key_386_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v_value_387_);
lean_ctor_set(v_reuseFailAlloc_411_, 2, v___x_406_);
v___x_408_ = v_reuseFailAlloc_411_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
lean_object* v___x_409_; 
v___x_409_ = lean_array_uset(v_x_384_, v___x_405_, v___x_408_);
v_x_384_ = v___x_409_;
v_x_385_ = v_tail_388_;
goto _start;
}
}
}
}
else
{
return v_x_384_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(lean_object* v_i_415_, lean_object* v_source_416_, lean_object* v_target_417_){
_start:
{
lean_object* v___x_418_; uint8_t v___x_419_; 
v___x_418_ = lean_array_get_size(v_source_416_);
v___x_419_ = lean_nat_dec_lt(v_i_415_, v___x_418_);
if (v___x_419_ == 0)
{
lean_dec_ref(v_source_416_);
lean_dec(v_i_415_);
return v_target_417_;
}
else
{
lean_object* v_xs_420_; lean_object* v_es_421_; lean_object* v___x_422_; lean_object* v_source_423_; lean_object* v_target_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v_xs_420_ = lean_ensure_exclusive_array(v_source_416_);
v_es_421_ = lean_array_fget_borrowed(v_xs_420_, v_i_415_);
v___x_422_ = lean_box(0);
v_source_423_ = lean_array_fset_exclusive_no_dec(v_xs_420_, v_i_415_, v___x_422_);
v_target_424_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(v_target_417_, v_es_421_);
v___x_425_ = lean_unsigned_to_nat(1u);
v___x_426_ = lean_nat_add(v_i_415_, v___x_425_);
lean_dec(v_i_415_);
v_i_415_ = v___x_426_;
v_source_416_ = v_source_423_;
v_target_417_ = v_target_424_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(lean_object* v_data_428_){
_start:
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v_nbuckets_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_429_ = lean_array_get_size(v_data_428_);
v___x_430_ = lean_unsigned_to_nat(2u);
v_nbuckets_431_ = lean_nat_mul(v___x_429_, v___x_430_);
v___x_432_ = lean_unsigned_to_nat(0u);
v___x_433_ = lean_box(0);
v___x_434_ = lean_mk_array(v_nbuckets_431_, v___x_433_);
v___x_435_ = lean_array_propagate_mark(v_data_428_, v___x_434_);
v___x_436_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(v___x_432_, v_data_428_, v___x_435_);
return v___x_436_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(lean_object* v_a_437_, lean_object* v_x_438_){
_start:
{
if (!lean_is_scalar(v_x_438_))
{
lean_object* v_key_440_; lean_object* v_tail_441_; uint8_t v___x_442_; 
v_key_440_ = lean_ctor_get(v_x_438_, 0);
v_tail_441_ = lean_ctor_get(v_x_438_, 2);
v___x_442_ = lean_name_eq(v_key_440_, v_a_437_);
if (v___x_442_ == 0)
{
v_x_438_ = v_tail_441_;
goto _start;
}
else
{
return v___x_442_;
}
}
else
{
uint8_t v___x_439_; 
v___x_439_ = 0;
return v___x_439_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg___boxed(lean_object* v_a_444_, lean_object* v_x_445_){
_start:
{
uint8_t v_res_446_; lean_object* v_r_447_; 
v_res_446_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(v_a_444_, v_x_445_);
lean_dec(v_x_445_);
lean_dec(v_a_444_);
v_r_447_ = lean_box(v_res_446_);
return v_r_447_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(lean_object* v_a_448_, lean_object* v_b_449_, lean_object* v_x_450_){
_start:
{
if (!lean_is_scalar(v_x_450_))
{
lean_object* v_key_451_; lean_object* v_value_452_; lean_object* v_tail_453_; lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_465_; 
v_key_451_ = lean_ctor_get(v_x_450_, 0);
v_value_452_ = lean_ctor_get(v_x_450_, 1);
v_tail_453_ = lean_ctor_get(v_x_450_, 2);
v_isSharedCheck_465_ = !lean_is_exclusive(v_x_450_);
if (v_isSharedCheck_465_ == 0)
{
v___x_455_ = v_x_450_;
v_isShared_456_ = v_isSharedCheck_465_;
goto v_resetjp_454_;
}
else
{
lean_inc(v_tail_453_);
lean_inc(v_value_452_);
lean_inc(v_key_451_);
lean_dec(v_x_450_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_465_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
uint8_t v___x_457_; 
v___x_457_ = lean_name_eq(v_key_451_, v_a_448_);
if (v___x_457_ == 0)
{
lean_object* v___x_458_; lean_object* v___x_460_; 
v___x_458_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(v_a_448_, v_b_449_, v_tail_453_);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 2, v___x_458_);
v___x_460_ = v___x_455_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v_key_451_);
lean_ctor_set(v_reuseFailAlloc_461_, 1, v_value_452_);
lean_ctor_set(v_reuseFailAlloc_461_, 2, v___x_458_);
v___x_460_ = v_reuseFailAlloc_461_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
return v___x_460_;
}
}
else
{
lean_object* v___x_463_; 
lean_dec(v_value_452_);
lean_dec(v_key_451_);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 1, v_b_449_);
lean_ctor_set(v___x_455_, 0, v_a_448_);
v___x_463_ = v___x_455_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v_a_448_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v_b_449_);
lean_ctor_set(v_reuseFailAlloc_464_, 2, v_tail_453_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
return v___x_463_;
}
}
}
}
else
{
lean_dec(v_b_449_);
lean_dec(v_a_448_);
return v_x_450_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(lean_object* v_m_466_, lean_object* v_a_467_, lean_object* v_b_468_){
_start:
{
lean_object* v_size_469_; lean_object* v_buckets_470_; lean_object* v___x_472_; uint8_t v_isShared_473_; uint8_t v_isSharedCheck_516_; 
v_size_469_ = lean_ctor_get(v_m_466_, 0);
v_buckets_470_ = lean_ctor_get(v_m_466_, 1);
v_isSharedCheck_516_ = !lean_is_exclusive(v_m_466_);
if (v_isSharedCheck_516_ == 0)
{
v___x_472_ = v_m_466_;
v_isShared_473_ = v_isSharedCheck_516_;
goto v_resetjp_471_;
}
else
{
lean_inc(v_buckets_470_);
lean_inc(v_size_469_);
lean_dec(v_m_466_);
v___x_472_ = lean_box(0);
v_isShared_473_ = v_isSharedCheck_516_;
goto v_resetjp_471_;
}
v_resetjp_471_:
{
lean_object* v___x_474_; uint64_t v___y_476_; 
v___x_474_ = lean_array_get_size(v_buckets_470_);
if (lean_obj_tag(v_a_467_) == 0)
{
uint64_t v___x_514_; 
v___x_514_ = 1723ULL;
v___y_476_ = v___x_514_;
goto v___jp_475_;
}
else
{
uint64_t v_hash_515_; 
v_hash_515_ = lean_ctor_get_uint64(v_a_467_, sizeof(void*)*2);
v___y_476_ = v_hash_515_;
goto v___jp_475_;
}
v___jp_475_:
{
uint64_t v___x_477_; uint64_t v___x_478_; uint64_t v_fold_479_; uint64_t v___x_480_; uint64_t v___x_481_; uint64_t v___x_482_; size_t v___x_483_; size_t v___x_484_; size_t v___x_485_; size_t v___x_486_; size_t v___x_487_; lean_object* v_bkt_488_; uint8_t v___x_489_; 
v___x_477_ = 32ULL;
v___x_478_ = lean_uint64_shift_right(v___y_476_, v___x_477_);
v_fold_479_ = lean_uint64_xor(v___y_476_, v___x_478_);
v___x_480_ = 16ULL;
v___x_481_ = lean_uint64_shift_right(v_fold_479_, v___x_480_);
v___x_482_ = lean_uint64_xor(v_fold_479_, v___x_481_);
v___x_483_ = lean_uint64_to_usize(v___x_482_);
v___x_484_ = lean_usize_of_nat(v___x_474_);
v___x_485_ = ((size_t)1ULL);
v___x_486_ = lean_usize_sub(v___x_484_, v___x_485_);
v___x_487_ = lean_usize_land(v___x_483_, v___x_486_);
v_bkt_488_ = lean_array_uget_borrowed(v_buckets_470_, v___x_487_);
v___x_489_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(v_a_467_, v_bkt_488_);
if (v___x_489_ == 0)
{
lean_object* v___x_490_; lean_object* v_size_x27_491_; lean_object* v___x_492_; lean_object* v_buckets_x27_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_490_ = lean_unsigned_to_nat(1u);
v_size_x27_491_ = lean_nat_add(v_size_469_, v___x_490_);
lean_dec(v_size_469_);
lean_inc(v_bkt_488_);
v___x_492_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_492_, 0, v_a_467_);
lean_ctor_set(v___x_492_, 1, v_b_468_);
lean_ctor_set(v___x_492_, 2, v_bkt_488_);
v_buckets_x27_493_ = lean_array_uset(v_buckets_470_, v___x_487_, v___x_492_);
v___x_494_ = lean_unsigned_to_nat(4u);
v___x_495_ = lean_nat_mul(v_size_x27_491_, v___x_494_);
v___x_496_ = lean_unsigned_to_nat(3u);
v___x_497_ = lean_nat_div(v___x_495_, v___x_496_);
lean_dec(v___x_495_);
v___x_498_ = lean_array_get_size(v_buckets_x27_493_);
v___x_499_ = lean_nat_dec_le(v___x_497_, v___x_498_);
lean_dec(v___x_497_);
if (v___x_499_ == 0)
{
lean_object* v_val_500_; lean_object* v___x_502_; 
v_val_500_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(v_buckets_x27_493_);
if (v_isShared_473_ == 0)
{
lean_ctor_set(v___x_472_, 1, v_val_500_);
lean_ctor_set(v___x_472_, 0, v_size_x27_491_);
v___x_502_ = v___x_472_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v_size_x27_491_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v_val_500_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
return v___x_502_;
}
}
else
{
lean_object* v___x_505_; 
if (v_isShared_473_ == 0)
{
lean_ctor_set(v___x_472_, 1, v_buckets_x27_493_);
lean_ctor_set(v___x_472_, 0, v_size_x27_491_);
v___x_505_ = v___x_472_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v_size_x27_491_);
lean_ctor_set(v_reuseFailAlloc_506_, 1, v_buckets_x27_493_);
v___x_505_ = v_reuseFailAlloc_506_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
return v___x_505_;
}
}
}
else
{
lean_object* v___x_507_; lean_object* v_buckets_x27_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_512_; 
lean_inc(v_bkt_488_);
v___x_507_ = lean_box(0);
v_buckets_x27_508_ = lean_array_uset(v_buckets_470_, v___x_487_, v___x_507_);
v___x_509_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(v_a_467_, v_b_468_, v_bkt_488_);
v___x_510_ = lean_array_uset(v_buckets_x27_508_, v___x_487_, v___x_509_);
if (v_isShared_473_ == 0)
{
lean_ctor_set(v___x_472_, 1, v___x_510_);
v___x_512_ = v___x_472_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v_size_469_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v___x_510_);
v___x_512_ = v_reuseFailAlloc_513_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
return v___x_512_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(lean_object* v_x_517_, lean_object* v_x_518_, lean_object* v_x_519_){
_start:
{
uint8_t v_stage_u2081_520_; 
v_stage_u2081_520_ = lean_ctor_get_uint8(v_x_517_, sizeof(void*)*2);
if (v_stage_u2081_520_ == 0)
{
lean_object* v_map_u2081_521_; lean_object* v_map_u2082_522_; lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_530_; 
v_map_u2081_521_ = lean_ctor_get(v_x_517_, 0);
v_map_u2082_522_ = lean_ctor_get(v_x_517_, 1);
v_isSharedCheck_530_ = !lean_is_exclusive(v_x_517_);
if (v_isSharedCheck_530_ == 0)
{
v___x_524_ = v_x_517_;
v_isShared_525_ = v_isSharedCheck_530_;
goto v_resetjp_523_;
}
else
{
lean_inc(v_map_u2082_522_);
lean_inc(v_map_u2081_521_);
lean_dec(v_x_517_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_530_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v___x_526_; lean_object* v___x_528_; 
v___x_526_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(v_map_u2082_522_, v_x_518_, v_x_519_);
if (v_isShared_525_ == 0)
{
lean_ctor_set(v___x_524_, 1, v___x_526_);
v___x_528_ = v___x_524_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_map_u2081_521_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v___x_526_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, sizeof(void*)*2, v_stage_u2081_520_);
v___x_528_ = v_reuseFailAlloc_529_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
return v___x_528_;
}
}
}
else
{
lean_object* v_map_u2081_531_; lean_object* v_map_u2082_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_540_; 
v_map_u2081_531_ = lean_ctor_get(v_x_517_, 0);
v_map_u2082_532_ = lean_ctor_get(v_x_517_, 1);
v_isSharedCheck_540_ = !lean_is_exclusive(v_x_517_);
if (v_isSharedCheck_540_ == 0)
{
v___x_534_ = v_x_517_;
v_isShared_535_ = v_isSharedCheck_540_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_map_u2082_532_);
lean_inc(v_map_u2081_531_);
lean_dec(v_x_517_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_540_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_536_; lean_object* v___x_538_; 
v___x_536_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(v_map_u2081_531_, v_x_518_, v_x_519_);
if (v_isShared_535_ == 0)
{
lean_ctor_set(v___x_534_, 0, v___x_536_);
v___x_538_ = v___x_534_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v___x_536_);
lean_ctor_set(v_reuseFailAlloc_539_, 1, v_map_u2082_532_);
lean_ctor_set_uint8(v_reuseFailAlloc_539_, sizeof(void*)*2, v_stage_u2081_520_);
v___x_538_ = v_reuseFailAlloc_539_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
return v___x_538_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(lean_object* v_a_541_, lean_object* v_x_542_){
_start:
{
if (!lean_is_scalar(v_x_542_))
{
lean_object* v_key_544_; lean_object* v_value_545_; lean_object* v_tail_546_; uint8_t v___x_547_; 
v_key_544_ = lean_ctor_get(v_x_542_, 0);
v_value_545_ = lean_ctor_get(v_x_542_, 1);
v_tail_546_ = lean_ctor_get(v_x_542_, 2);
v___x_547_ = lean_name_eq(v_key_544_, v_a_541_);
if (v___x_547_ == 0)
{
v_x_542_ = v_tail_546_;
goto _start;
}
else
{
lean_object* v___x_549_; 
lean_inc(v_value_545_);
v___x_549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_549_, 0, v_value_545_);
return v___x_549_;
}
}
else
{
lean_object* v___x_543_; 
v___x_543_ = lean_box(0);
return v___x_543_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_a_550_, lean_object* v_x_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(v_a_550_, v_x_551_);
lean_dec(v_x_551_);
lean_dec(v_a_550_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(lean_object* v_m_553_, lean_object* v_a_554_){
_start:
{
lean_object* v_buckets_555_; lean_object* v___x_556_; uint64_t v___y_558_; 
v_buckets_555_ = lean_ctor_get(v_m_553_, 1);
v___x_556_ = lean_array_get_size(v_buckets_555_);
if (lean_obj_tag(v_a_554_) == 0)
{
uint64_t v___x_572_; 
v___x_572_ = 1723ULL;
v___y_558_ = v___x_572_;
goto v___jp_557_;
}
else
{
uint64_t v_hash_573_; 
v_hash_573_ = lean_ctor_get_uint64(v_a_554_, sizeof(void*)*2);
v___y_558_ = v_hash_573_;
goto v___jp_557_;
}
v___jp_557_:
{
uint64_t v___x_559_; uint64_t v___x_560_; uint64_t v_fold_561_; uint64_t v___x_562_; uint64_t v___x_563_; uint64_t v___x_564_; size_t v___x_565_; size_t v___x_566_; size_t v___x_567_; size_t v___x_568_; size_t v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_559_ = 32ULL;
v___x_560_ = lean_uint64_shift_right(v___y_558_, v___x_559_);
v_fold_561_ = lean_uint64_xor(v___y_558_, v___x_560_);
v___x_562_ = 16ULL;
v___x_563_ = lean_uint64_shift_right(v_fold_561_, v___x_562_);
v___x_564_ = lean_uint64_xor(v_fold_561_, v___x_563_);
v___x_565_ = lean_uint64_to_usize(v___x_564_);
v___x_566_ = lean_usize_of_nat(v___x_556_);
v___x_567_ = ((size_t)1ULL);
v___x_568_ = lean_usize_sub(v___x_566_, v___x_567_);
v___x_569_ = lean_usize_land(v___x_565_, v___x_568_);
v___x_570_ = lean_array_uget_borrowed(v_buckets_555_, v___x_569_);
v___x_571_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(v_a_554_, v___x_570_);
return v___x_571_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg___boxed(lean_object* v_m_574_, lean_object* v_a_575_){
_start:
{
lean_object* v_res_576_; 
v_res_576_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_m_574_, v_a_575_);
lean_dec(v_a_575_);
lean_dec_ref(v_m_574_);
return v_res_576_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_keys_577_, lean_object* v_vals_578_, lean_object* v_k_579_, lean_object* v_miss_580_, size_t v_i_581_){
_start:
{
size_t v___x_582_; uint8_t v___x_583_; 
v___x_582_ = lean_array_size(v_keys_577_);
v___x_583_ = lean_usize_dec_lt(v_i_581_, v___x_582_);
if (v___x_583_ == 0)
{
lean_inc(v_miss_580_);
return v_miss_580_;
}
else
{
lean_object* v_key_584_; uint8_t v___x_585_; 
v_key_584_ = lean_array_uget_borrowed(v_keys_577_, v_i_581_);
v___x_585_ = lean_name_eq(v_k_579_, v_key_584_);
if (v___x_585_ == 0)
{
size_t v___x_586_; size_t v___x_587_; 
v___x_586_ = ((size_t)1ULL);
v___x_587_ = lean_usize_add(v_i_581_, v___x_586_);
v_i_581_ = v___x_587_;
goto _start;
}
else
{
lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_589_ = lean_array_uget_borrowed(v_vals_578_, v_i_581_);
lean_inc(v___x_589_);
v___x_590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_590_, 0, v___x_589_);
return v___x_590_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_keys_591_, lean_object* v_vals_592_, lean_object* v_k_593_, lean_object* v_miss_594_, lean_object* v_i_595_){
_start:
{
size_t v_i_boxed_596_; lean_object* v_res_597_; 
v_i_boxed_596_ = lean_unbox_usize(v_i_595_);
lean_dec(v_i_595_);
v_res_597_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_591_, v_vals_592_, v_k_593_, v_miss_594_, v_i_boxed_596_);
lean_dec(v_miss_594_);
lean_dec(v_k_593_);
lean_dec_ref(v_vals_592_);
lean_dec_ref(v_keys_591_);
return v_res_597_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(lean_object* v_x_598_, size_t v_x_599_, lean_object* v_x_600_){
_start:
{
if (lean_ptr_tag(v_x_598_) == 0)
{
lean_object* v_es_601_; lean_object* v___x_602_; size_t v___x_603_; size_t v___x_604_; lean_object* v_j_605_; lean_object* v___x_606_; 
v_es_601_ = lean_ctor_get(v_x_598_, 0);
v___x_602_ = lean_box(2);
v___x_603_ = ((size_t)31ULL);
v___x_604_ = lean_usize_land(v_x_599_, v___x_603_);
v_j_605_ = lean_usize_to_nat(v___x_604_);
v___x_606_ = lean_array_get_borrowed(v___x_602_, v_es_601_, v_j_605_);
lean_dec(v_j_605_);
switch(lean_obj_tag(v___x_606_))
{
case 0:
{
lean_object* v_key_607_; lean_object* v_val_608_; uint8_t v___x_609_; 
v_key_607_ = lean_ctor_get(v___x_606_, 0);
v_val_608_ = lean_ctor_get(v___x_606_, 1);
v___x_609_ = lean_name_eq(v_x_600_, v_key_607_);
if (v___x_609_ == 0)
{
lean_object* v___x_610_; 
v___x_610_ = lean_box(0);
return v___x_610_;
}
else
{
lean_object* v___x_611_; 
lean_inc(v_val_608_);
v___x_611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_611_, 0, v_val_608_);
return v___x_611_;
}
}
case 1:
{
lean_object* v_node_612_; size_t v___x_613_; size_t v___x_614_; 
v_node_612_ = lean_ctor_get(v___x_606_, 0);
v___x_613_ = ((size_t)5ULL);
v___x_614_ = lean_usize_shift_right(v_x_599_, v___x_613_);
v_x_598_ = v_node_612_;
v_x_599_ = v___x_614_;
goto _start;
}
case 2:
{
lean_object* v___x_616_; 
v___x_616_ = lean_box(0);
return v___x_616_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_617_; lean_object* v_vs_618_; lean_object* v___x_619_; size_t v_i_620_; lean_object* v___x_621_; 
v_ks_617_ = lean_ctor_get(v_x_598_, 0);
v_vs_618_ = lean_ctor_get(v_x_598_, 1);
v___x_619_ = lean_box(0);
v_i_620_ = ((size_t)0ULL);
v___x_621_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(v_ks_617_, v_vs_618_, v_x_600_, v___x_619_, v_i_620_);
return v___x_621_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_622_, lean_object* v_x_623_, lean_object* v_x_624_){
_start:
{
size_t v_x_1539__boxed_625_; lean_object* v_res_626_; 
v_x_1539__boxed_625_ = lean_unbox_usize(v_x_623_);
lean_dec(v_x_623_);
v_res_626_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(v_x_622_, v_x_1539__boxed_625_, v_x_624_);
lean_dec(v_x_624_);
lean_dec_ref(v_x_622_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(lean_object* v_x_627_, lean_object* v_x_628_){
_start:
{
uint64_t v___y_630_; 
if (lean_obj_tag(v_x_628_) == 0)
{
uint64_t v___x_633_; 
v___x_633_ = 1723ULL;
v___y_630_ = v___x_633_;
goto v___jp_629_;
}
else
{
uint64_t v_hash_634_; 
v_hash_634_ = lean_ctor_get_uint64(v_x_628_, sizeof(void*)*2);
v___y_630_ = v_hash_634_;
goto v___jp_629_;
}
v___jp_629_:
{
size_t v___x_631_; lean_object* v___x_632_; 
v___x_631_ = lean_uint64_to_usize(v___y_630_);
v___x_632_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(v_x_627_, v___x_631_, v_x_628_);
return v___x_632_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg___boxed(lean_object* v_x_635_, lean_object* v_x_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(v_x_635_, v_x_636_);
lean_dec(v_x_636_);
lean_dec_ref(v_x_635_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(lean_object* v_x_638_, lean_object* v_x_639_){
_start:
{
uint8_t v_stage_u2081_640_; 
v_stage_u2081_640_ = lean_ctor_get_uint8(v_x_638_, sizeof(void*)*2);
if (v_stage_u2081_640_ == 0)
{
lean_object* v_map_u2081_641_; lean_object* v_map_u2082_642_; lean_object* v___x_643_; 
v_map_u2081_641_ = lean_ctor_get(v_x_638_, 0);
v_map_u2082_642_ = lean_ctor_get(v_x_638_, 1);
v___x_643_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(v_map_u2082_642_, v_x_639_);
if (!lean_is_scalar(v___x_643_))
{
return v___x_643_;
}
else
{
lean_object* v___x_644_; 
v___x_644_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_map_u2081_641_, v_x_639_);
return v___x_644_;
}
}
else
{
lean_object* v_map_u2081_645_; lean_object* v___x_646_; 
v_map_u2081_645_ = lean_ctor_get(v_x_638_, 0);
v___x_646_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_map_u2081_645_, v_x_639_);
return v___x_646_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg___boxed(lean_object* v_x_647_, lean_object* v_x_648_){
_start:
{
lean_object* v_res_649_; 
v_res_649_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v_x_647_, v_x_648_);
lean_dec(v_x_648_);
lean_dec_ref(v_x_647_);
return v_res_649_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_addAliasEntry_spec__2(lean_object* v_a_650_, lean_object* v_x_651_){
_start:
{
if (!lean_is_scalar(v_x_651_))
{
lean_object* v_head_653_; lean_object* v_tail_654_; uint8_t v___x_655_; 
v_head_653_ = lean_ctor_get(v_x_651_, 0);
v_tail_654_ = lean_ctor_get(v_x_651_, 1);
v___x_655_ = lean_name_eq(v_a_650_, v_head_653_);
if (v___x_655_ == 0)
{
v_x_651_ = v_tail_654_;
goto _start;
}
else
{
return v___x_655_;
}
}
else
{
uint8_t v___x_652_; 
v___x_652_ = 0;
return v___x_652_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_addAliasEntry_spec__2___boxed(lean_object* v_a_657_, lean_object* v_x_658_){
_start:
{
uint8_t v_res_659_; lean_object* v_r_660_; 
v_res_659_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_a_657_, v_x_658_);
lean_dec(v_x_658_);
lean_dec(v_a_657_);
v_r_660_ = lean_box(v_res_659_);
return v_r_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_addAliasEntry(lean_object* v_s_661_, lean_object* v_e_662_){
_start:
{
lean_object* v_fst_663_; lean_object* v_snd_664_; lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_680_; 
v_fst_663_ = lean_ctor_get(v_e_662_, 0);
v_snd_664_ = lean_ctor_get(v_e_662_, 1);
v_isSharedCheck_680_ = !lean_is_exclusive(v_e_662_);
if (v_isSharedCheck_680_ == 0)
{
v___x_666_ = v_e_662_;
v_isShared_667_ = v_isSharedCheck_680_;
goto v_resetjp_665_;
}
else
{
lean_inc(v_snd_664_);
lean_inc(v_fst_663_);
lean_dec(v_e_662_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_680_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
lean_object* v___x_668_; 
v___x_668_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v_s_661_, v_fst_663_);
if (!lean_is_scalar(v___x_668_))
{
lean_object* v_val_674_; uint8_t v___x_675_; 
v_val_674_ = lean_ctor_get(v___x_668_, 0);
lean_inc(v_val_674_);
lean_dec_ref_known(v___x_668_, 1);
v___x_675_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_snd_664_, v_val_674_);
if (v___x_675_ == 0)
{
lean_object* v___x_677_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set_tag(v___x_666_, 1);
lean_ctor_set(v___x_666_, 1, v_val_674_);
lean_ctor_set(v___x_666_, 0, v_snd_664_);
v___x_677_ = v___x_666_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v_snd_664_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_val_674_);
v___x_677_ = v_reuseFailAlloc_679_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
lean_object* v___x_678_; 
v___x_678_ = l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(v_s_661_, v_fst_663_, v___x_677_);
return v___x_678_;
}
}
else
{
lean_dec(v_val_674_);
lean_del_object(v___x_666_);
lean_dec(v_snd_664_);
lean_dec(v_fst_663_);
return v_s_661_;
}
}
else
{
lean_object* v___x_669_; lean_object* v___x_671_; 
v___x_669_ = lean_box(0);
if (v_isShared_667_ == 0)
{
lean_ctor_set_tag(v___x_666_, 1);
lean_ctor_set(v___x_666_, 1, v___x_669_);
lean_ctor_set(v___x_666_, 0, v_snd_664_);
v___x_671_ = v___x_666_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_snd_664_);
lean_ctor_set(v_reuseFailAlloc_673_, 1, v___x_669_);
v___x_671_ = v_reuseFailAlloc_673_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
lean_object* v___x_672_; 
v___x_672_ = l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(v_s_661_, v_fst_663_, v___x_671_);
return v___x_672_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0(lean_object* v_00_u03b2_681_, lean_object* v_x_682_, lean_object* v_x_683_){
_start:
{
lean_object* v___x_684_; 
v___x_684_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v_x_682_, v_x_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___boxed(lean_object* v_00_u03b2_685_, lean_object* v_x_686_, lean_object* v_x_687_){
_start:
{
lean_object* v_res_688_; 
v_res_688_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0(v_00_u03b2_685_, v_x_686_, v_x_687_);
lean_dec(v_x_687_);
lean_dec_ref(v_x_686_);
return v_res_688_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1(lean_object* v_00_u03b2_689_, lean_object* v_x_690_, lean_object* v_x_691_, lean_object* v_x_692_){
_start:
{
lean_object* v___x_693_; 
v___x_693_ = l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(v_x_690_, v_x_691_, v_x_692_);
return v___x_693_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0(lean_object* v_00_u03b2_694_, lean_object* v_x_695_, lean_object* v_x_696_){
_start:
{
lean_object* v___x_697_; 
v___x_697_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(v_x_695_, v_x_696_);
return v___x_697_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___boxed(lean_object* v_00_u03b2_698_, lean_object* v_x_699_, lean_object* v_x_700_){
_start:
{
lean_object* v_res_701_; 
v_res_701_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0(v_00_u03b2_698_, v_x_699_, v_x_700_);
lean_dec(v_x_700_);
lean_dec_ref(v_x_699_);
return v_res_701_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1(lean_object* v_00_u03b2_702_, lean_object* v_m_703_, lean_object* v_a_704_){
_start:
{
lean_object* v___x_705_; 
v___x_705_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_m_703_, v_a_704_);
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___boxed(lean_object* v_00_u03b2_706_, lean_object* v_m_707_, lean_object* v_a_708_){
_start:
{
lean_object* v_res_709_; 
v_res_709_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1(v_00_u03b2_706_, v_m_707_, v_a_708_);
lean_dec(v_a_708_);
lean_dec_ref(v_m_707_);
return v_res_709_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3(lean_object* v_00_u03b2_710_, lean_object* v_x_711_, lean_object* v_x_712_, lean_object* v_x_713_){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(v_x_711_, v_x_712_, v_x_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4(lean_object* v_00_u03b2_715_, lean_object* v_m_716_, lean_object* v_a_717_, lean_object* v_b_718_){
_start:
{
lean_object* v___x_719_; 
v___x_719_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(v_m_716_, v_a_717_, v_b_718_);
return v___x_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_720_, lean_object* v_x_721_, size_t v_x_722_, lean_object* v_x_723_){
_start:
{
lean_object* v___x_724_; 
v___x_724_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(v_x_721_, v_x_722_, v_x_723_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_725_, lean_object* v_x_726_, lean_object* v_x_727_, lean_object* v_x_728_){
_start:
{
size_t v_x_1704__boxed_729_; lean_object* v_res_730_; 
v_x_1704__boxed_729_ = lean_unbox_usize(v_x_727_);
lean_dec(v_x_727_);
v_res_730_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1(v_00_u03b2_725_, v_x_726_, v_x_1704__boxed_729_, v_x_728_);
lean_dec(v_x_728_);
lean_dec_ref(v_x_726_);
return v_res_730_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_731_, lean_object* v_a_732_, lean_object* v_x_733_){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(v_a_732_, v_x_733_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_735_, lean_object* v_a_736_, lean_object* v_x_737_){
_start:
{
lean_object* v_res_738_; 
v_res_738_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3(v_00_u03b2_735_, v_a_736_, v_x_737_);
lean_dec(v_x_737_);
lean_dec(v_a_736_);
return v_res_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_739_, lean_object* v_x_740_, size_t v_x_741_, size_t v_x_742_, lean_object* v_x_743_, lean_object* v_x_744_){
_start:
{
lean_object* v___x_745_; 
v___x_745_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_x_740_, v_x_741_, v_x_742_, v_x_743_, v_x_744_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b2_746_, lean_object* v_x_747_, lean_object* v_x_748_, lean_object* v_x_749_, lean_object* v_x_750_, lean_object* v_x_751_){
_start:
{
size_t v_x_1720__boxed_752_; size_t v_x_1721__boxed_753_; lean_object* v_res_754_; 
v_x_1720__boxed_752_ = lean_unbox_usize(v_x_748_);
lean_dec(v_x_748_);
v_x_1721__boxed_753_ = lean_unbox_usize(v_x_749_);
lean_dec(v_x_749_);
v_res_754_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6(v_00_u03b2_746_, v_x_747_, v_x_1720__boxed_752_, v_x_1721__boxed_753_, v_x_750_, v_x_751_);
return v_res_754_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8(lean_object* v_00_u03b2_755_, lean_object* v_a_756_, lean_object* v_x_757_){
_start:
{
uint8_t v___x_758_; 
v___x_758_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(v_a_756_, v_x_757_);
return v___x_758_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___boxed(lean_object* v_00_u03b2_759_, lean_object* v_a_760_, lean_object* v_x_761_){
_start:
{
uint8_t v_res_762_; lean_object* v_r_763_; 
v_res_762_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8(v_00_u03b2_759_, v_a_760_, v_x_761_);
lean_dec(v_x_761_);
lean_dec(v_a_760_);
v_r_763_ = lean_box(v_res_762_);
return v_r_763_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9(lean_object* v_00_u03b2_764_, lean_object* v_data_765_){
_start:
{
lean_object* v___x_766_; 
v___x_766_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(v_data_765_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10(lean_object* v_00_u03b2_767_, lean_object* v_a_768_, lean_object* v_b_769_, lean_object* v_x_770_){
_start:
{
lean_object* v___x_771_; 
v___x_771_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(v_a_768_, v_b_769_, v_x_770_);
return v___x_771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_772_, lean_object* v_keys_773_, lean_object* v_vals_774_, lean_object* v_heq_775_, lean_object* v_k_776_, lean_object* v_miss_777_, size_t v_i_778_){
_start:
{
lean_object* v___x_779_; 
v___x_779_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_773_, v_vals_774_, v_k_776_, v_miss_777_, v_i_778_);
return v___x_779_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b2_780_, lean_object* v_keys_781_, lean_object* v_vals_782_, lean_object* v_heq_783_, lean_object* v_k_784_, lean_object* v_miss_785_, lean_object* v_i_786_){
_start:
{
size_t v_i_boxed_787_; lean_object* v_res_788_; 
v_i_boxed_787_ = lean_unbox_usize(v_i_786_);
lean_dec(v_i_786_);
v_res_788_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4(v_00_u03b2_780_, v_keys_781_, v_vals_782_, v_heq_783_, v_k_784_, v_miss_785_, v_i_boxed_787_);
lean_dec(v_miss_785_);
lean_dec(v_k_784_);
lean_dec_ref(v_vals_782_);
lean_dec_ref(v_keys_781_);
return v_res_788_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9(lean_object* v_00_u03b2_789_, lean_object* v_n_790_, lean_object* v_k_791_, lean_object* v_v_792_){
_start:
{
lean_object* v___x_793_; 
v___x_793_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9___redArg(v_n_790_, v_k_791_, v_v_792_);
return v___x_793_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10(lean_object* v_00_u03b2_794_, size_t v_depth_795_, lean_object* v_keys_796_, lean_object* v_vals_797_, lean_object* v_heq_798_, lean_object* v_i_799_, lean_object* v_entries_800_){
_start:
{
lean_object* v___x_801_; 
v___x_801_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(v_depth_795_, v_keys_796_, v_vals_797_, v_i_799_, v_entries_800_);
return v___x_801_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___boxed(lean_object* v_00_u03b2_802_, lean_object* v_depth_803_, lean_object* v_keys_804_, lean_object* v_vals_805_, lean_object* v_heq_806_, lean_object* v_i_807_, lean_object* v_entries_808_){
_start:
{
size_t v_depth_boxed_809_; lean_object* v_res_810_; 
v_depth_boxed_809_ = lean_unbox_usize(v_depth_803_);
lean_dec(v_depth_803_);
v_res_810_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10(v_00_u03b2_802_, v_depth_boxed_809_, v_keys_804_, v_vals_805_, v_heq_806_, v_i_807_, v_entries_808_);
lean_dec_ref(v_vals_805_);
lean_dec_ref(v_keys_804_);
return v_res_810_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14(lean_object* v_00_u03b2_811_, lean_object* v_i_812_, lean_object* v_source_813_, lean_object* v_target_814_){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(v_i_812_, v_source_813_, v_target_814_);
return v___x_815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11(lean_object* v_00_u03b2_816_, lean_object* v_x_817_, lean_object* v_x_818_, lean_object* v_x_819_, lean_object* v_x_820_){
_start:
{
lean_object* v___x_821_; 
v___x_821_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11___redArg(v_x_817_, v_x_818_, v_x_819_, v_x_820_);
return v___x_821_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16(lean_object* v_00_u03b2_822_, lean_object* v_x_823_, lean_object* v_x_824_){
_start:
{
lean_object* v___x_825_; 
v___x_825_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(v_x_823_, v_x_824_);
return v___x_825_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(lean_object* v_m_826_){
_start:
{
uint8_t v_stage_u2081_827_; 
v_stage_u2081_827_ = lean_ctor_get_uint8(v_m_826_, sizeof(void*)*2);
if (v_stage_u2081_827_ == 0)
{
return v_m_826_;
}
else
{
lean_object* v_map_u2081_828_; lean_object* v_map_u2082_829_; lean_object* v___x_831_; uint8_t v_isShared_832_; uint8_t v_isSharedCheck_837_; 
v_map_u2081_828_ = lean_ctor_get(v_m_826_, 0);
v_map_u2082_829_ = lean_ctor_get(v_m_826_, 1);
v_isSharedCheck_837_ = !lean_is_exclusive(v_m_826_);
if (v_isSharedCheck_837_ == 0)
{
v___x_831_ = v_m_826_;
v_isShared_832_ = v_isSharedCheck_837_;
goto v_resetjp_830_;
}
else
{
lean_inc(v_map_u2082_829_);
lean_inc(v_map_u2081_828_);
lean_dec(v_m_826_);
v___x_831_ = lean_box(0);
v_isShared_832_ = v_isSharedCheck_837_;
goto v_resetjp_830_;
}
v_resetjp_830_:
{
uint8_t v___x_833_; lean_object* v___x_835_; 
v___x_833_ = 0;
if (v_isShared_832_ == 0)
{
v___x_835_ = v___x_831_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v_map_u2081_828_);
lean_ctor_set(v_reuseFailAlloc_836_, 1, v_map_u2082_829_);
v___x_835_ = v_reuseFailAlloc_836_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
lean_ctor_set_uint8(v___x_835_, sizeof(void*)*2, v___x_833_);
return v___x_835_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1(lean_object* v_00_u03b2_838_, lean_object* v_m_839_){
_start:
{
lean_object* v___x_840_; 
v___x_840_ = l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(v_m_839_);
return v___x_840_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(lean_object* v_es_841_){
_start:
{
lean_object* v___x_842_; 
v___x_842_ = lean_array_mk(v_es_841_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_as_843_, size_t v_i_844_, size_t v_stop_845_, lean_object* v_b_846_){
_start:
{
uint8_t v___x_847_; 
v___x_847_ = lean_usize_dec_eq(v_i_844_, v_stop_845_);
if (v___x_847_ == 0)
{
lean_object* v___x_848_; lean_object* v___x_849_; size_t v___x_850_; size_t v___x_851_; 
v___x_848_ = lean_array_uget_borrowed(v_as_843_, v_i_844_);
lean_inc(v___x_848_);
v___x_849_ = l_Lean_addAliasEntry(v_b_846_, v___x_848_);
v___x_850_ = ((size_t)1ULL);
v___x_851_ = lean_usize_add(v_i_844_, v___x_850_);
v_i_844_ = v___x_851_;
v_b_846_ = v___x_849_;
goto _start;
}
else
{
return v_b_846_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_as_853_, lean_object* v_i_854_, lean_object* v_stop_855_, lean_object* v_b_856_){
_start:
{
size_t v_i_boxed_857_; size_t v_stop_boxed_858_; lean_object* v_res_859_; 
v_i_boxed_857_ = lean_unbox_usize(v_i_854_);
lean_dec(v_i_854_);
v_stop_boxed_858_ = lean_unbox_usize(v_stop_855_);
lean_dec(v_stop_855_);
v_res_859_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(v_as_853_, v_i_boxed_857_, v_stop_boxed_858_, v_b_856_);
lean_dec_ref(v_as_853_);
return v_res_859_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(lean_object* v_as_860_, size_t v_i_861_, size_t v_stop_862_, lean_object* v_b_863_){
_start:
{
lean_object* v___y_865_; uint8_t v___x_869_; 
v___x_869_ = lean_usize_dec_eq(v_i_861_, v_stop_862_);
if (v___x_869_ == 0)
{
lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; uint8_t v___x_873_; 
v___x_870_ = lean_array_uget_borrowed(v_as_860_, v_i_861_);
v___x_871_ = lean_unsigned_to_nat(0u);
v___x_872_ = lean_array_get_size(v___x_870_);
v___x_873_ = lean_nat_dec_lt(v___x_871_, v___x_872_);
if (v___x_873_ == 0)
{
v___y_865_ = v_b_863_;
goto v___jp_864_;
}
else
{
size_t v___x_874_; size_t v___x_875_; lean_object* v___x_876_; 
v___x_874_ = ((size_t)0ULL);
v___x_875_ = lean_usize_of_nat(v___x_872_);
v___x_876_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(v___x_870_, v___x_874_, v___x_875_, v_b_863_);
v___y_865_ = v___x_876_;
goto v___jp_864_;
}
}
else
{
return v_b_863_;
}
v___jp_864_:
{
size_t v___x_866_; size_t v___x_867_; 
v___x_866_ = ((size_t)1ULL);
v___x_867_ = lean_usize_add(v_i_861_, v___x_866_);
v_i_861_ = v___x_867_;
v_b_863_ = v___y_865_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object* v_as_877_, lean_object* v_i_878_, lean_object* v_stop_879_, lean_object* v_b_880_){
_start:
{
size_t v_i_boxed_881_; size_t v_stop_boxed_882_; lean_object* v_res_883_; 
v_i_boxed_881_ = lean_unbox_usize(v_i_878_);
lean_dec(v_i_878_);
v_stop_boxed_882_ = lean_unbox_usize(v_stop_879_);
lean_dec(v_stop_879_);
v_res_883_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(v_as_877_, v_i_boxed_881_, v_stop_boxed_882_, v_b_880_);
lean_dec_ref(v_as_877_);
return v_res_883_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(lean_object* v_initState_884_, lean_object* v_as_885_){
_start:
{
lean_object* v___x_886_; lean_object* v___x_887_; uint8_t v___x_888_; 
v___x_886_ = lean_unsigned_to_nat(0u);
v___x_887_ = lean_array_get_size(v_as_885_);
v___x_888_ = lean_nat_dec_lt(v___x_886_, v___x_887_);
if (v___x_888_ == 0)
{
return v_initState_884_;
}
else
{
size_t v___x_889_; size_t v___x_890_; lean_object* v___x_891_; 
v___x_889_ = ((size_t)0ULL);
v___x_890_ = lean_usize_of_nat(v___x_887_);
v___x_891_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(v_as_885_, v___x_889_, v___x_890_, v_initState_884_);
return v___x_891_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0___boxed(lean_object* v_initState_892_, lean_object* v_as_893_){
_start:
{
lean_object* v_res_894_; 
v_res_894_ = l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(v_initState_892_, v_as_893_);
lean_dec_ref(v_as_893_);
return v_res_894_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v___x_895_ = lean_box(0);
v___x_896_ = lean_unsigned_to_nat(16u);
v___x_897_ = lean_mk_array(v___x_896_, v___x_895_);
return v___x_897_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; 
v___x_898_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_899_ = lean_unsigned_to_nat(0u);
v___x_900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_899_);
lean_ctor_set(v___x_900_, 1, v___x_898_);
return v___x_900_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_901_; 
v___x_901_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_901_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_902_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_903_, 0, v___x_902_);
return v___x_903_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; uint8_t v___x_906_; lean_object* v___x_907_; 
v___x_904_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_905_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_906_ = 1;
v___x_907_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_907_, 0, v___x_905_);
lean_ctor_set(v___x_907_, 1, v___x_904_);
lean_ctor_set_uint8(v___x_907_, sizeof(void*)*2, v___x_906_);
return v___x_907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(lean_object* v_es_908_){
_start:
{
lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; 
v___x_909_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_910_ = l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(v___x_909_, v_es_908_);
v___x_911_ = l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(v___x_910_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed(lean_object* v_es_912_){
_start:
{
lean_object* v_res_913_; 
v_res_913_ = l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(v_es_912_);
lean_dec_ref(v_es_912_);
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_930_; lean_object* v___x_931_; 
v___x_930_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_));
v___x_931_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_930_);
return v___x_931_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed(lean_object* v_a_932_){
_start:
{
lean_object* v_res_933_; 
v_res_933_ = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_();
return v_res_933_;
}
}
LEAN_EXPORT lean_object* l_Lean_addAlias___lam__0(lean_object* v_addEntryFn_934_, lean_object* v___x_935_, lean_object* v_s_936_){
_start:
{
lean_object* v_importedEntries_937_; lean_object* v_state_938_; lean_object* v___x_940_; uint8_t v_isShared_941_; uint8_t v_isSharedCheck_946_; 
v_importedEntries_937_ = lean_ctor_get(v_s_936_, 0);
v_state_938_ = lean_ctor_get(v_s_936_, 1);
v_isSharedCheck_946_ = !lean_is_exclusive(v_s_936_);
if (v_isSharedCheck_946_ == 0)
{
v___x_940_ = v_s_936_;
v_isShared_941_ = v_isSharedCheck_946_;
goto v_resetjp_939_;
}
else
{
lean_inc(v_state_938_);
lean_inc(v_importedEntries_937_);
lean_dec(v_s_936_);
v___x_940_ = lean_box(0);
v_isShared_941_ = v_isSharedCheck_946_;
goto v_resetjp_939_;
}
v_resetjp_939_:
{
lean_object* v_state_942_; lean_object* v___x_944_; 
v_state_942_ = lean_apply_2(v_addEntryFn_934_, v_state_938_, v___x_935_);
if (v_isShared_941_ == 0)
{
lean_ctor_set(v___x_940_, 1, v_state_942_);
v___x_944_ = v___x_940_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_945_; 
v_reuseFailAlloc_945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_945_, 0, v_importedEntries_937_);
lean_ctor_set(v_reuseFailAlloc_945_, 1, v_state_942_);
v___x_944_ = v_reuseFailAlloc_945_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
return v___x_944_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addAlias(lean_object* v_env_947_, lean_object* v_a_948_, lean_object* v_e_949_){
_start:
{
lean_object* v___x_950_; lean_object* v_toEnvExtension_951_; lean_object* v_addEntryFn_952_; lean_object* v_asyncMode_953_; uint8_t v_logWrites_954_; lean_object* v___x_955_; lean_object* v___f_956_; lean_object* v___x_957_; uint8_t v___x_958_; 
v___x_950_ = l_Lean_aliasExtension;
v_toEnvExtension_951_ = lean_ctor_get(v___x_950_, 0);
v_addEntryFn_952_ = lean_ctor_get(v___x_950_, 3);
v_asyncMode_953_ = lean_ctor_get(v_toEnvExtension_951_, 2);
v_logWrites_954_ = lean_ctor_get_uint8(v_toEnvExtension_951_, sizeof(void*)*6);
v___x_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_955_, 0, v_a_948_);
lean_ctor_set(v___x_955_, 1, v_e_949_);
lean_inc(v_addEntryFn_952_);
v___f_956_ = lean_alloc_closure((void*)(l_Lean_addAlias___lam__0), 3, 2);
lean_closure_set(v___f_956_, 0, v_addEntryFn_952_);
lean_closure_set(v___f_956_, 1, v___x_955_);
v___x_957_ = lean_box(0);
v___x_958_ = 1;
if (v_logWrites_954_ == 0)
{
lean_object* v___x_959_; 
lean_inc_ref(v_toEnvExtension_951_);
v___x_959_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_951_, v_env_947_, v___f_956_, v_asyncMode_953_, v___x_957_, v___x_958_);
return v___x_959_;
}
else
{
lean_object* v___x_960_; lean_object* v___x_961_; 
lean_inc_ref_n(v_toEnvExtension_951_, 2);
v___x_960_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_951_, v_env_947_);
lean_dec_ref(v_env_947_);
v___x_961_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_951_, v___x_960_, v___f_956_, v_asyncMode_953_, v___x_957_, v___x_958_);
return v___x_961_;
}
}
}
static lean_object* _init_l_Lean_getAliasState___closed__0(void){
_start:
{
lean_object* v___x_962_; 
v___x_962_ = l_Lean_SMap_instInhabited___redArg();
return v___x_962_;
}
}
static lean_object* _init_l_Lean_getAliasState___closed__1(void){
_start:
{
lean_object* v___x_963_; lean_object* v___x_964_; 
v___x_963_ = lean_obj_once(&l_Lean_getAliasState___closed__0, &l_Lean_getAliasState___closed__0_once, _init_l_Lean_getAliasState___closed__0);
v___x_964_ = lean_thunk_pure(v___x_963_);
return v___x_964_;
}
}
static lean_object* _init_l_Lean_getAliasState___closed__2(void){
_start:
{
lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_965_ = lean_obj_once(&l_Lean_getAliasState___closed__1, &l_Lean_getAliasState___closed__1_once, _init_l_Lean_getAliasState___closed__1);
v___x_966_ = lean_box(0);
v___x_967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_967_, 0, v___x_966_);
lean_ctor_set(v___x_967_, 1, v___x_965_);
return v___x_967_;
}
}
static lean_object* _init_l_Lean_getAliasState___closed__3(void){
_start:
{
lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_968_ = lean_obj_once(&l_Lean_getAliasState___closed__2, &l_Lean_getAliasState___closed__2_once, _init_l_Lean_getAliasState___closed__2);
v___x_969_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_968_);
return v___x_969_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAliasState(lean_object* v_env_970_){
_start:
{
lean_object* v___x_971_; lean_object* v_toEnvExtension_972_; lean_object* v_asyncMode_973_; lean_object* v___x_974_; uint8_t v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v_state_978_; lean_object* v_snd_979_; lean_object* v___x_980_; 
v___x_971_ = l_Lean_aliasExtension;
v_toEnvExtension_972_ = lean_ctor_get(v___x_971_, 0);
v_asyncMode_973_ = lean_ctor_get(v_toEnvExtension_972_, 2);
v___x_974_ = lean_box(0);
v___x_975_ = 0;
v___x_976_ = lean_obj_once(&l_Lean_getAliasState___closed__3, &l_Lean_getAliasState___closed__3_once, _init_l_Lean_getAliasState___closed__3);
v___x_977_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_976_, v_toEnvExtension_972_, v_env_970_, v_asyncMode_973_, v___x_974_, v___x_975_);
v_state_978_ = lean_ctor_get(v___x_977_, 1);
lean_inc(v_state_978_);
lean_dec(v___x_977_);
v_snd_979_ = lean_ctor_get(v_state_978_, 1);
lean_inc(v_snd_979_);
lean_dec(v_state_978_);
v___x_980_ = lean_thunk_get_own(v_snd_979_);
lean_dec(v_snd_979_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAliasState___boxed(lean_object* v_env_981_){
_start:
{
lean_object* v_res_982_; 
v_res_982_ = l_Lean_getAliasState(v_env_981_);
lean_dec_ref(v_env_981_);
return v_res_982_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_getAliases_spec__0(lean_object* v_env_983_, uint8_t v_skipProtected_984_, lean_object* v_a_985_, lean_object* v_a_986_){
_start:
{
if (!lean_is_scalar(v_a_985_))
{
lean_object* v_head_988_; lean_object* v_tail_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_1000_; 
v_head_988_ = lean_ctor_get(v_a_985_, 0);
v_tail_989_ = lean_ctor_get(v_a_985_, 1);
v_isSharedCheck_1000_ = !lean_is_exclusive(v_a_985_);
if (v_isSharedCheck_1000_ == 0)
{
v___x_991_ = v_a_985_;
v_isShared_992_ = v_isSharedCheck_1000_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_tail_989_);
lean_inc(v_head_988_);
lean_dec(v_a_985_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_1000_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
uint8_t v___x_993_; 
lean_inc(v_head_988_);
v___x_993_ = l_Lean_isProtected(v_env_983_, v_head_988_);
if (v___x_993_ == 0)
{
if (v_skipProtected_984_ == 0)
{
lean_del_object(v___x_991_);
lean_dec(v_head_988_);
v_a_985_ = v_tail_989_;
goto _start;
}
else
{
lean_object* v___x_996_; 
if (v_isShared_992_ == 0)
{
lean_ctor_set(v___x_991_, 1, v_a_986_);
v___x_996_ = v___x_991_;
goto v_reusejp_995_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v_head_988_);
lean_ctor_set(v_reuseFailAlloc_998_, 1, v_a_986_);
v___x_996_ = v_reuseFailAlloc_998_;
goto v_reusejp_995_;
}
v_reusejp_995_:
{
v_a_985_ = v_tail_989_;
v_a_986_ = v___x_996_;
goto _start;
}
}
}
else
{
lean_del_object(v___x_991_);
lean_dec(v_head_988_);
v_a_985_ = v_tail_989_;
goto _start;
}
}
}
else
{
lean_object* v___x_987_; 
v___x_987_ = l_List_reverse___redArg(v_a_986_);
return v___x_987_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_getAliases_spec__0___boxed(lean_object* v_env_1001_, lean_object* v_skipProtected_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_){
_start:
{
uint8_t v_skipProtected_boxed_1005_; lean_object* v_res_1006_; 
v_skipProtected_boxed_1005_ = lean_unbox(v_skipProtected_1002_);
v_res_1006_ = l_List_filterTR_loop___at___00Lean_getAliases_spec__0(v_env_1001_, v_skipProtected_boxed_1005_, v_a_1003_, v_a_1004_);
lean_dec_ref(v_env_1001_);
return v_res_1006_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAliases(lean_object* v_env_1007_, lean_object* v_a_1008_, uint8_t v_skipProtected_1009_){
_start:
{
lean_object* v___x_1010_; lean_object* v_toEnvExtension_1011_; lean_object* v_asyncMode_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; uint8_t v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v_state_1018_; lean_object* v_snd_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; 
v___x_1010_ = l_Lean_aliasExtension;
v_toEnvExtension_1011_ = lean_ctor_get(v___x_1010_, 0);
v_asyncMode_1012_ = lean_ctor_get(v_toEnvExtension_1011_, 2);
v___x_1013_ = lean_box(0);
v___x_1014_ = lean_box(0);
v___x_1015_ = 0;
v___x_1016_ = lean_obj_once(&l_Lean_getAliasState___closed__3, &l_Lean_getAliasState___closed__3_once, _init_l_Lean_getAliasState___closed__3);
v___x_1017_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1016_, v_toEnvExtension_1011_, v_env_1007_, v_asyncMode_1012_, v___x_1013_, v___x_1015_);
v_state_1018_ = lean_ctor_get(v___x_1017_, 1);
lean_inc(v_state_1018_);
lean_dec(v___x_1017_);
v_snd_1019_ = lean_ctor_get(v_state_1018_, 1);
lean_inc(v_snd_1019_);
lean_dec(v_state_1018_);
v___x_1020_ = lean_thunk_get_own(v_snd_1019_);
lean_dec(v_snd_1019_);
v___x_1021_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v___x_1020_, v_a_1008_);
lean_dec(v___x_1020_);
if (!lean_is_scalar(v___x_1021_))
{
if (v_skipProtected_1009_ == 0)
{
lean_object* v_val_1022_; 
v_val_1022_ = lean_ctor_get(v___x_1021_, 0);
lean_inc(v_val_1022_);
lean_dec_ref_known(v___x_1021_, 1);
return v_val_1022_;
}
else
{
lean_object* v_val_1023_; lean_object* v___x_1024_; 
v_val_1023_ = lean_ctor_get(v___x_1021_, 0);
lean_inc(v_val_1023_);
lean_dec_ref_known(v___x_1021_, 1);
v___x_1024_ = l_List_filterTR_loop___at___00Lean_getAliases_spec__0(v_env_1007_, v_skipProtected_1009_, v_val_1023_, v___x_1014_);
return v___x_1024_;
}
}
else
{
return v___x_1014_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAliases___boxed(lean_object* v_env_1025_, lean_object* v_a_1026_, lean_object* v_skipProtected_1027_){
_start:
{
uint8_t v_skipProtected_boxed_1028_; lean_object* v_res_1029_; 
v_skipProtected_boxed_1028_ = lean_unbox(v_skipProtected_1027_);
v_res_1029_ = l_Lean_getAliases(v_env_1025_, v_a_1026_, v_skipProtected_boxed_1028_);
lean_dec(v_a_1026_);
lean_dec_ref(v_env_1025_);
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases___lam__0(lean_object* v_e_1030_, lean_object* v_as_1031_, lean_object* v_a_1032_, lean_object* v_es_1033_){
_start:
{
uint8_t v___x_1034_; 
v___x_1034_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_e_1030_, v_es_1033_);
if (v___x_1034_ == 0)
{
lean_dec(v_a_1032_);
return v_as_1031_;
}
else
{
lean_object* v___x_1035_; 
v___x_1035_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1035_, 0, v_a_1032_);
lean_ctor_set(v___x_1035_, 1, v_as_1031_);
return v___x_1035_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases___lam__0___boxed(lean_object* v_e_1036_, lean_object* v_as_1037_, lean_object* v_a_1038_, lean_object* v_es_1039_){
_start:
{
lean_object* v_res_1040_; 
v_res_1040_ = l_Lean_getRevAliases___lam__0(v_e_1036_, v_as_1037_, v_a_1038_, v_es_1039_);
lean_dec(v_es_1039_);
lean_dec(v_e_1036_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(lean_object* v_f_1041_, lean_object* v_keys_1042_, lean_object* v_vals_1043_, lean_object* v_i_1044_, lean_object* v_acc_1045_){
_start:
{
lean_object* v___x_1046_; uint8_t v___x_1047_; 
v___x_1046_ = lean_array_get_size(v_keys_1042_);
v___x_1047_ = lean_nat_dec_lt(v_i_1044_, v___x_1046_);
if (v___x_1047_ == 0)
{
lean_dec(v_i_1044_);
lean_dec(v_f_1041_);
return v_acc_1045_;
}
else
{
lean_object* v_k_1048_; lean_object* v_v_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; 
v_k_1048_ = lean_array_fget_borrowed(v_keys_1042_, v_i_1044_);
v_v_1049_ = lean_array_fget_borrowed(v_vals_1043_, v_i_1044_);
lean_inc(v_f_1041_);
lean_inc(v_v_1049_);
lean_inc(v_k_1048_);
v___x_1050_ = lean_apply_3(v_f_1041_, v_acc_1045_, v_k_1048_, v_v_1049_);
v___x_1051_ = lean_unsigned_to_nat(1u);
v___x_1052_ = lean_nat_add(v_i_1044_, v___x_1051_);
lean_dec(v_i_1044_);
v_i_1044_ = v___x_1052_;
v_acc_1045_ = v___x_1050_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_f_1054_, lean_object* v_keys_1055_, lean_object* v_vals_1056_, lean_object* v_i_1057_, lean_object* v_acc_1058_){
_start:
{
lean_object* v_res_1059_; 
v_res_1059_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1054_, v_keys_1055_, v_vals_1056_, v_i_1057_, v_acc_1058_);
lean_dec_ref(v_vals_1056_);
lean_dec_ref(v_keys_1055_);
return v_res_1059_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_f_1060_, lean_object* v_as_1061_, size_t v_i_1062_, size_t v_stop_1063_, lean_object* v_b_1064_){
_start:
{
lean_object* v___y_1066_; uint8_t v___x_1070_; 
v___x_1070_ = lean_usize_dec_eq(v_i_1062_, v_stop_1063_);
if (v___x_1070_ == 0)
{
lean_object* v___x_1071_; 
v___x_1071_ = lean_array_uget_borrowed(v_as_1061_, v_i_1062_);
switch(lean_obj_tag(v___x_1071_))
{
case 0:
{
lean_object* v_key_1072_; lean_object* v_val_1073_; lean_object* v___x_1074_; 
v_key_1072_ = lean_ctor_get(v___x_1071_, 0);
v_val_1073_ = lean_ctor_get(v___x_1071_, 1);
lean_inc(v_f_1060_);
lean_inc(v_val_1073_);
lean_inc(v_key_1072_);
v___x_1074_ = lean_apply_3(v_f_1060_, v_b_1064_, v_key_1072_, v_val_1073_);
v___y_1066_ = v___x_1074_;
goto v___jp_1065_;
}
case 1:
{
lean_object* v_node_1075_; lean_object* v___x_1076_; 
v_node_1075_ = lean_ctor_get(v___x_1071_, 0);
lean_inc(v_f_1060_);
v___x_1076_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1060_, v_node_1075_, v_b_1064_);
v___y_1066_ = v___x_1076_;
goto v___jp_1065_;
}
case 2:
{
v___y_1066_ = v_b_1064_;
goto v___jp_1065_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_f_1060_);
return v_b_1064_;
}
v___jp_1065_:
{
size_t v___x_1067_; size_t v___x_1068_; 
v___x_1067_ = ((size_t)1ULL);
v___x_1068_ = lean_usize_add(v_i_1062_, v___x_1067_);
v_i_1062_ = v___x_1068_;
v_b_1064_ = v___y_1066_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_f_1077_, lean_object* v_x_1078_, lean_object* v_x_1079_){
_start:
{
if (lean_ptr_tag(v_x_1078_) == 0)
{
lean_object* v_es_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; uint8_t v___x_1083_; 
v_es_1080_ = lean_ctor_get(v_x_1078_, 0);
v___x_1081_ = lean_unsigned_to_nat(0u);
v___x_1082_ = lean_array_get_size(v_es_1080_);
v___x_1083_ = lean_nat_dec_lt(v___x_1081_, v___x_1082_);
if (v___x_1083_ == 0)
{
lean_dec(v_f_1077_);
return v_x_1079_;
}
else
{
size_t v___x_1084_; size_t v___x_1085_; lean_object* v___x_1086_; 
v___x_1084_ = ((size_t)0ULL);
v___x_1085_ = lean_usize_of_nat(v___x_1082_);
v___x_1086_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1077_, v_es_1080_, v___x_1084_, v___x_1085_, v_x_1079_);
return v___x_1086_;
}
}
else
{
lean_object* v_ks_1087_; lean_object* v_vs_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v_ks_1087_ = lean_ctor_get(v_x_1078_, 0);
v_vs_1088_ = lean_ctor_get(v_x_1078_, 1);
v___x_1089_ = lean_unsigned_to_nat(0u);
v___x_1090_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1077_, v_ks_1087_, v_vs_1088_, v___x_1089_, v_x_1079_);
return v___x_1090_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_f_1091_, lean_object* v_x_1092_, lean_object* v_x_1093_){
_start:
{
lean_object* v_res_1094_; 
v_res_1094_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1091_, v_x_1092_, v_x_1093_);
lean_dec_ref(v_x_1092_);
return v_res_1094_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object* v_f_1095_, lean_object* v_as_1096_, lean_object* v_i_1097_, lean_object* v_stop_1098_, lean_object* v_b_1099_){
_start:
{
size_t v_i_boxed_1100_; size_t v_stop_boxed_1101_; lean_object* v_res_1102_; 
v_i_boxed_1100_ = lean_unbox_usize(v_i_1097_);
lean_dec(v_i_1097_);
v_stop_boxed_1101_ = lean_unbox_usize(v_stop_1098_);
lean_dec(v_stop_1098_);
v_res_1102_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1095_, v_as_1096_, v_i_boxed_1100_, v_stop_boxed_1101_, v_b_1099_);
lean_dec_ref(v_as_1096_);
return v_res_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___lam__0(lean_object* v_f_1103_, lean_object* v_x1_1104_, lean_object* v_x2_1105_, lean_object* v_x3_1106_){
_start:
{
lean_object* v___x_1107_; 
v___x_1107_ = lean_apply_3(v_f_1103_, v_x1_1104_, v_x2_1105_, v_x3_1106_);
return v___x_1107_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(lean_object* v_map_1108_, lean_object* v_f_1109_, lean_object* v_init_1110_){
_start:
{
lean_object* v___f_1111_; lean_object* v___x_1112_; 
v___f_1111_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1111_, 0, v_f_1109_);
v___x_1112_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v___f_1111_, v_map_1108_, v_init_1110_);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___boxed(lean_object* v_map_1113_, lean_object* v_f_1114_, lean_object* v_init_1115_){
_start:
{
lean_object* v_res_1116_; 
v_res_1116_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_1113_, v_f_1114_, v_init_1115_);
lean_dec_ref(v_map_1113_);
return v_res_1116_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(lean_object* v_f_1117_, lean_object* v_x_1118_, lean_object* v_x_1119_){
_start:
{
if (!lean_is_scalar(v_x_1119_))
{
lean_object* v_key_1120_; lean_object* v_value_1121_; lean_object* v_tail_1122_; lean_object* v___x_1123_; 
v_key_1120_ = lean_ctor_get(v_x_1119_, 0);
lean_inc(v_key_1120_);
v_value_1121_ = lean_ctor_get(v_x_1119_, 1);
lean_inc(v_value_1121_);
v_tail_1122_ = lean_ctor_get(v_x_1119_, 2);
lean_inc(v_tail_1122_);
lean_dec_ref_known(v_x_1119_, 3);
lean_inc(v_f_1117_);
v___x_1123_ = lean_apply_3(v_f_1117_, v_x_1118_, v_key_1120_, v_value_1121_);
v_x_1118_ = v___x_1123_;
v_x_1119_ = v_tail_1122_;
goto _start;
}
else
{
lean_dec(v_f_1117_);
return v_x_1118_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(lean_object* v_f_1125_, lean_object* v_as_1126_, size_t v_i_1127_, size_t v_stop_1128_, lean_object* v_b_1129_){
_start:
{
uint8_t v___x_1130_; 
v___x_1130_ = lean_usize_dec_eq(v_i_1127_, v_stop_1128_);
if (v___x_1130_ == 0)
{
lean_object* v___x_1131_; lean_object* v___x_1132_; size_t v___x_1133_; size_t v___x_1134_; 
v___x_1131_ = lean_array_uget_borrowed(v_as_1126_, v_i_1127_);
lean_inc(v___x_1131_);
lean_inc(v_f_1125_);
v___x_1132_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(v_f_1125_, v_b_1129_, v___x_1131_);
v___x_1133_ = ((size_t)1ULL);
v___x_1134_ = lean_usize_add(v_i_1127_, v___x_1133_);
v_i_1127_ = v___x_1134_;
v_b_1129_ = v___x_1132_;
goto _start;
}
else
{
lean_dec(v_f_1125_);
return v_b_1129_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg___boxed(lean_object* v_f_1136_, lean_object* v_as_1137_, lean_object* v_i_1138_, lean_object* v_stop_1139_, lean_object* v_b_1140_){
_start:
{
size_t v_i_boxed_1141_; size_t v_stop_boxed_1142_; lean_object* v_res_1143_; 
v_i_boxed_1141_ = lean_unbox_usize(v_i_1138_);
lean_dec(v_i_1138_);
v_stop_boxed_1142_ = lean_unbox_usize(v_stop_1139_);
lean_dec(v_stop_1139_);
v_res_1143_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(v_f_1136_, v_as_1137_, v_i_boxed_1141_, v_stop_boxed_1142_, v_b_1140_);
lean_dec_ref(v_as_1137_);
return v_res_1143_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(lean_object* v_f_1144_, lean_object* v_init_1145_, lean_object* v_m_1146_){
_start:
{
lean_object* v_map_u2081_1147_; lean_object* v_map_u2082_1148_; lean_object* v_buckets_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; uint8_t v___x_1152_; 
v_map_u2081_1147_ = lean_ctor_get(v_m_1146_, 0);
v_map_u2082_1148_ = lean_ctor_get(v_m_1146_, 1);
v_buckets_1149_ = lean_ctor_get(v_map_u2081_1147_, 1);
v___x_1150_ = lean_unsigned_to_nat(0u);
v___x_1151_ = lean_array_get_size(v_buckets_1149_);
v___x_1152_ = lean_nat_dec_lt(v___x_1150_, v___x_1151_);
if (v___x_1152_ == 0)
{
lean_object* v___x_1153_; 
v___x_1153_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_u2082_1148_, v_f_1144_, v_init_1145_);
return v___x_1153_;
}
else
{
size_t v___x_1154_; size_t v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___x_1154_ = ((size_t)0ULL);
v___x_1155_ = lean_usize_of_nat(v___x_1151_);
lean_inc(v_f_1144_);
v___x_1156_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(v_f_1144_, v_buckets_1149_, v___x_1154_, v___x_1155_, v_init_1145_);
v___x_1157_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_u2082_1148_, v_f_1144_, v___x_1156_);
return v___x_1157_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg___boxed(lean_object* v_f_1158_, lean_object* v_init_1159_, lean_object* v_m_1160_){
_start:
{
lean_object* v_res_1161_; 
v_res_1161_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(v_f_1158_, v_init_1159_, v_m_1160_);
lean_dec_ref(v_m_1160_);
return v_res_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases(lean_object* v_env_1162_, lean_object* v_e_1163_){
_start:
{
lean_object* v___x_1164_; lean_object* v_toEnvExtension_1165_; lean_object* v_asyncMode_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; uint8_t v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v_state_1172_; lean_object* v_snd_1173_; lean_object* v___f_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; 
v___x_1164_ = l_Lean_aliasExtension;
v_toEnvExtension_1165_ = lean_ctor_get(v___x_1164_, 0);
v_asyncMode_1166_ = lean_ctor_get(v_toEnvExtension_1165_, 2);
v___x_1167_ = lean_box(0);
v___x_1168_ = lean_box(0);
v___x_1169_ = 0;
v___x_1170_ = lean_obj_once(&l_Lean_getAliasState___closed__3, &l_Lean_getAliasState___closed__3_once, _init_l_Lean_getAliasState___closed__3);
v___x_1171_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1170_, v_toEnvExtension_1165_, v_env_1162_, v_asyncMode_1166_, v___x_1167_, v___x_1169_);
v_state_1172_ = lean_ctor_get(v___x_1171_, 1);
lean_inc(v_state_1172_);
lean_dec(v___x_1171_);
v_snd_1173_ = lean_ctor_get(v_state_1172_, 1);
lean_inc(v_snd_1173_);
lean_dec(v_state_1172_);
v___f_1174_ = lean_alloc_closure((void*)(l_Lean_getRevAliases___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1174_, 0, v_e_1163_);
v___x_1175_ = lean_thunk_get_own(v_snd_1173_);
lean_dec(v_snd_1173_);
v___x_1176_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(v___f_1174_, v___x_1168_, v___x_1175_);
lean_dec(v___x_1175_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases___boxed(lean_object* v_env_1177_, lean_object* v_e_1178_){
_start:
{
lean_object* v_res_1179_; 
v_res_1179_ = l_Lean_getRevAliases(v_env_1177_, v_e_1178_);
lean_dec_ref(v_env_1177_);
return v_res_1179_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0(lean_object* v_00_u03b2_1180_, lean_object* v_00_u03c3_1181_, lean_object* v_f_1182_, lean_object* v_init_1183_, lean_object* v_m_1184_){
_start:
{
lean_object* v___x_1185_; 
v___x_1185_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(v_f_1182_, v_init_1183_, v_m_1184_);
return v___x_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___boxed(lean_object* v_00_u03b2_1186_, lean_object* v_00_u03c3_1187_, lean_object* v_f_1188_, lean_object* v_init_1189_, lean_object* v_m_1190_){
_start:
{
lean_object* v_res_1191_; 
v_res_1191_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0(v_00_u03b2_1186_, v_00_u03c3_1187_, v_f_1188_, v_init_1189_, v_m_1190_);
lean_dec_ref(v_m_1190_);
return v_res_1191_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0(lean_object* v_00_u03b2_1192_, lean_object* v_00_u03c3_1193_, lean_object* v_f_1194_, lean_object* v_x_1195_, lean_object* v_x_1196_){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(v_f_1194_, v_x_1195_, v_x_1196_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1(lean_object* v_00_u03c3_1198_, lean_object* v_00_u03b2_1199_, lean_object* v_map_1200_, lean_object* v_f_1201_, lean_object* v_init_1202_){
_start:
{
lean_object* v___x_1203_; 
v___x_1203_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_1200_, v_f_1201_, v_init_1202_);
return v___x_1203_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___boxed(lean_object* v_00_u03c3_1204_, lean_object* v_00_u03b2_1205_, lean_object* v_map_1206_, lean_object* v_f_1207_, lean_object* v_init_1208_){
_start:
{
lean_object* v_res_1209_; 
v_res_1209_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1(v_00_u03c3_1204_, v_00_u03b2_1205_, v_map_1206_, v_f_1207_, v_init_1208_);
lean_dec_ref(v_map_1206_);
return v_res_1209_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2(lean_object* v_00_u03b2_1210_, lean_object* v_00_u03c3_1211_, lean_object* v_f_1212_, lean_object* v_as_1213_, size_t v_i_1214_, size_t v_stop_1215_, lean_object* v_b_1216_){
_start:
{
lean_object* v___x_1217_; 
v___x_1217_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(v_f_1212_, v_as_1213_, v_i_1214_, v_stop_1215_, v_b_1216_);
return v___x_1217_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1218_, lean_object* v_00_u03c3_1219_, lean_object* v_f_1220_, lean_object* v_as_1221_, lean_object* v_i_1222_, lean_object* v_stop_1223_, lean_object* v_b_1224_){
_start:
{
size_t v_i_boxed_1225_; size_t v_stop_boxed_1226_; lean_object* v_res_1227_; 
v_i_boxed_1225_ = lean_unbox_usize(v_i_1222_);
lean_dec(v_i_1222_);
v_stop_boxed_1226_ = lean_unbox_usize(v_stop_1223_);
lean_dec(v_stop_1223_);
v_res_1227_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2(v_00_u03b2_1218_, v_00_u03c3_1219_, v_f_1220_, v_as_1221_, v_i_boxed_1225_, v_stop_boxed_1226_, v_b_1224_);
lean_dec_ref(v_as_1221_);
return v_res_1227_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg(lean_object* v_map_1228_, lean_object* v_f_1229_, lean_object* v_init_1230_){
_start:
{
lean_object* v___x_1231_; 
v___x_1231_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1229_, v_map_1228_, v_init_1230_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_map_1232_, lean_object* v_f_1233_, lean_object* v_init_1234_){
_start:
{
lean_object* v_res_1235_; 
v_res_1235_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg(v_map_1232_, v_f_1233_, v_init_1234_);
lean_dec_ref(v_map_1232_);
return v_res_1235_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2(lean_object* v_00_u03c3_1236_, lean_object* v_00_u03b2_1237_, lean_object* v_map_1238_, lean_object* v_f_1239_, lean_object* v_init_1240_){
_start:
{
lean_object* v___x_1241_; 
v___x_1241_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1239_, v_map_1238_, v_init_1240_);
return v___x_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03c3_1242_, lean_object* v_00_u03b2_1243_, lean_object* v_map_1244_, lean_object* v_f_1245_, lean_object* v_init_1246_){
_start:
{
lean_object* v_res_1247_; 
v_res_1247_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2(v_00_u03c3_1242_, v_00_u03b2_1243_, v_map_1244_, v_f_1245_, v_init_1246_);
lean_dec_ref(v_map_1244_);
return v_res_1247_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03c3_1248_, lean_object* v_00_u03b1_1249_, lean_object* v_00_u03b2_1250_, lean_object* v_f_1251_, lean_object* v_x_1252_, lean_object* v_x_1253_){
_start:
{
lean_object* v___x_1254_; 
v___x_1254_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1251_, v_x_1252_, v_x_1253_);
return v___x_1254_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03c3_1255_, lean_object* v_00_u03b1_1256_, lean_object* v_00_u03b2_1257_, lean_object* v_f_1258_, lean_object* v_x_1259_, lean_object* v_x_1260_){
_start:
{
lean_object* v_res_1261_; 
v_res_1261_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3(v_00_u03c3_1255_, v_00_u03b1_1256_, v_00_u03b2_1257_, v_f_1258_, v_x_1259_, v_x_1260_);
lean_dec_ref(v_x_1259_);
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b1_1262_, lean_object* v_00_u03b2_1263_, lean_object* v_00_u03c3_1264_, lean_object* v_f_1265_, lean_object* v_as_1266_, size_t v_i_1267_, size_t v_stop_1268_, lean_object* v_b_1269_){
_start:
{
lean_object* v___x_1270_; 
v___x_1270_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1265_, v_as_1266_, v_i_1267_, v_stop_1268_, v_b_1269_);
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1271_, lean_object* v_00_u03b2_1272_, lean_object* v_00_u03c3_1273_, lean_object* v_f_1274_, lean_object* v_as_1275_, lean_object* v_i_1276_, lean_object* v_stop_1277_, lean_object* v_b_1278_){
_start:
{
size_t v_i_boxed_1279_; size_t v_stop_boxed_1280_; lean_object* v_res_1281_; 
v_i_boxed_1279_ = lean_unbox_usize(v_i_1276_);
lean_dec(v_i_1276_);
v_stop_boxed_1280_ = lean_unbox_usize(v_stop_1277_);
lean_dec(v_stop_1277_);
v_res_1281_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5(v_00_u03b1_1271_, v_00_u03b2_1272_, v_00_u03c3_1273_, v_f_1274_, v_as_1275_, v_i_boxed_1279_, v_stop_boxed_1280_, v_b_1278_);
lean_dec_ref(v_as_1275_);
return v_res_1281_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6(lean_object* v_00_u03c3_1282_, lean_object* v_00_u03b1_1283_, lean_object* v_00_u03b2_1284_, lean_object* v_f_1285_, lean_object* v_keys_1286_, lean_object* v_vals_1287_, lean_object* v_heq_1288_, lean_object* v_i_1289_, lean_object* v_acc_1290_){
_start:
{
lean_object* v___x_1291_; 
v___x_1291_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1285_, v_keys_1286_, v_vals_1287_, v_i_1289_, v_acc_1290_);
return v___x_1291_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03c3_1292_, lean_object* v_00_u03b1_1293_, lean_object* v_00_u03b2_1294_, lean_object* v_f_1295_, lean_object* v_keys_1296_, lean_object* v_vals_1297_, lean_object* v_heq_1298_, lean_object* v_i_1299_, lean_object* v_acc_1300_){
_start:
{
lean_object* v_res_1301_; 
v_res_1301_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6(v_00_u03c3_1292_, v_00_u03b1_1293_, v_00_u03b2_1294_, v_f_1295_, v_keys_1296_, v_vals_1297_, v_heq_1298_, v_i_1299_, v_acc_1300_);
lean_dec_ref(v_vals_1297_);
lean_dec_ref(v_keys_1296_);
return v_res_1301_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(lean_object* v_env_1302_, uint8_t v_mayBeReserved_1303_, lean_object* v_declName_1304_){
_start:
{
uint8_t v___x_1308_; 
v___x_1308_ = l_Lean_Environment_containsOnBranch(v_env_1302_, v_declName_1304_);
if (v___x_1308_ == 0)
{
if (v_mayBeReserved_1303_ == 0)
{
goto v___jp_1305_;
}
else
{
uint8_t v___x_1309_; 
v___x_1309_ = lean_is_reserved_name(v_env_1302_, v_declName_1304_);
if (v___x_1309_ == 0)
{
goto v___jp_1305_;
}
else
{
return v___x_1309_;
}
}
}
else
{
return v___x_1308_;
}
v___jp_1305_:
{
uint8_t v___x_1306_; uint8_t v___x_1307_; 
v___x_1306_ = 1;
v___x_1307_ = l_Lean_Environment_contains(v_env_1302_, v_declName_1304_, v___x_1306_);
return v___x_1307_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved___boxed(lean_object* v_env_1310_, lean_object* v_mayBeReserved_1311_, lean_object* v_declName_1312_){
_start:
{
uint8_t v_mayBeReserved_boxed_1313_; uint8_t v_res_1314_; lean_object* v_r_1315_; 
v_mayBeReserved_boxed_1313_ = lean_unbox(v_mayBeReserved_1311_);
v_res_1314_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1310_, v_mayBeReserved_boxed_1313_, v_declName_1312_);
lean_dec(v_declName_1312_);
lean_dec_ref(v_env_1310_);
v_r_1315_ = lean_box(v_res_1314_);
return v_r_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(lean_object* v_name_1316_, lean_object* v_decl_1317_, lean_object* v_ref_1318_){
_start:
{
lean_object* v_defValue_1320_; lean_object* v_descr_1321_; lean_object* v_deprecation_x3f_1322_; lean_object* v___x_1323_; uint8_t v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; 
v_defValue_1320_ = lean_ctor_get(v_decl_1317_, 0);
v_descr_1321_ = lean_ctor_get(v_decl_1317_, 1);
v_deprecation_x3f_1322_ = lean_ctor_get(v_decl_1317_, 2);
v___x_1323_ = lean_alloc_ctor(1, 0, 1);
v___x_1324_ = lean_unbox(v_defValue_1320_);
lean_ctor_set_uint8(v___x_1323_, 0, v___x_1324_);
lean_inc(v_deprecation_x3f_1322_);
lean_inc_ref(v_descr_1321_);
lean_inc_n(v_name_1316_, 2);
v___x_1325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1325_, 0, v_name_1316_);
lean_ctor_set(v___x_1325_, 1, v_ref_1318_);
lean_ctor_set(v___x_1325_, 2, v___x_1323_);
lean_ctor_set(v___x_1325_, 3, v_descr_1321_);
lean_ctor_set(v___x_1325_, 4, v_deprecation_x3f_1322_);
v___x_1326_ = lean_register_option(v_name_1316_, v___x_1325_);
if (lean_ptr_tag(v___x_1326_) == 0)
{
lean_object* v___x_1328_; uint8_t v_isShared_1329_; uint8_t v_isSharedCheck_1334_; 
v_isSharedCheck_1334_ = !lean_is_exclusive(v___x_1326_);
if (v_isSharedCheck_1334_ == 0)
{
lean_object* v_unused_1335_; 
v_unused_1335_ = lean_ctor_get(v___x_1326_, 0);
lean_dec(v_unused_1335_);
v___x_1328_ = v___x_1326_;
v_isShared_1329_ = v_isSharedCheck_1334_;
goto v_resetjp_1327_;
}
else
{
lean_dec(v___x_1326_);
v___x_1328_ = lean_box(0);
v_isShared_1329_ = v_isSharedCheck_1334_;
goto v_resetjp_1327_;
}
v_resetjp_1327_:
{
lean_object* v___x_1330_; lean_object* v___x_1332_; 
lean_inc(v_defValue_1320_);
v___x_1330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1330_, 0, v_name_1316_);
lean_ctor_set(v___x_1330_, 1, v_defValue_1320_);
if (v_isShared_1329_ == 0)
{
lean_ctor_set(v___x_1328_, 0, v___x_1330_);
v___x_1332_ = v___x_1328_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1333_; 
v_reuseFailAlloc_1333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1333_, 0, v___x_1330_);
v___x_1332_ = v_reuseFailAlloc_1333_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
return v___x_1332_;
}
}
}
else
{
lean_object* v_a_1336_; lean_object* v___x_1338_; uint8_t v_isShared_1339_; uint8_t v_isSharedCheck_1343_; 
lean_dec(v_name_1316_);
v_a_1336_ = lean_ctor_get(v___x_1326_, 0);
v_isSharedCheck_1343_ = !lean_is_exclusive(v___x_1326_);
if (v_isSharedCheck_1343_ == 0)
{
v___x_1338_ = v___x_1326_;
v_isShared_1339_ = v_isSharedCheck_1343_;
goto v_resetjp_1337_;
}
else
{
lean_inc(v_a_1336_);
lean_dec(v___x_1326_);
v___x_1338_ = lean_box(0);
v_isShared_1339_ = v_isSharedCheck_1343_;
goto v_resetjp_1337_;
}
v_resetjp_1337_:
{
lean_object* v___x_1341_; 
if (v_isShared_1339_ == 0)
{
v___x_1341_ = v___x_1338_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v_a_1336_);
v___x_1341_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
return v___x_1341_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_1344_, lean_object* v_decl_1345_, lean_object* v_ref_1346_, lean_object* v_a_1347_){
_start:
{
lean_object* v_res_1348_; 
v_res_1348_ = l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(v_name_1344_, v_decl_1345_, v_ref_1346_);
lean_dec_ref(v_decl_1345_);
return v_res_1348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; 
v___x_1366_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_));
v___x_1367_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_));
v___x_1368_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_));
v___x_1369_ = l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(v___x_1366_, v___x_1367_, v___x_1368_);
return v___x_1369_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4____boxed(lean_object* v_a_1370_){
_start:
{
lean_object* v_res_1371_; 
v_res_1371_ = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_();
return v_res_1371_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; 
v___x_1390_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_));
v___x_1391_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_));
v___x_1392_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_));
v___x_1393_ = l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(v___x_1390_, v___x_1391_, v___x_1392_);
return v___x_1393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4____boxed(lean_object* v_a_1394_){
_start:
{
lean_object* v_res_1395_; 
v_res_1395_ = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_();
return v_res_1395_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(lean_object* v_opts_1396_, lean_object* v_opt_1397_){
_start:
{
lean_object* v_name_1398_; lean_object* v_defValue_1399_; lean_object* v_map_1400_; lean_object* v___x_1401_; 
v_name_1398_ = lean_ctor_get(v_opt_1397_, 0);
v_defValue_1399_ = lean_ctor_get(v_opt_1397_, 1);
v_map_1400_ = lean_ctor_get(v_opts_1396_, 0);
v___x_1401_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1400_, v_name_1398_);
if (!lean_is_scalar(v___x_1401_))
{
lean_object* v_val_1403_; 
v_val_1403_ = lean_ctor_get(v___x_1401_, 0);
lean_inc(v_val_1403_);
lean_dec_ref_known(v___x_1401_, 1);
if (lean_obj_tag(v_val_1403_) == 1)
{
uint8_t v_v_1404_; 
v_v_1404_ = lean_ctor_get_uint8(v_val_1403_, 0);
lean_dec_ref_known(v_val_1403_, 0);
return v_v_1404_;
}
else
{
uint8_t v___x_1405_; 
lean_dec(v_val_1403_);
v___x_1405_ = lean_unbox(v_defValue_1399_);
return v___x_1405_;
}
}
else
{
uint8_t v___x_1402_; 
v___x_1402_ = lean_unbox(v_defValue_1399_);
return v___x_1402_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1___boxed(lean_object* v_opts_1406_, lean_object* v_opt_1407_){
_start:
{
uint8_t v_res_1408_; lean_object* v_r_1409_; 
v_res_1408_ = l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(v_opts_1406_, v_opt_1407_);
lean_dec_ref(v_opt_1407_);
lean_dec_ref(v_opts_1406_);
v_r_1409_ = lean_box(v_res_1408_);
return v_r_1409_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(lean_object* v_declName_1413_, lean_object* v_env_1414_, uint8_t v_mayBeReserved_1415_, lean_object* v_as_1416_, size_t v_sz_1417_, size_t v_i_1418_, lean_object* v_b_1419_){
_start:
{
uint8_t v___x_1420_; 
v___x_1420_ = lean_usize_dec_lt(v_i_1418_, v_sz_1417_);
if (v___x_1420_ == 0)
{
lean_dec(v_declName_1413_);
lean_inc_ref(v_b_1419_);
return v_b_1419_;
}
else
{
lean_object* v_a_1421_; lean_object* v_toImport_1422_; lean_object* v_module_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; uint8_t v___x_1426_; 
v_a_1421_ = lean_array_uget_borrowed(v_as_1416_, v_i_1418_);
v_toImport_1422_ = lean_ctor_get(v_a_1421_, 0);
v_module_1423_ = lean_ctor_get(v_toImport_1422_, 0);
v___x_1424_ = lean_box(0);
lean_inc(v_declName_1413_);
lean_inc(v_module_1423_);
v___x_1425_ = l_Lean_mkPrivateNameCore(v_module_1423_, v_declName_1413_);
v___x_1426_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1414_, v_mayBeReserved_1415_, v___x_1425_);
if (v___x_1426_ == 0)
{
lean_object* v___x_1427_; size_t v___x_1428_; size_t v___x_1429_; 
lean_dec(v___x_1425_);
v___x_1427_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0));
v___x_1428_ = ((size_t)1ULL);
v___x_1429_ = lean_usize_add(v_i_1418_, v___x_1428_);
v_i_1418_ = v___x_1429_;
v_b_1419_ = v___x_1427_;
goto _start;
}
else
{
lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; 
lean_dec(v_declName_1413_);
v___x_1431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1431_, 0, v___x_1425_);
v___x_1432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1432_, 0, v___x_1431_);
v___x_1433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1433_, 0, v___x_1432_);
lean_ctor_set(v___x_1433_, 1, v___x_1424_);
return v___x_1433_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___boxed(lean_object* v_declName_1434_, lean_object* v_env_1435_, lean_object* v_mayBeReserved_1436_, lean_object* v_as_1437_, lean_object* v_sz_1438_, lean_object* v_i_1439_, lean_object* v_b_1440_){
_start:
{
uint8_t v_mayBeReserved_boxed_1441_; size_t v_sz_boxed_1442_; size_t v_i_boxed_1443_; lean_object* v_res_1444_; 
v_mayBeReserved_boxed_1441_ = lean_unbox(v_mayBeReserved_1436_);
v_sz_boxed_1442_ = lean_unbox_usize(v_sz_1438_);
lean_dec(v_sz_1438_);
v_i_boxed_1443_ = lean_unbox_usize(v_i_1439_);
lean_dec(v_i_1439_);
v_res_1444_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(v_declName_1434_, v_env_1435_, v_mayBeReserved_boxed_1441_, v_as_1437_, v_sz_boxed_1442_, v_i_boxed_1443_, v_b_1440_);
lean_dec_ref(v_b_1440_);
lean_dec_ref(v_as_1437_);
lean_dec_ref(v_env_1435_);
return v_res_1444_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(lean_object* v_env_1445_, lean_object* v_opts_1446_, uint8_t v_mayBeReserved_1447_, lean_object* v_declName_1448_){
_start:
{
uint8_t v_isExporting_1464_; 
v_isExporting_1464_ = lean_ctor_get_uint8(v_env_1445_, sizeof(void*)*13);
if (v_isExporting_1464_ == 0)
{
goto v___jp_1449_;
}
else
{
lean_object* v___x_1465_; uint8_t v___x_1466_; 
v___x_1465_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_1466_ = l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(v_opts_1446_, v___x_1465_);
if (v___x_1466_ == 0)
{
lean_object* v___x_1467_; 
lean_dec(v_declName_1448_);
v___x_1467_ = lean_box(0);
return v___x_1467_;
}
else
{
goto v___jp_1449_;
}
}
v___jp_1449_:
{
lean_object* v___x_1450_; uint8_t v___x_1451_; 
lean_inc(v_declName_1448_);
v___x_1450_ = l_Lean_mkPrivateName(v_env_1445_, v_declName_1448_);
v___x_1451_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1445_, v_mayBeReserved_1447_, v___x_1450_);
if (v___x_1451_ == 0)
{
lean_object* v___x_1452_; uint8_t v_isModule_1453_; 
lean_dec(v___x_1450_);
v___x_1452_ = l_Lean_Environment_header(v_env_1445_);
v_isModule_1453_ = lean_ctor_get_uint8(v___x_1452_, sizeof(void*)*8 + 4);
if (v_isModule_1453_ == 0)
{
lean_object* v___x_1454_; 
lean_dec_ref(v___x_1452_);
lean_dec(v_declName_1448_);
v___x_1454_ = lean_box(0);
return v___x_1454_;
}
else
{
lean_object* v_importAllModules_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; size_t v_sz_1458_; size_t v___x_1459_; lean_object* v___x_1460_; lean_object* v_fst_1461_; 
v_importAllModules_1455_ = lean_ctor_get(v___x_1452_, 6);
lean_inc_ref(v_importAllModules_1455_);
lean_dec_ref(v___x_1452_);
v___x_1456_ = lean_box(0);
v___x_1457_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0));
v_sz_1458_ = lean_array_size(v_importAllModules_1455_);
v___x_1459_ = ((size_t)0ULL);
v___x_1460_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(v_declName_1448_, v_env_1445_, v_mayBeReserved_1447_, v_importAllModules_1455_, v_sz_1458_, v___x_1459_, v___x_1457_);
lean_dec_ref(v_importAllModules_1455_);
v_fst_1461_ = lean_ctor_get(v___x_1460_, 0);
lean_inc(v_fst_1461_);
lean_dec_ref(v___x_1460_);
if (!lean_is_scalar(v_fst_1461_))
{
lean_object* v_val_1462_; 
v_val_1462_ = lean_ctor_get(v_fst_1461_, 0);
lean_inc(v_val_1462_);
lean_dec_ref_known(v_fst_1461_, 1);
return v_val_1462_;
}
else
{
return v___x_1456_;
}
}
}
else
{
lean_object* v___x_1463_; 
lean_dec(v_declName_1448_);
v___x_1463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1463_, 0, v___x_1450_);
return v___x_1463_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName___boxed(lean_object* v_env_1468_, lean_object* v_opts_1469_, lean_object* v_mayBeReserved_1470_, lean_object* v_declName_1471_){
_start:
{
uint8_t v_mayBeReserved_boxed_1472_; lean_object* v_res_1473_; 
v_mayBeReserved_boxed_1472_ = lean_unbox(v_mayBeReserved_1470_);
v_res_1473_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1468_, v_opts_1469_, v_mayBeReserved_boxed_1472_, v_declName_1471_);
lean_dec_ref(v_opts_1469_);
lean_dec_ref(v_env_1468_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(lean_object* v_env_1474_, lean_object* v_opts_1475_, uint8_t v_mayBeReserved_1476_, lean_object* v_ns_1477_, lean_object* v_id_1478_){
_start:
{
lean_object* v_resolvedId_1479_; uint8_t v___x_1480_; lean_object* v_resolvedIds_1481_; 
lean_inc(v_id_1478_);
v_resolvedId_1479_ = l_Lean_Name_append(v_ns_1477_, v_id_1478_);
v___x_1480_ = l_Lean_Name_isAtomic(v_id_1478_);
lean_dec(v_id_1478_);
v_resolvedIds_1481_ = l_Lean_getAliases(v_env_1474_, v_resolvedId_1479_, v___x_1480_);
if (v___x_1480_ == 0)
{
goto v___jp_1482_;
}
else
{
uint8_t v___x_1488_; 
lean_inc(v_resolvedId_1479_);
v___x_1488_ = l_Lean_isProtected(v_env_1474_, v_resolvedId_1479_);
if (v___x_1488_ == 0)
{
goto v___jp_1482_;
}
else
{
lean_dec(v_resolvedId_1479_);
return v_resolvedIds_1481_;
}
}
v___jp_1482_:
{
uint8_t v___x_1483_; 
v___x_1483_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1474_, v_mayBeReserved_1476_, v_resolvedId_1479_);
if (v___x_1483_ == 0)
{
lean_object* v___x_1484_; 
v___x_1484_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1474_, v_opts_1475_, v_mayBeReserved_1476_, v_resolvedId_1479_);
if (lean_obj_tag(v___x_1484_) == 1)
{
lean_object* v_val_1485_; lean_object* v___x_1486_; 
v_val_1485_ = lean_ctor_get(v___x_1484_, 0);
lean_inc(v_val_1485_);
lean_dec_ref_known(v___x_1484_, 1);
v___x_1486_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1486_, 0, v_val_1485_);
lean_ctor_set(v___x_1486_, 1, v_resolvedIds_1481_);
return v___x_1486_;
}
else
{
lean_dec(v___x_1484_);
return v_resolvedIds_1481_;
}
}
else
{
lean_object* v___x_1487_; 
v___x_1487_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1487_, 0, v_resolvedId_1479_);
lean_ctor_set(v___x_1487_, 1, v_resolvedIds_1481_);
return v___x_1487_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName___boxed(lean_object* v_env_1489_, lean_object* v_opts_1490_, lean_object* v_mayBeReserved_1491_, lean_object* v_ns_1492_, lean_object* v_id_1493_){
_start:
{
uint8_t v_mayBeReserved_boxed_1494_; lean_object* v_res_1495_; 
v_mayBeReserved_boxed_1494_ = lean_unbox(v_mayBeReserved_1491_);
v_res_1495_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(v_env_1489_, v_opts_1490_, v_mayBeReserved_boxed_1494_, v_ns_1492_, v_id_1493_);
lean_dec_ref(v_opts_1490_);
lean_dec_ref(v_env_1489_);
return v_res_1495_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(lean_object* v_env_1496_, lean_object* v_opts_1497_, uint8_t v_mayBeReserved_1498_, lean_object* v_id_1499_, lean_object* v_x_1500_){
_start:
{
if (lean_obj_tag(v_x_1500_) == 1)
{
lean_object* v_pre_1501_; lean_object* v___x_1502_; 
v_pre_1501_ = lean_ctor_get(v_x_1500_, 0);
lean_inc(v_pre_1501_);
lean_inc(v_id_1499_);
v___x_1502_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(v_env_1496_, v_opts_1497_, v_mayBeReserved_1498_, v_x_1500_, v_id_1499_);
if (lean_obj_tag(v___x_1502_) == 0)
{
v_x_1500_ = v_pre_1501_;
goto _start;
}
else
{
lean_dec(v_pre_1501_);
lean_dec(v_id_1499_);
return v___x_1502_;
}
}
else
{
lean_object* v___x_1504_; 
lean_dec(v_x_1500_);
lean_dec(v_id_1499_);
v___x_1504_ = lean_box(0);
return v___x_1504_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace___boxed(lean_object* v_env_1505_, lean_object* v_opts_1506_, lean_object* v_mayBeReserved_1507_, lean_object* v_id_1508_, lean_object* v_x_1509_){
_start:
{
uint8_t v_mayBeReserved_boxed_1510_; lean_object* v_res_1511_; 
v_mayBeReserved_boxed_1510_ = lean_unbox(v_mayBeReserved_1507_);
v_res_1511_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(v_env_1505_, v_opts_1506_, v_mayBeReserved_boxed_1510_, v_id_1508_, v_x_1509_);
lean_dec_ref(v_opts_1506_);
lean_dec_ref(v_env_1505_);
return v_res_1511_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(lean_object* v_env_1512_, lean_object* v_opts_1513_, uint8_t v_mayBeReserved_1514_, lean_object* v_id_1515_){
_start:
{
uint8_t v___x_1516_; 
v___x_1516_ = l_Lean_Name_isAtomic(v_id_1515_);
if (v___x_1516_ == 0)
{
lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v_resolvedId_1519_; uint8_t v___x_1520_; 
v___x_1517_ = l_Lean_rootNamespace;
v___x_1518_ = lean_box(0);
v_resolvedId_1519_ = l_Lean_Name_replacePrefix(v_id_1515_, v___x_1517_, v___x_1518_);
v___x_1520_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1512_, v_mayBeReserved_1514_, v_resolvedId_1519_);
if (v___x_1520_ == 0)
{
lean_object* v___x_1521_; 
v___x_1521_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1512_, v_opts_1513_, v_mayBeReserved_1514_, v_resolvedId_1519_);
return v___x_1521_;
}
else
{
lean_object* v___x_1522_; 
v___x_1522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1522_, 0, v_resolvedId_1519_);
return v___x_1522_;
}
}
else
{
lean_object* v___x_1523_; 
lean_dec(v_id_1515_);
v___x_1523_ = lean_box(0);
return v___x_1523_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact___boxed(lean_object* v_env_1524_, lean_object* v_opts_1525_, lean_object* v_mayBeReserved_1526_, lean_object* v_id_1527_){
_start:
{
uint8_t v_mayBeReserved_boxed_1528_; lean_object* v_res_1529_; 
v_mayBeReserved_boxed_1528_ = lean_unbox(v_mayBeReserved_1526_);
v_res_1529_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(v_env_1524_, v_opts_1525_, v_mayBeReserved_boxed_1528_, v_id_1527_);
lean_dec_ref(v_opts_1525_);
lean_dec_ref(v_env_1524_);
return v_res_1529_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(lean_object* v_env_1530_, lean_object* v_opts_1531_, uint8_t v_mayBeReserved_1532_, lean_object* v_id_1533_, lean_object* v_x_1534_, lean_object* v_x_1535_){
_start:
{
if (!lean_is_scalar(v_x_1534_))
{
lean_object* v_head_1536_; 
v_head_1536_ = lean_ctor_get(v_x_1534_, 0);
lean_inc(v_head_1536_);
if (lean_obj_tag(v_head_1536_) == 0)
{
lean_object* v_tail_1537_; lean_object* v_ns_1538_; lean_object* v_except_1539_; uint8_t v___x_1540_; 
v_tail_1537_ = lean_ctor_get(v_x_1534_, 1);
lean_inc(v_tail_1537_);
lean_dec_ref_known(v_x_1534_, 2);
v_ns_1538_ = lean_ctor_get(v_head_1536_, 0);
lean_inc(v_ns_1538_);
v_except_1539_ = lean_ctor_get(v_head_1536_, 1);
lean_inc(v_except_1539_);
lean_dec_ref_known(v_head_1536_, 2);
v___x_1540_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_id_1533_, v_except_1539_);
lean_dec(v_except_1539_);
if (v___x_1540_ == 0)
{
lean_object* v_newResolvedIds_1541_; lean_object* v___x_1542_; 
lean_inc(v_id_1533_);
v_newResolvedIds_1541_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(v_env_1530_, v_opts_1531_, v_mayBeReserved_1532_, v_ns_1538_, v_id_1533_);
v___x_1542_ = l_List_appendTR___redArg(v_newResolvedIds_1541_, v_x_1535_);
v_x_1534_ = v_tail_1537_;
v_x_1535_ = v___x_1542_;
goto _start;
}
else
{
lean_dec(v_ns_1538_);
v_x_1534_ = v_tail_1537_;
goto _start;
}
}
else
{
lean_object* v_tail_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1565_; 
v_tail_1545_ = lean_ctor_get(v_x_1534_, 1);
v_isSharedCheck_1565_ = !lean_is_exclusive(v_x_1534_);
if (v_isSharedCheck_1565_ == 0)
{
lean_object* v_unused_1566_; 
v_unused_1566_ = lean_ctor_get(v_x_1534_, 0);
lean_dec(v_unused_1566_);
v___x_1547_ = v_x_1534_;
v_isShared_1548_ = v_isSharedCheck_1565_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_tail_1545_);
lean_dec(v_x_1534_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1565_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v_id_1549_; lean_object* v_declName_1550_; uint8_t v___x_1551_; 
v_id_1549_ = lean_ctor_get(v_head_1536_, 0);
lean_inc(v_id_1549_);
v_declName_1550_ = lean_ctor_get(v_head_1536_, 1);
lean_inc(v_declName_1550_);
lean_dec_ref_known(v_head_1536_, 2);
v___x_1551_ = lean_name_eq(v_id_1549_, v_id_1533_);
if (v___x_1551_ == 0)
{
uint8_t v___x_1552_; 
v___x_1552_ = l_Lean_Name_isPrefixOf(v_id_1549_, v_id_1533_);
if (v___x_1552_ == 0)
{
lean_dec(v_declName_1550_);
lean_dec(v_id_1549_);
lean_del_object(v___x_1547_);
v_x_1534_ = v_tail_1545_;
goto _start;
}
else
{
lean_object* v_candidate_1554_; uint8_t v___x_1555_; 
lean_inc(v_id_1533_);
v_candidate_1554_ = l_Lean_Name_replacePrefix(v_id_1533_, v_id_1549_, v_declName_1550_);
lean_dec(v_declName_1550_);
lean_dec(v_id_1549_);
v___x_1555_ = l_Lean_Environment_contains(v_env_1530_, v_candidate_1554_, v___x_1552_);
if (v___x_1555_ == 0)
{
lean_dec(v_candidate_1554_);
lean_del_object(v___x_1547_);
v_x_1534_ = v_tail_1545_;
goto _start;
}
else
{
lean_object* v___x_1558_; 
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 1, v_x_1535_);
lean_ctor_set(v___x_1547_, 0, v_candidate_1554_);
v___x_1558_ = v___x_1547_;
goto v_reusejp_1557_;
}
else
{
lean_object* v_reuseFailAlloc_1560_; 
v_reuseFailAlloc_1560_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1560_, 0, v_candidate_1554_);
lean_ctor_set(v_reuseFailAlloc_1560_, 1, v_x_1535_);
v___x_1558_ = v_reuseFailAlloc_1560_;
goto v_reusejp_1557_;
}
v_reusejp_1557_:
{
v_x_1534_ = v_tail_1545_;
v_x_1535_ = v___x_1558_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1562_; 
lean_dec(v_id_1549_);
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 1, v_x_1535_);
lean_ctor_set(v___x_1547_, 0, v_declName_1550_);
v___x_1562_ = v___x_1547_;
goto v_reusejp_1561_;
}
else
{
lean_object* v_reuseFailAlloc_1564_; 
v_reuseFailAlloc_1564_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1564_, 0, v_declName_1550_);
lean_ctor_set(v_reuseFailAlloc_1564_, 1, v_x_1535_);
v___x_1562_ = v_reuseFailAlloc_1564_;
goto v_reusejp_1561_;
}
v_reusejp_1561_:
{
v_x_1534_ = v_tail_1545_;
v_x_1535_ = v___x_1562_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_id_1533_);
return v_x_1535_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls___boxed(lean_object* v_env_1567_, lean_object* v_opts_1568_, lean_object* v_mayBeReserved_1569_, lean_object* v_id_1570_, lean_object* v_x_1571_, lean_object* v_x_1572_){
_start:
{
uint8_t v_mayBeReserved_boxed_1573_; lean_object* v_res_1574_; 
v_mayBeReserved_boxed_1573_ = lean_unbox(v_mayBeReserved_1569_);
v_res_1574_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(v_env_1567_, v_opts_1568_, v_mayBeReserved_boxed_1573_, v_id_1570_, v_x_1571_, v_x_1572_);
lean_dec_ref(v_opts_1568_);
lean_dec_ref(v_env_1567_);
return v_res_1574_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(lean_object* v_as_1576_){
_start:
{
lean_object* v___f_1577_; lean_object* v___x_1578_; 
v___f_1577_ = ((lean_object*)(l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0___closed__0));
v___x_1578_ = l_List_eraseDupsBy___redArg(v___f_1577_, v_as_1576_);
return v___x_1578_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(lean_object* v_projs_1579_, lean_object* v_a_1580_, lean_object* v_a_1581_){
_start:
{
if (!lean_is_scalar(v_a_1580_))
{
lean_object* v_head_1583_; lean_object* v_tail_1584_; lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1593_; 
v_head_1583_ = lean_ctor_get(v_a_1580_, 0);
v_tail_1584_ = lean_ctor_get(v_a_1580_, 1);
v_isSharedCheck_1593_ = !lean_is_exclusive(v_a_1580_);
if (v_isSharedCheck_1593_ == 0)
{
v___x_1586_ = v_a_1580_;
v_isShared_1587_ = v_isSharedCheck_1593_;
goto v_resetjp_1585_;
}
else
{
lean_inc(v_tail_1584_);
lean_inc(v_head_1583_);
lean_dec(v_a_1580_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1593_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
lean_object* v___x_1588_; lean_object* v___x_1590_; 
lean_inc(v_projs_1579_);
v___x_1588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1588_, 0, v_head_1583_);
lean_ctor_set(v___x_1588_, 1, v_projs_1579_);
if (v_isShared_1587_ == 0)
{
lean_ctor_set(v___x_1586_, 1, v_a_1581_);
lean_ctor_set(v___x_1586_, 0, v___x_1588_);
v___x_1590_ = v___x_1586_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v___x_1588_);
lean_ctor_set(v_reuseFailAlloc_1592_, 1, v_a_1581_);
v___x_1590_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1589_;
}
v_reusejp_1589_:
{
v_a_1580_ = v_tail_1584_;
v_a_1581_ = v___x_1590_;
goto _start;
}
}
}
else
{
lean_object* v___x_1582_; 
lean_dec(v_projs_1579_);
v___x_1582_ = l_List_reverse___redArg(v_a_1581_);
return v___x_1582_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(lean_object* v_env_1594_, lean_object* v_opts_1595_, lean_object* v_ns_1596_, lean_object* v_openDecls_1597_, lean_object* v_extractionResult_1598_, lean_object* v_id_1599_, lean_object* v_projs_1600_){
_start:
{
if (lean_obj_tag(v_id_1599_) == 1)
{
lean_object* v_pre_1601_; lean_object* v_str_1602_; lean_object* v_imported_1603_; lean_object* v_ctx_1604_; lean_object* v_scopes_1605_; lean_object* v___x_1606_; lean_object* v_id_1607_; uint8_t v___y_1609_; lean_object* v___y_1610_; uint8_t v___y_1621_; lean_object* v___y_1622_; lean_object* v___y_1623_; uint8_t v___y_1629_; 
v_pre_1601_ = lean_ctor_get(v_id_1599_, 0);
lean_inc(v_pre_1601_);
v_str_1602_ = lean_ctor_get(v_id_1599_, 1);
lean_inc_ref(v_str_1602_);
v_imported_1603_ = lean_ctor_get(v_extractionResult_1598_, 1);
v_ctx_1604_ = lean_ctor_get(v_extractionResult_1598_, 2);
v_scopes_1605_ = lean_ctor_get(v_extractionResult_1598_, 3);
lean_inc(v_scopes_1605_);
lean_inc(v_ctx_1604_);
lean_inc(v_imported_1603_);
v___x_1606_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1606_, 0, v_id_1599_);
lean_ctor_set(v___x_1606_, 1, v_imported_1603_);
lean_ctor_set(v___x_1606_, 2, v_ctx_1604_);
lean_ctor_set(v___x_1606_, 3, v_scopes_1605_);
v_id_1607_ = l_Lean_MacroScopesView_review(v___x_1606_);
if (lean_obj_tag(v_id_1607_) == 1)
{
lean_object* v_str_1641_; uint8_t v___x_1642_; 
v_str_1641_ = lean_ctor_get(v_id_1607_, 1);
lean_inc_ref(v_str_1641_);
v___x_1642_ = l_Lean_isReservedNameCandidate(v_env_1594_, v_str_1641_);
v___y_1629_ = v___x_1642_;
goto v___jp_1628_;
}
else
{
uint8_t v___x_1643_; 
v___x_1643_ = 0;
v___y_1629_ = v___x_1643_;
goto v___jp_1628_;
}
v___jp_1608_:
{
lean_object* v_resolvedIds_1611_; uint8_t v___x_1612_; lean_object* v___x_1613_; lean_object* v_resolvedIds_1614_; 
lean_inc(v_openDecls_1597_);
lean_inc(v_id_1607_);
v_resolvedIds_1611_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(v_env_1594_, v_opts_1595_, v___y_1609_, v_id_1607_, v_openDecls_1597_, v___y_1610_);
v___x_1612_ = l_Lean_Name_isAtomic(v_id_1607_);
v___x_1613_ = l_Lean_getAliases(v_env_1594_, v_id_1607_, v___x_1612_);
lean_dec(v_id_1607_);
v_resolvedIds_1614_ = l_List_appendTR___redArg(v___x_1613_, v_resolvedIds_1611_);
if (!lean_is_scalar(v_resolvedIds_1614_))
{
lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; 
lean_dec_ref(v_str_1602_);
lean_dec(v_pre_1601_);
lean_dec(v_openDecls_1597_);
lean_dec(v_ns_1596_);
v___x_1617_ = l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(v_resolvedIds_1614_);
v___x_1618_ = lean_box(0);
v___x_1619_ = l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(v_projs_1600_, v___x_1617_, v___x_1618_);
return v___x_1619_;
}
else
{
lean_object* v___x_1615_; 
v___x_1615_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1615_, 0, v_str_1602_);
lean_ctor_set(v___x_1615_, 1, v_projs_1600_);
v_id_1599_ = v_pre_1601_;
v_projs_1600_ = v___x_1615_;
goto _start;
}
}
v___jp_1620_:
{
lean_object* v___x_1624_; 
lean_inc(v_id_1607_);
v___x_1624_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1594_, v_opts_1595_, v___y_1621_, v_id_1607_);
if (lean_obj_tag(v___x_1624_) == 1)
{
lean_object* v_val_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; 
v_val_1625_ = lean_ctor_get(v___x_1624_, 0);
lean_inc(v_val_1625_);
lean_dec_ref_known(v___x_1624_, 1);
v___x_1626_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1626_, 0, v_val_1625_);
lean_ctor_set(v___x_1626_, 1, v___y_1622_);
v___x_1627_ = l_List_appendTR___redArg(v___x_1626_, v___y_1623_);
v___y_1609_ = v___y_1621_;
v___y_1610_ = v___x_1627_;
goto v___jp_1608_;
}
else
{
lean_dec(v___x_1624_);
lean_dec(v___y_1622_);
v___y_1609_ = v___y_1621_;
v___y_1610_ = v___y_1623_;
goto v___jp_1608_;
}
}
v___jp_1628_:
{
lean_object* v___x_1630_; 
lean_inc(v_ns_1596_);
lean_inc(v_id_1607_);
v___x_1630_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(v_env_1594_, v_opts_1595_, v___y_1629_, v_id_1607_, v_ns_1596_);
if (!lean_is_scalar(v___x_1630_))
{
lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; 
lean_dec(v_id_1607_);
lean_dec_ref(v_str_1602_);
lean_dec(v_pre_1601_);
lean_dec(v_openDecls_1597_);
lean_dec(v_ns_1596_);
v___x_1638_ = l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(v___x_1630_);
v___x_1639_ = lean_box(0);
v___x_1640_ = l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(v_projs_1600_, v___x_1638_, v___x_1639_);
return v___x_1640_;
}
else
{
lean_object* v___x_1631_; 
lean_inc(v_id_1607_);
v___x_1631_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(v_env_1594_, v_opts_1595_, v___y_1629_, v_id_1607_);
if (!lean_is_scalar(v___x_1631_))
{
lean_object* v_val_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; 
lean_dec(v_id_1607_);
lean_dec_ref(v_str_1602_);
lean_dec(v_pre_1601_);
lean_dec(v_openDecls_1597_);
lean_dec(v_ns_1596_);
v_val_1634_ = lean_ctor_get(v___x_1631_, 0);
lean_inc(v_val_1634_);
lean_dec_ref_known(v___x_1631_, 1);
v___x_1635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1635_, 0, v_val_1634_);
lean_ctor_set(v___x_1635_, 1, v_projs_1600_);
v___x_1636_ = lean_box(0);
v___x_1637_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1637_, 0, v___x_1635_);
lean_ctor_set(v___x_1637_, 1, v___x_1636_);
return v___x_1637_;
}
else
{
uint8_t v___x_1632_; 
v___x_1632_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1594_, v___y_1629_, v_id_1607_);
if (v___x_1632_ == 0)
{
v___y_1621_ = v___y_1629_;
v___y_1622_ = v___x_1630_;
v___y_1623_ = v___x_1630_;
goto v___jp_1620_;
}
else
{
lean_object* v___x_1633_; 
lean_inc(v_id_1607_);
v___x_1633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1633_, 0, v_id_1607_);
lean_ctor_set(v___x_1633_, 1, v___x_1630_);
v___y_1621_ = v___y_1629_;
v___y_1622_ = v___x_1630_;
v___y_1623_ = v___x_1633_;
goto v___jp_1620_;
}
}
}
}
}
else
{
lean_object* v___x_1644_; 
lean_dec(v_projs_1600_);
lean_dec(v_id_1599_);
lean_dec(v_openDecls_1597_);
lean_dec(v_ns_1596_);
v___x_1644_ = lean_box(0);
return v___x_1644_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop___boxed(lean_object* v_env_1645_, lean_object* v_opts_1646_, lean_object* v_ns_1647_, lean_object* v_openDecls_1648_, lean_object* v_extractionResult_1649_, lean_object* v_id_1650_, lean_object* v_projs_1651_){
_start:
{
lean_object* v_res_1652_; 
v_res_1652_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(v_env_1645_, v_opts_1646_, v_ns_1647_, v_openDecls_1648_, v_extractionResult_1649_, v_id_1650_, v_projs_1651_);
lean_dec_ref(v_extractionResult_1649_);
lean_dec_ref(v_opts_1646_);
lean_dec_ref(v_env_1645_);
return v_res_1652_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object* v_env_1653_, lean_object* v_opts_1654_, lean_object* v_ns_1655_, lean_object* v_openDecls_1656_, lean_object* v_id_1657_){
_start:
{
lean_object* v_extractionResult_1658_; lean_object* v_name_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; 
v_extractionResult_1658_ = l_Lean_extractMacroScopes(v_id_1657_);
v_name_1659_ = lean_ctor_get(v_extractionResult_1658_, 0);
lean_inc(v_name_1659_);
v___x_1660_ = lean_box(0);
v___x_1661_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(v_env_1653_, v_opts_1654_, v_ns_1655_, v_openDecls_1656_, v_extractionResult_1658_, v_name_1659_, v___x_1660_);
lean_dec_ref(v_extractionResult_1658_);
return v___x_1661_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveGlobalName___boxed(lean_object* v_env_1662_, lean_object* v_opts_1663_, lean_object* v_ns_1664_, lean_object* v_openDecls_1665_, lean_object* v_id_1666_){
_start:
{
lean_object* v_res_1667_; 
v_res_1667_ = l_Lean_ResolveName_resolveGlobalName(v_env_1662_, v_opts_1663_, v_ns_1664_, v_openDecls_1665_, v_id_1666_);
lean_dec_ref(v_opts_1663_);
lean_dec_ref(v_env_1662_);
return v_res_1667_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_ResolveName_resolveNamespaceUsingScope_x3f_spec__0(lean_object* v_msg_1668_){
_start:
{
lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1669_ = lean_box(0);
v___x_1670_ = lean_panic_fn_borrowed(v___x_1669_, v_msg_1668_);
return v___x_1670_;
}
}
static lean_object* _init_l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3(void){
_start:
{
lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; 
v___x_1674_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2));
v___x_1675_ = lean_unsigned_to_nat(9u);
v___x_1676_ = lean_unsigned_to_nat(258u);
v___x_1677_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__1));
v___x_1678_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0));
v___x_1679_ = l_mkPanicMessageWithDecl(v___x_1678_, v___x_1677_, v___x_1676_, v___x_1675_, v___x_1674_);
return v___x_1679_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(lean_object* v_env_1680_, lean_object* v_n_1681_, lean_object* v_ns_1682_){
_start:
{
switch(lean_obj_tag(v_ns_1682_))
{
case 1:
{
lean_object* v_pre_1683_; lean_object* v___x_1684_; uint8_t v___x_1685_; 
v_pre_1683_ = lean_ctor_get(v_ns_1682_, 0);
lean_inc(v_pre_1683_);
lean_inc(v_n_1681_);
v___x_1684_ = l_Lean_Name_append(v_ns_1682_, v_n_1681_);
v___x_1685_ = l_Lean_Environment_isNamespace(v_env_1680_, v___x_1684_);
if (v___x_1685_ == 0)
{
lean_dec(v___x_1684_);
v_ns_1682_ = v_pre_1683_;
goto _start;
}
else
{
lean_object* v___x_1687_; 
lean_dec(v_pre_1683_);
lean_dec(v_n_1681_);
v___x_1687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1687_, 0, v___x_1684_);
return v___x_1687_;
}
}
case 0:
{
lean_object* v___x_1688_; lean_object* v_n_1689_; uint8_t v___x_1690_; 
v___x_1688_ = l_Lean_rootNamespace;
v_n_1689_ = l_Lean_Name_replacePrefix(v_n_1681_, v___x_1688_, v_ns_1682_);
v___x_1690_ = l_Lean_Environment_isNamespace(v_env_1680_, v_n_1689_);
if (v___x_1690_ == 0)
{
lean_object* v___x_1691_; 
lean_dec(v_n_1689_);
v___x_1691_ = lean_box(0);
return v___x_1691_;
}
else
{
lean_object* v___x_1692_; 
v___x_1692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1692_, 0, v_n_1689_);
return v___x_1692_;
}
}
default: 
{
lean_object* v___x_1693_; lean_object* v___x_1694_; 
lean_dec(v_ns_1682_);
lean_dec(v_n_1681_);
v___x_1693_ = lean_obj_once(&l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3, &l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3_once, _init_l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3);
v___x_1694_ = l_panic___at___00Lean_ResolveName_resolveNamespaceUsingScope_x3f_spec__0(v___x_1693_);
return v___x_1694_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___boxed(lean_object* v_env_1695_, lean_object* v_n_1696_, lean_object* v_ns_1697_){
_start:
{
lean_object* v_res_1698_; 
v_res_1698_ = l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(v_env_1695_, v_n_1696_, v_ns_1697_);
lean_dec_ref(v_env_1695_);
return v_res_1698_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(lean_object* v_env_1699_, lean_object* v_n_1700_, lean_object* v_x_1701_){
_start:
{
if (!lean_is_scalar(v_x_1701_))
{
lean_object* v_head_1703_; 
v_head_1703_ = lean_ctor_get(v_x_1701_, 0);
if (lean_obj_tag(v_head_1703_) == 0)
{
lean_object* v_tail_1704_; lean_object* v___x_1706_; uint8_t v_isShared_1707_; uint8_t v_isSharedCheck_1719_; 
lean_inc_ref(v_head_1703_);
v_tail_1704_ = lean_ctor_get(v_x_1701_, 1);
v_isSharedCheck_1719_ = !lean_is_exclusive(v_x_1701_);
if (v_isSharedCheck_1719_ == 0)
{
lean_object* v_unused_1720_; 
v_unused_1720_ = lean_ctor_get(v_x_1701_, 0);
lean_dec(v_unused_1720_);
v___x_1706_ = v_x_1701_;
v_isShared_1707_ = v_isSharedCheck_1719_;
goto v_resetjp_1705_;
}
else
{
lean_inc(v_tail_1704_);
lean_dec(v_x_1701_);
v___x_1706_ = lean_box(0);
v_isShared_1707_ = v_isSharedCheck_1719_;
goto v_resetjp_1705_;
}
v_resetjp_1705_:
{
lean_object* v_ns_1708_; lean_object* v_except_1709_; lean_object* v___x_1710_; uint8_t v___x_1711_; 
v_ns_1708_ = lean_ctor_get(v_head_1703_, 0);
lean_inc(v_ns_1708_);
v_except_1709_ = lean_ctor_get(v_head_1703_, 1);
lean_inc(v_except_1709_);
lean_dec_ref_known(v_head_1703_, 2);
lean_inc(v_n_1700_);
v___x_1710_ = l_Lean_Name_append(v_ns_1708_, v_n_1700_);
v___x_1711_ = l_Lean_Environment_isNamespace(v_env_1699_, v___x_1710_);
if (v___x_1711_ == 0)
{
lean_dec(v___x_1710_);
lean_dec(v_except_1709_);
lean_del_object(v___x_1706_);
v_x_1701_ = v_tail_1704_;
goto _start;
}
else
{
uint8_t v___x_1713_; 
v___x_1713_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_n_1700_, v_except_1709_);
lean_dec(v_except_1709_);
if (v___x_1713_ == 0)
{
lean_object* v___x_1714_; lean_object* v___x_1716_; 
v___x_1714_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1699_, v_n_1700_, v_tail_1704_);
if (v_isShared_1707_ == 0)
{
lean_ctor_set(v___x_1706_, 1, v___x_1714_);
lean_ctor_set(v___x_1706_, 0, v___x_1710_);
v___x_1716_ = v___x_1706_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v___x_1710_);
lean_ctor_set(v_reuseFailAlloc_1717_, 1, v___x_1714_);
v___x_1716_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
return v___x_1716_;
}
}
else
{
lean_dec(v___x_1710_);
lean_del_object(v___x_1706_);
v_x_1701_ = v_tail_1704_;
goto _start;
}
}
}
}
else
{
lean_object* v_tail_1721_; 
v_tail_1721_ = lean_ctor_get(v_x_1701_, 1);
lean_inc(v_tail_1721_);
lean_dec_ref_known(v_x_1701_, 2);
v_x_1701_ = v_tail_1721_;
goto _start;
}
}
else
{
lean_object* v___x_1702_; 
lean_dec(v_n_1700_);
v___x_1702_ = lean_box(0);
return v___x_1702_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingOpenDecls___boxed(lean_object* v_env_1723_, lean_object* v_n_1724_, lean_object* v_x_1725_){
_start:
{
lean_object* v_res_1726_; 
v_res_1726_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1723_, v_n_1724_, v_x_1725_);
lean_dec_ref(v_env_1723_);
return v_res_1726_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespace(lean_object* v_env_1727_, lean_object* v_ns_1728_, lean_object* v_openDecls_1729_, lean_object* v_id_1730_){
_start:
{
lean_object* v___x_1731_; 
lean_inc(v_id_1730_);
v___x_1731_ = l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(v_env_1727_, v_id_1730_, v_ns_1728_);
if (!lean_is_scalar(v___x_1731_))
{
lean_object* v_val_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; 
v_val_1733_ = lean_ctor_get(v___x_1731_, 0);
lean_inc(v_val_1733_);
lean_dec_ref_known(v___x_1731_, 1);
v___x_1734_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1727_, v_id_1730_, v_openDecls_1729_);
v___x_1735_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1735_, 0, v_val_1733_);
lean_ctor_set(v___x_1735_, 1, v___x_1734_);
return v___x_1735_;
}
else
{
lean_object* v___x_1732_; 
v___x_1732_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1727_, v_id_1730_, v_openDecls_1729_);
return v___x_1732_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespace___boxed(lean_object* v_env_1736_, lean_object* v_ns_1737_, lean_object* v_openDecls_1738_, lean_object* v_id_1739_){
_start:
{
lean_object* v_res_1740_; 
v_res_1740_ = l_Lean_ResolveName_resolveNamespace(v_env_1736_, v_ns_1737_, v_openDecls_1738_, v_id_1739_);
lean_dec_ref(v_env_1736_);
return v_res_1740_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadResolveNameOfMonadLift___redArg(lean_object* v_inst_1741_, lean_object* v_inst_1742_){
_start:
{
lean_object* v_getCurrNamespace_1743_; lean_object* v_getOpenDecls_1744_; lean_object* v___x_1746_; uint8_t v_isShared_1747_; uint8_t v_isSharedCheck_1753_; 
v_getCurrNamespace_1743_ = lean_ctor_get(v_inst_1742_, 0);
v_getOpenDecls_1744_ = lean_ctor_get(v_inst_1742_, 1);
v_isSharedCheck_1753_ = !lean_is_exclusive(v_inst_1742_);
if (v_isSharedCheck_1753_ == 0)
{
v___x_1746_ = v_inst_1742_;
v_isShared_1747_ = v_isSharedCheck_1753_;
goto v_resetjp_1745_;
}
else
{
lean_inc(v_getOpenDecls_1744_);
lean_inc(v_getCurrNamespace_1743_);
lean_dec(v_inst_1742_);
v___x_1746_ = lean_box(0);
v_isShared_1747_ = v_isSharedCheck_1753_;
goto v_resetjp_1745_;
}
v_resetjp_1745_:
{
lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1751_; 
lean_inc(v_inst_1741_);
v___x_1748_ = lean_apply_2(v_inst_1741_, lean_box(0), v_getCurrNamespace_1743_);
v___x_1749_ = lean_apply_2(v_inst_1741_, lean_box(0), v_getOpenDecls_1744_);
if (v_isShared_1747_ == 0)
{
lean_ctor_set(v___x_1746_, 1, v___x_1749_);
lean_ctor_set(v___x_1746_, 0, v___x_1748_);
v___x_1751_ = v___x_1746_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1752_; 
v_reuseFailAlloc_1752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1752_, 0, v___x_1748_);
lean_ctor_set(v_reuseFailAlloc_1752_, 1, v___x_1749_);
v___x_1751_ = v_reuseFailAlloc_1752_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
return v___x_1751_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadResolveNameOfMonadLift(lean_object* v_m_1754_, lean_object* v_n_1755_, lean_object* v_inst_1756_, lean_object* v_inst_1757_){
_start:
{
lean_object* v___x_1758_; 
v___x_1758_ = l_Lean_instMonadResolveNameOfMonadLift___redArg(v_inst_1756_, v_inst_1757_);
return v___x_1758_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1760_; lean_object* v___x_1761_; 
v___x_1760_ = ((lean_object*)(l_Lean_checkPrivateInPublic___redArg___lam__0___closed__0));
v___x_1761_ = l_Lean_stringToMessageData(v___x_1760_);
return v___x_1761_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1763_; lean_object* v___x_1764_; 
v___x_1763_ = ((lean_object*)(l_Lean_checkPrivateInPublic___redArg___lam__0___closed__2));
v___x_1764_ = l_Lean_stringToMessageData(v___x_1763_);
return v___x_1764_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0(lean_object* v_____do__lift_1765_, lean_object* v_toPure_1766_, lean_object* v_id_1767_, lean_object* v_inst_1768_, lean_object* v_inst_1769_, lean_object* v_inst_1770_, lean_object* v_inst_1771_, uint8_t v_____do__lift_1772_){
_start:
{
uint8_t v_isExporting_1776_; 
v_isExporting_1776_ = lean_ctor_get_uint8(v_____do__lift_1765_, sizeof(void*)*13);
if (v_isExporting_1776_ == 0)
{
lean_dec_ref(v_inst_1771_);
lean_dec(v_inst_1770_);
lean_dec_ref(v_inst_1769_);
lean_dec_ref(v_inst_1768_);
lean_dec(v_id_1767_);
goto v___jp_1773_;
}
else
{
uint8_t v___x_1777_; 
v___x_1777_ = l_Lean_isPrivateName(v_id_1767_);
if (v___x_1777_ == 0)
{
lean_dec_ref(v_inst_1771_);
lean_dec(v_inst_1770_);
lean_dec_ref(v_inst_1769_);
lean_dec_ref(v_inst_1768_);
lean_dec(v_id_1767_);
goto v___jp_1773_;
}
else
{
if (v_____do__lift_1772_ == 0)
{
lean_dec_ref(v_inst_1771_);
lean_dec(v_inst_1770_);
lean_dec_ref(v_inst_1769_);
lean_dec_ref(v_inst_1768_);
lean_dec(v_id_1767_);
goto v___jp_1773_;
}
else
{
lean_object* v___x_1778_; uint8_t v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
lean_dec(v_toPure_1766_);
v___x_1778_ = lean_obj_once(&l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1, &l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1_once, _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1);
v___x_1779_ = 0;
v___x_1780_ = l_Lean_MessageData_ofConstName(v_id_1767_, v___x_1779_);
v___x_1781_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1781_, 0, v___x_1778_);
lean_ctor_set(v___x_1781_, 1, v___x_1780_);
v___x_1782_ = lean_obj_once(&l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3, &l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3_once, _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3);
v___x_1783_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1783_, 0, v___x_1781_);
lean_ctor_set(v___x_1783_, 1, v___x_1782_);
v___x_1784_ = l_Lean_logWarning___redArg(v_inst_1768_, v_inst_1769_, v_inst_1770_, v_inst_1771_, v___x_1783_);
return v___x_1784_;
}
}
}
v___jp_1773_:
{
lean_object* v___x_1774_; lean_object* v___x_1775_; 
v___x_1774_ = lean_box(0);
v___x_1775_ = lean_apply_2(v_toPure_1766_, lean_box(0), v___x_1774_);
return v___x_1775_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___boxed(lean_object* v_____do__lift_1785_, lean_object* v_toPure_1786_, lean_object* v_id_1787_, lean_object* v_inst_1788_, lean_object* v_inst_1789_, lean_object* v_inst_1790_, lean_object* v_inst_1791_, lean_object* v_____do__lift_1792_){
_start:
{
uint8_t v_____do__lift_199__boxed_1793_; lean_object* v_res_1794_; 
v_____do__lift_199__boxed_1793_ = lean_unbox(v_____do__lift_1792_);
v_res_1794_ = l_Lean_checkPrivateInPublic___redArg___lam__0(v_____do__lift_1785_, v_toPure_1786_, v_id_1787_, v_inst_1788_, v_inst_1789_, v_inst_1790_, v_inst_1791_, v_____do__lift_199__boxed_1793_);
lean_dec_ref(v_____do__lift_1785_);
return v_res_1794_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__1(lean_object* v_toPure_1795_, lean_object* v_id_1796_, lean_object* v_inst_1797_, lean_object* v_inst_1798_, lean_object* v_inst_1799_, lean_object* v_inst_1800_, lean_object* v___x_1801_, lean_object* v_toBind_1802_, lean_object* v_____do__lift_1803_){
_start:
{
lean_object* v___f_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; 
lean_inc_ref(v_inst_1800_);
lean_inc_ref(v_inst_1797_);
v___f_1804_ = lean_alloc_closure((void*)(l_Lean_checkPrivateInPublic___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_1804_, 0, v_____do__lift_1803_);
lean_closure_set(v___f_1804_, 1, v_toPure_1795_);
lean_closure_set(v___f_1804_, 2, v_id_1796_);
lean_closure_set(v___f_1804_, 3, v_inst_1797_);
lean_closure_set(v___f_1804_, 4, v_inst_1798_);
lean_closure_set(v___f_1804_, 5, v_inst_1799_);
lean_closure_set(v___f_1804_, 6, v_inst_1800_);
v___x_1805_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_1806_ = l_Lean_Option_getM___redArg(v_inst_1797_, v_inst_1800_, v___x_1801_, v___x_1805_);
v___x_1807_ = lean_apply_4(v_toBind_1802_, lean_box(0), lean_box(0), v___x_1806_, v___f_1804_);
return v___x_1807_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg(lean_object* v_inst_1808_, lean_object* v_inst_1809_, lean_object* v_inst_1810_, lean_object* v_inst_1811_, lean_object* v_inst_1812_, lean_object* v_id_1813_){
_start:
{
lean_object* v___x_1814_; lean_object* v_toApplicative_1815_; lean_object* v_toBind_1816_; lean_object* v_getEnv_1817_; lean_object* v_toPure_1818_; lean_object* v___f_1819_; lean_object* v___x_1820_; 
v___x_1814_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1815_ = lean_ctor_get(v_inst_1808_, 0);
v_toBind_1816_ = lean_ctor_get(v_inst_1808_, 1);
lean_inc_n(v_toBind_1816_, 2);
v_getEnv_1817_ = lean_ctor_get(v_inst_1809_, 0);
lean_inc(v_getEnv_1817_);
lean_dec_ref(v_inst_1809_);
v_toPure_1818_ = lean_ctor_get(v_toApplicative_1815_, 1);
lean_inc(v_toPure_1818_);
v___f_1819_ = lean_alloc_closure((void*)(l_Lean_checkPrivateInPublic___redArg___lam__1), 9, 8);
lean_closure_set(v___f_1819_, 0, v_toPure_1818_);
lean_closure_set(v___f_1819_, 1, v_id_1813_);
lean_closure_set(v___f_1819_, 2, v_inst_1808_);
lean_closure_set(v___f_1819_, 3, v_inst_1811_);
lean_closure_set(v___f_1819_, 4, v_inst_1812_);
lean_closure_set(v___f_1819_, 5, v_inst_1810_);
lean_closure_set(v___f_1819_, 6, v___x_1814_);
lean_closure_set(v___f_1819_, 7, v_toBind_1816_);
v___x_1820_ = lean_apply_4(v_toBind_1816_, lean_box(0), lean_box(0), v_getEnv_1817_, v___f_1819_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic(lean_object* v_m_1821_, lean_object* v_inst_1822_, lean_object* v_inst_1823_, lean_object* v_inst_1824_, lean_object* v_inst_1825_, lean_object* v_inst_1826_, lean_object* v_id_1827_){
_start:
{
lean_object* v___x_1828_; 
v___x_1828_ = l_Lean_checkPrivateInPublic___redArg(v_inst_1822_, v_inst_1823_, v_inst_1824_, v_inst_1825_, v_inst_1826_, v_id_1827_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__0(lean_object* v_env_1829_, lean_object* v_n_1830_, lean_object* v_toPure_1831_, uint8_t v___y_1832_, uint8_t v___x_1833_, lean_object* v_____r_1834_){
_start:
{
lean_object* v___x_1835_; 
v___x_1835_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1829_, v_n_1830_);
if (!lean_is_scalar(v___x_1835_))
{
lean_object* v_val_1838_; lean_object* v___x_1839_; uint8_t v_isModule_1840_; 
v_val_1838_ = lean_ctor_get(v___x_1835_, 0);
lean_inc(v_val_1838_);
lean_dec_ref_known(v___x_1835_, 1);
v___x_1839_ = l_Lean_Environment_header(v_env_1829_);
v_isModule_1840_ = lean_ctor_get_uint8(v___x_1839_, sizeof(void*)*8 + 4);
if (v_isModule_1840_ == 0)
{
lean_object* v___x_1841_; lean_object* v___x_1842_; 
lean_dec_ref(v___x_1839_);
lean_dec(v_val_1838_);
v___x_1841_ = lean_box(v___x_1833_);
v___x_1842_ = lean_apply_2(v_toPure_1831_, lean_box(0), v___x_1841_);
return v___x_1842_;
}
else
{
lean_object* v_modules_1843_; lean_object* v___x_1844_; uint8_t v___x_1845_; 
v_modules_1843_ = lean_ctor_get(v___x_1839_, 3);
lean_inc_ref(v_modules_1843_);
lean_dec_ref(v___x_1839_);
v___x_1844_ = lean_array_get_size(v_modules_1843_);
v___x_1845_ = lean_nat_dec_lt(v_val_1838_, v___x_1844_);
if (v___x_1845_ == 0)
{
lean_object* v___x_1846_; lean_object* v___x_1847_; 
lean_dec_ref(v_modules_1843_);
lean_dec(v_val_1838_);
v___x_1846_ = lean_box(v_isModule_1840_);
v___x_1847_ = lean_apply_2(v_toPure_1831_, lean_box(0), v___x_1846_);
return v___x_1847_;
}
else
{
lean_object* v___x_1848_; lean_object* v_toImport_1849_; uint8_t v_importAll_1850_; 
v___x_1848_ = lean_array_fget(v_modules_1843_, v_val_1838_);
lean_dec(v_val_1838_);
lean_dec_ref(v_modules_1843_);
v_toImport_1849_ = lean_ctor_get(v___x_1848_, 0);
lean_inc_ref(v_toImport_1849_);
lean_dec(v___x_1848_);
v_importAll_1850_ = lean_ctor_get_uint8(v_toImport_1849_, sizeof(void*)*1);
lean_dec_ref(v_toImport_1849_);
if (v_importAll_1850_ == 0)
{
lean_object* v___x_1851_; lean_object* v___x_1852_; 
v___x_1851_ = lean_box(v_isModule_1840_);
v___x_1852_ = lean_apply_2(v_toPure_1831_, lean_box(0), v___x_1851_);
return v___x_1852_;
}
else
{
lean_object* v___x_1853_; lean_object* v___x_1854_; 
v___x_1853_ = lean_box(v___y_1832_);
v___x_1854_ = lean_apply_2(v_toPure_1831_, lean_box(0), v___x_1853_);
return v___x_1854_;
}
}
}
}
else
{
lean_object* v___x_1836_; lean_object* v___x_1837_; 
v___x_1836_ = lean_box(v___y_1832_);
v___x_1837_ = lean_apply_2(v_toPure_1831_, lean_box(0), v___x_1836_);
return v___x_1837_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__0___boxed(lean_object* v_env_1855_, lean_object* v_n_1856_, lean_object* v_toPure_1857_, lean_object* v___y_1858_, lean_object* v___x_1859_, lean_object* v_____r_1860_){
_start:
{
uint8_t v___y_382__boxed_1861_; uint8_t v___x_383__boxed_1862_; lean_object* v_res_1863_; 
v___y_382__boxed_1861_ = lean_unbox(v___y_1858_);
v___x_383__boxed_1862_ = lean_unbox(v___x_1859_);
v_res_1863_ = l_Lean_isInaccessiblePrivateName___redArg___lam__0(v_env_1855_, v_n_1856_, v_toPure_1857_, v___y_382__boxed_1861_, v___x_383__boxed_1862_, v_____r_1860_);
lean_dec(v_n_1856_);
lean_dec_ref(v_env_1855_);
return v_res_1863_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__1(lean_object* v_env_1864_, lean_object* v_n_1865_, lean_object* v_toPure_1866_, uint8_t v___x_1867_, lean_object* v_inst_1868_, lean_object* v_inst_1869_, lean_object* v_inst_1870_, lean_object* v_inst_1871_, lean_object* v_inst_1872_, lean_object* v_toBind_1873_, uint8_t v___y_1874_, uint8_t v_____do__lift_1875_){
_start:
{
uint8_t v___y_1877_; uint8_t v_isExporting_1883_; 
v_isExporting_1883_ = lean_ctor_get_uint8(v_env_1864_, sizeof(void*)*13);
if (v_isExporting_1883_ == 0)
{
v___y_1877_ = v___y_1874_;
goto v___jp_1876_;
}
else
{
if (v_____do__lift_1875_ == 0)
{
lean_object* v___x_1884_; lean_object* v___x_1885_; 
lean_dec(v_toBind_1873_);
lean_dec(v_inst_1872_);
lean_dec_ref(v_inst_1871_);
lean_dec_ref(v_inst_1870_);
lean_dec_ref(v_inst_1869_);
lean_dec_ref(v_inst_1868_);
lean_dec(v_n_1865_);
lean_dec_ref(v_env_1864_);
v___x_1884_ = lean_box(v___x_1867_);
v___x_1885_ = lean_apply_2(v_toPure_1866_, lean_box(0), v___x_1884_);
return v___x_1885_;
}
else
{
v___y_1877_ = v___y_1874_;
goto v___jp_1876_;
}
}
v___jp_1876_:
{
lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___f_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; 
v___x_1878_ = lean_box(v___y_1877_);
v___x_1879_ = lean_box(v___x_1867_);
lean_inc(v_n_1865_);
v___f_1880_ = lean_alloc_closure((void*)(l_Lean_isInaccessiblePrivateName___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1880_, 0, v_env_1864_);
lean_closure_set(v___f_1880_, 1, v_n_1865_);
lean_closure_set(v___f_1880_, 2, v_toPure_1866_);
lean_closure_set(v___f_1880_, 3, v___x_1878_);
lean_closure_set(v___f_1880_, 4, v___x_1879_);
v___x_1881_ = l_Lean_checkPrivateInPublic___redArg(v_inst_1868_, v_inst_1869_, v_inst_1870_, v_inst_1871_, v_inst_1872_, v_n_1865_);
v___x_1882_ = lean_apply_4(v_toBind_1873_, lean_box(0), lean_box(0), v___x_1881_, v___f_1880_);
return v___x_1882_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__1___boxed(lean_object* v_env_1886_, lean_object* v_n_1887_, lean_object* v_toPure_1888_, lean_object* v___x_1889_, lean_object* v_inst_1890_, lean_object* v_inst_1891_, lean_object* v_inst_1892_, lean_object* v_inst_1893_, lean_object* v_inst_1894_, lean_object* v_toBind_1895_, lean_object* v___y_1896_, lean_object* v_____do__lift_1897_){
_start:
{
uint8_t v___x_423__boxed_1898_; uint8_t v___y_429__boxed_1899_; uint8_t v_____do__lift_430__boxed_1900_; lean_object* v_res_1901_; 
v___x_423__boxed_1898_ = lean_unbox(v___x_1889_);
v___y_429__boxed_1899_ = lean_unbox(v___y_1896_);
v_____do__lift_430__boxed_1900_ = lean_unbox(v_____do__lift_1897_);
v_res_1901_ = l_Lean_isInaccessiblePrivateName___redArg___lam__1(v_env_1886_, v_n_1887_, v_toPure_1888_, v___x_423__boxed_1898_, v_inst_1890_, v_inst_1891_, v_inst_1892_, v_inst_1893_, v_inst_1894_, v_toBind_1895_, v___y_429__boxed_1899_, v_____do__lift_430__boxed_1900_);
return v_res_1901_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__2(lean_object* v_n_1902_, lean_object* v_toPure_1903_, uint8_t v___x_1904_, lean_object* v_inst_1905_, lean_object* v_inst_1906_, lean_object* v_inst_1907_, lean_object* v_inst_1908_, lean_object* v_inst_1909_, lean_object* v_toBind_1910_, uint8_t v___y_1911_, lean_object* v___x_1912_, lean_object* v_env_1913_){
_start:
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___f_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
v___x_1914_ = lean_box(v___x_1904_);
v___x_1915_ = lean_box(v___y_1911_);
lean_inc(v_toBind_1910_);
lean_inc_ref(v_inst_1907_);
lean_inc_ref(v_inst_1905_);
v___f_1916_ = lean_alloc_closure((void*)(l_Lean_isInaccessiblePrivateName___redArg___lam__1___boxed), 12, 11);
lean_closure_set(v___f_1916_, 0, v_env_1913_);
lean_closure_set(v___f_1916_, 1, v_n_1902_);
lean_closure_set(v___f_1916_, 2, v_toPure_1903_);
lean_closure_set(v___f_1916_, 3, v___x_1914_);
lean_closure_set(v___f_1916_, 4, v_inst_1905_);
lean_closure_set(v___f_1916_, 5, v_inst_1906_);
lean_closure_set(v___f_1916_, 6, v_inst_1907_);
lean_closure_set(v___f_1916_, 7, v_inst_1908_);
lean_closure_set(v___f_1916_, 8, v_inst_1909_);
lean_closure_set(v___f_1916_, 9, v_toBind_1910_);
lean_closure_set(v___f_1916_, 10, v___x_1915_);
v___x_1917_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_1918_ = l_Lean_Option_getM___redArg(v_inst_1905_, v_inst_1907_, v___x_1912_, v___x_1917_);
v___x_1919_ = lean_apply_4(v_toBind_1910_, lean_box(0), lean_box(0), v___x_1918_, v___f_1916_);
return v___x_1919_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__2___boxed(lean_object* v_n_1920_, lean_object* v_toPure_1921_, lean_object* v___x_1922_, lean_object* v_inst_1923_, lean_object* v_inst_1924_, lean_object* v_inst_1925_, lean_object* v_inst_1926_, lean_object* v_inst_1927_, lean_object* v_toBind_1928_, lean_object* v___y_1929_, lean_object* v___x_1930_, lean_object* v_env_1931_){
_start:
{
uint8_t v___x_465__boxed_1932_; uint8_t v___y_471__boxed_1933_; lean_object* v_res_1934_; 
v___x_465__boxed_1932_ = lean_unbox(v___x_1922_);
v___y_471__boxed_1933_ = lean_unbox(v___y_1929_);
v_res_1934_ = l_Lean_isInaccessiblePrivateName___redArg___lam__2(v_n_1920_, v_toPure_1921_, v___x_465__boxed_1932_, v_inst_1923_, v_inst_1924_, v_inst_1925_, v_inst_1926_, v_inst_1927_, v_toBind_1928_, v___y_471__boxed_1933_, v___x_1930_, v_env_1931_);
return v_res_1934_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg(lean_object* v_inst_1935_, lean_object* v_inst_1936_, lean_object* v_inst_1937_, lean_object* v_inst_1938_, lean_object* v_inst_1939_, lean_object* v_n_1940_){
_start:
{
lean_object* v___x_1941_; uint8_t v___y_1943_; uint8_t v___x_1958_; 
v___x_1941_ = l_Lean_KVMap_instValueBool;
v___x_1958_ = l_Lean_isPrivateName(v_n_1940_);
if (v___x_1958_ == 0)
{
uint8_t v___x_1959_; 
v___x_1959_ = 1;
v___y_1943_ = v___x_1959_;
goto v___jp_1942_;
}
else
{
uint8_t v___x_1960_; 
v___x_1960_ = 0;
v___y_1943_ = v___x_1960_;
goto v___jp_1942_;
}
v___jp_1942_:
{
if (v___y_1943_ == 0)
{
lean_object* v_toApplicative_1944_; lean_object* v_toBind_1945_; lean_object* v_toPure_1946_; lean_object* v_getEnv_1947_; uint8_t v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___f_1951_; lean_object* v___x_1952_; 
v_toApplicative_1944_ = lean_ctor_get(v_inst_1937_, 0);
v_toBind_1945_ = lean_ctor_get(v_inst_1937_, 1);
lean_inc_n(v_toBind_1945_, 2);
v_toPure_1946_ = lean_ctor_get(v_toApplicative_1944_, 1);
lean_inc(v_toPure_1946_);
v_getEnv_1947_ = lean_ctor_get(v_inst_1938_, 0);
lean_inc(v_getEnv_1947_);
v___x_1948_ = 1;
v___x_1949_ = lean_box(v___x_1948_);
v___x_1950_ = lean_box(v___y_1943_);
v___f_1951_ = lean_alloc_closure((void*)(l_Lean_isInaccessiblePrivateName___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_1951_, 0, v_n_1940_);
lean_closure_set(v___f_1951_, 1, v_toPure_1946_);
lean_closure_set(v___f_1951_, 2, v___x_1949_);
lean_closure_set(v___f_1951_, 3, v_inst_1937_);
lean_closure_set(v___f_1951_, 4, v_inst_1938_);
lean_closure_set(v___f_1951_, 5, v_inst_1939_);
lean_closure_set(v___f_1951_, 6, v_inst_1935_);
lean_closure_set(v___f_1951_, 7, v_inst_1936_);
lean_closure_set(v___f_1951_, 8, v_toBind_1945_);
lean_closure_set(v___f_1951_, 9, v___x_1950_);
lean_closure_set(v___f_1951_, 10, v___x_1941_);
v___x_1952_ = lean_apply_4(v_toBind_1945_, lean_box(0), lean_box(0), v_getEnv_1947_, v___f_1951_);
return v___x_1952_;
}
else
{
lean_object* v_toApplicative_1953_; lean_object* v_toPure_1954_; uint8_t v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; 
v_toApplicative_1953_ = lean_ctor_get(v_inst_1937_, 0);
lean_inc_ref(v_toApplicative_1953_);
lean_dec(v_n_1940_);
lean_dec_ref(v_inst_1939_);
lean_dec_ref(v_inst_1938_);
lean_dec_ref(v_inst_1937_);
lean_dec(v_inst_1936_);
lean_dec_ref(v_inst_1935_);
v_toPure_1954_ = lean_ctor_get(v_toApplicative_1953_, 1);
lean_inc(v_toPure_1954_);
lean_dec_ref(v_toApplicative_1953_);
v___x_1955_ = 0;
v___x_1956_ = lean_box(v___x_1955_);
v___x_1957_ = lean_apply_2(v_toPure_1954_, lean_box(0), v___x_1956_);
return v___x_1957_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName(lean_object* v_m_1961_, lean_object* v_inst_1962_, lean_object* v_inst_1963_, lean_object* v_inst_1964_, lean_object* v_inst_1965_, lean_object* v_inst_1966_, lean_object* v_n_1967_){
_start:
{
lean_object* v___x_1968_; 
v___x_1968_ = l_Lean_isInaccessiblePrivateName___redArg(v_inst_1962_, v_inst_1963_, v_inst_1964_, v_inst_1965_, v_inst_1966_, v_n_1967_);
return v___x_1968_;
}
}
LEAN_EXPORT uint8_t l_Lean_resolveGlobalName___redArg___lam__0(lean_object* v_x_1969_){
_start:
{
lean_object* v_fst_1970_; uint8_t v___x_1971_; 
v_fst_1970_ = lean_ctor_get(v_x_1969_, 0);
v___x_1971_ = l_Lean_isPrivateName(v_fst_1970_);
return v___x_1971_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__0___boxed(lean_object* v_x_1972_){
_start:
{
uint8_t v_res_1973_; lean_object* v_r_1974_; 
v_res_1973_ = l_Lean_resolveGlobalName___redArg___lam__0(v_x_1972_);
lean_dec_ref(v_x_1972_);
v_r_1974_ = lean_box(v_res_1973_);
return v_r_1974_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__1(lean_object* v_toPure_1975_, lean_object* v_res_1976_, lean_object* v_____r_1977_){
_start:
{
lean_object* v___x_1978_; 
v___x_1978_ = lean_apply_2(v_toPure_1975_, lean_box(0), v_res_1976_);
return v___x_1978_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__2(uint8_t v_enableLog_1979_, lean_object* v_toPure_1980_, lean_object* v_res_1981_, lean_object* v___f_1982_, lean_object* v_inst_1983_, lean_object* v_inst_1984_, lean_object* v_inst_1985_, lean_object* v_inst_1986_, lean_object* v_inst_1987_, lean_object* v_toBind_1988_, lean_object* v___f_1989_, lean_object* v_____do__lift_1990_){
_start:
{
if (v_enableLog_1979_ == 0)
{
lean_object* v___x_1991_; 
lean_dec(v___f_1989_);
lean_dec(v_toBind_1988_);
lean_dec(v_inst_1987_);
lean_dec_ref(v_inst_1986_);
lean_dec_ref(v_inst_1985_);
lean_dec_ref(v_inst_1984_);
lean_dec_ref(v_inst_1983_);
lean_dec_ref(v___f_1982_);
v___x_1991_ = lean_apply_2(v_toPure_1980_, lean_box(0), v_res_1981_);
return v___x_1991_;
}
else
{
uint8_t v_isExporting_1992_; 
v_isExporting_1992_ = lean_ctor_get_uint8(v_____do__lift_1990_, sizeof(void*)*13);
if (v_isExporting_1992_ == 0)
{
lean_object* v___x_1993_; 
lean_dec(v___f_1989_);
lean_dec(v_toBind_1988_);
lean_dec(v_inst_1987_);
lean_dec_ref(v_inst_1986_);
lean_dec_ref(v_inst_1985_);
lean_dec_ref(v_inst_1984_);
lean_dec_ref(v_inst_1983_);
lean_dec_ref(v___f_1982_);
v___x_1993_ = lean_apply_2(v_toPure_1980_, lean_box(0), v_res_1981_);
return v___x_1993_;
}
else
{
lean_object* v___x_1994_; 
lean_inc(v_res_1981_);
v___x_1994_ = l_List_find_x3f___redArg(v___f_1982_, v_res_1981_);
if (lean_obj_tag(v___x_1994_) == 1)
{
lean_object* v_val_1995_; lean_object* v_fst_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; 
lean_dec(v_res_1981_);
lean_dec(v_toPure_1980_);
v_val_1995_ = lean_ctor_get(v___x_1994_, 0);
lean_inc(v_val_1995_);
lean_dec_ref_known(v___x_1994_, 1);
v_fst_1996_ = lean_ctor_get(v_val_1995_, 0);
lean_inc(v_fst_1996_);
lean_dec(v_val_1995_);
v___x_1997_ = l_Lean_checkPrivateInPublic___redArg(v_inst_1983_, v_inst_1984_, v_inst_1985_, v_inst_1986_, v_inst_1987_, v_fst_1996_);
v___x_1998_ = lean_apply_4(v_toBind_1988_, lean_box(0), lean_box(0), v___x_1997_, v___f_1989_);
return v___x_1998_;
}
else
{
lean_object* v___x_1999_; 
lean_dec(v___x_1994_);
lean_dec(v___f_1989_);
lean_dec(v_toBind_1988_);
lean_dec(v_inst_1987_);
lean_dec_ref(v_inst_1986_);
lean_dec_ref(v_inst_1985_);
lean_dec_ref(v_inst_1984_);
lean_dec_ref(v_inst_1983_);
v___x_1999_ = lean_apply_2(v_toPure_1980_, lean_box(0), v_res_1981_);
return v___x_1999_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__2___boxed(lean_object* v_enableLog_2000_, lean_object* v_toPure_2001_, lean_object* v_res_2002_, lean_object* v___f_2003_, lean_object* v_inst_2004_, lean_object* v_inst_2005_, lean_object* v_inst_2006_, lean_object* v_inst_2007_, lean_object* v_inst_2008_, lean_object* v_toBind_2009_, lean_object* v___f_2010_, lean_object* v_____do__lift_2011_){
_start:
{
uint8_t v_enableLog_boxed_2012_; lean_object* v_res_2013_; 
v_enableLog_boxed_2012_ = lean_unbox(v_enableLog_2000_);
v_res_2013_ = l_Lean_resolveGlobalName___redArg___lam__2(v_enableLog_boxed_2012_, v_toPure_2001_, v_res_2002_, v___f_2003_, v_inst_2004_, v_inst_2005_, v_inst_2006_, v_inst_2007_, v_inst_2008_, v_toBind_2009_, v___f_2010_, v_____do__lift_2011_);
lean_dec_ref(v_____do__lift_2011_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__3(lean_object* v_____do__lift_2014_, lean_object* v_____do__lift_2015_, lean_object* v_____do__lift_2016_, lean_object* v_id_2017_, lean_object* v_toPure_2018_, uint8_t v_enableLog_2019_, lean_object* v___f_2020_, lean_object* v_inst_2021_, lean_object* v_inst_2022_, lean_object* v_inst_2023_, lean_object* v_inst_2024_, lean_object* v_inst_2025_, lean_object* v_toBind_2026_, lean_object* v_getEnv_2027_, lean_object* v_____do__lift_2028_){
_start:
{
lean_object* v_res_2029_; lean_object* v___f_2030_; lean_object* v___x_2031_; lean_object* v___f_2032_; lean_object* v___x_2033_; 
v_res_2029_ = l_Lean_ResolveName_resolveGlobalName(v_____do__lift_2014_, v_____do__lift_2015_, v_____do__lift_2016_, v_____do__lift_2028_, v_id_2017_);
lean_inc(v_res_2029_);
lean_inc(v_toPure_2018_);
v___f_2030_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2030_, 0, v_toPure_2018_);
lean_closure_set(v___f_2030_, 1, v_res_2029_);
v___x_2031_ = lean_box(v_enableLog_2019_);
lean_inc(v_toBind_2026_);
v___f_2032_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_2032_, 0, v___x_2031_);
lean_closure_set(v___f_2032_, 1, v_toPure_2018_);
lean_closure_set(v___f_2032_, 2, v_res_2029_);
lean_closure_set(v___f_2032_, 3, v___f_2020_);
lean_closure_set(v___f_2032_, 4, v_inst_2021_);
lean_closure_set(v___f_2032_, 5, v_inst_2022_);
lean_closure_set(v___f_2032_, 6, v_inst_2023_);
lean_closure_set(v___f_2032_, 7, v_inst_2024_);
lean_closure_set(v___f_2032_, 8, v_inst_2025_);
lean_closure_set(v___f_2032_, 9, v_toBind_2026_);
lean_closure_set(v___f_2032_, 10, v___f_2030_);
v___x_2033_ = lean_apply_4(v_toBind_2026_, lean_box(0), lean_box(0), v_getEnv_2027_, v___f_2032_);
return v___x_2033_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__3___boxed(lean_object* v_____do__lift_2034_, lean_object* v_____do__lift_2035_, lean_object* v_____do__lift_2036_, lean_object* v_id_2037_, lean_object* v_toPure_2038_, lean_object* v_enableLog_2039_, lean_object* v___f_2040_, lean_object* v_inst_2041_, lean_object* v_inst_2042_, lean_object* v_inst_2043_, lean_object* v_inst_2044_, lean_object* v_inst_2045_, lean_object* v_toBind_2046_, lean_object* v_getEnv_2047_, lean_object* v_____do__lift_2048_){
_start:
{
uint8_t v_enableLog_boxed_2049_; lean_object* v_res_2050_; 
v_enableLog_boxed_2049_ = lean_unbox(v_enableLog_2039_);
v_res_2050_ = l_Lean_resolveGlobalName___redArg___lam__3(v_____do__lift_2034_, v_____do__lift_2035_, v_____do__lift_2036_, v_id_2037_, v_toPure_2038_, v_enableLog_boxed_2049_, v___f_2040_, v_inst_2041_, v_inst_2042_, v_inst_2043_, v_inst_2044_, v_inst_2045_, v_toBind_2046_, v_getEnv_2047_, v_____do__lift_2048_);
lean_dec_ref(v_____do__lift_2035_);
lean_dec_ref(v_____do__lift_2034_);
return v_res_2050_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__4(lean_object* v_____do__lift_2051_, lean_object* v_____do__lift_2052_, lean_object* v_id_2053_, lean_object* v_toPure_2054_, uint8_t v_enableLog_2055_, lean_object* v___f_2056_, lean_object* v_inst_2057_, lean_object* v_inst_2058_, lean_object* v_inst_2059_, lean_object* v_inst_2060_, lean_object* v_inst_2061_, lean_object* v_toBind_2062_, lean_object* v_getEnv_2063_, lean_object* v_getOpenDecls_2064_, lean_object* v_____do__lift_2065_){
_start:
{
lean_object* v___x_2066_; lean_object* v___f_2067_; lean_object* v___x_2068_; 
v___x_2066_ = lean_box(v_enableLog_2055_);
lean_inc(v_toBind_2062_);
v___f_2067_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__3___boxed), 15, 14);
lean_closure_set(v___f_2067_, 0, v_____do__lift_2051_);
lean_closure_set(v___f_2067_, 1, v_____do__lift_2052_);
lean_closure_set(v___f_2067_, 2, v_____do__lift_2065_);
lean_closure_set(v___f_2067_, 3, v_id_2053_);
lean_closure_set(v___f_2067_, 4, v_toPure_2054_);
lean_closure_set(v___f_2067_, 5, v___x_2066_);
lean_closure_set(v___f_2067_, 6, v___f_2056_);
lean_closure_set(v___f_2067_, 7, v_inst_2057_);
lean_closure_set(v___f_2067_, 8, v_inst_2058_);
lean_closure_set(v___f_2067_, 9, v_inst_2059_);
lean_closure_set(v___f_2067_, 10, v_inst_2060_);
lean_closure_set(v___f_2067_, 11, v_inst_2061_);
lean_closure_set(v___f_2067_, 12, v_toBind_2062_);
lean_closure_set(v___f_2067_, 13, v_getEnv_2063_);
v___x_2068_ = lean_apply_4(v_toBind_2062_, lean_box(0), lean_box(0), v_getOpenDecls_2064_, v___f_2067_);
return v___x_2068_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__4___boxed(lean_object* v_____do__lift_2069_, lean_object* v_____do__lift_2070_, lean_object* v_id_2071_, lean_object* v_toPure_2072_, lean_object* v_enableLog_2073_, lean_object* v___f_2074_, lean_object* v_inst_2075_, lean_object* v_inst_2076_, lean_object* v_inst_2077_, lean_object* v_inst_2078_, lean_object* v_inst_2079_, lean_object* v_toBind_2080_, lean_object* v_getEnv_2081_, lean_object* v_getOpenDecls_2082_, lean_object* v_____do__lift_2083_){
_start:
{
uint8_t v_enableLog_boxed_2084_; lean_object* v_res_2085_; 
v_enableLog_boxed_2084_ = lean_unbox(v_enableLog_2073_);
v_res_2085_ = l_Lean_resolveGlobalName___redArg___lam__4(v_____do__lift_2069_, v_____do__lift_2070_, v_id_2071_, v_toPure_2072_, v_enableLog_boxed_2084_, v___f_2074_, v_inst_2075_, v_inst_2076_, v_inst_2077_, v_inst_2078_, v_inst_2079_, v_toBind_2080_, v_getEnv_2081_, v_getOpenDecls_2082_, v_____do__lift_2083_);
return v_res_2085_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__5(lean_object* v_inst_2086_, lean_object* v_____do__lift_2087_, lean_object* v_id_2088_, lean_object* v_toPure_2089_, uint8_t v_enableLog_2090_, lean_object* v___f_2091_, lean_object* v_inst_2092_, lean_object* v_inst_2093_, lean_object* v_inst_2094_, lean_object* v_inst_2095_, lean_object* v_inst_2096_, lean_object* v_toBind_2097_, lean_object* v_getEnv_2098_, lean_object* v_____do__lift_2099_){
_start:
{
lean_object* v_getCurrNamespace_2100_; lean_object* v_getOpenDecls_2101_; lean_object* v___x_2102_; lean_object* v___f_2103_; lean_object* v___x_2104_; 
v_getCurrNamespace_2100_ = lean_ctor_get(v_inst_2086_, 0);
lean_inc(v_getCurrNamespace_2100_);
v_getOpenDecls_2101_ = lean_ctor_get(v_inst_2086_, 1);
lean_inc(v_getOpenDecls_2101_);
lean_dec_ref(v_inst_2086_);
v___x_2102_ = lean_box(v_enableLog_2090_);
lean_inc(v_toBind_2097_);
v___f_2103_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__4___boxed), 15, 14);
lean_closure_set(v___f_2103_, 0, v_____do__lift_2087_);
lean_closure_set(v___f_2103_, 1, v_____do__lift_2099_);
lean_closure_set(v___f_2103_, 2, v_id_2088_);
lean_closure_set(v___f_2103_, 3, v_toPure_2089_);
lean_closure_set(v___f_2103_, 4, v___x_2102_);
lean_closure_set(v___f_2103_, 5, v___f_2091_);
lean_closure_set(v___f_2103_, 6, v_inst_2092_);
lean_closure_set(v___f_2103_, 7, v_inst_2093_);
lean_closure_set(v___f_2103_, 8, v_inst_2094_);
lean_closure_set(v___f_2103_, 9, v_inst_2095_);
lean_closure_set(v___f_2103_, 10, v_inst_2096_);
lean_closure_set(v___f_2103_, 11, v_toBind_2097_);
lean_closure_set(v___f_2103_, 12, v_getEnv_2098_);
lean_closure_set(v___f_2103_, 13, v_getOpenDecls_2101_);
v___x_2104_ = lean_apply_4(v_toBind_2097_, lean_box(0), lean_box(0), v_getCurrNamespace_2100_, v___f_2103_);
return v___x_2104_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__5___boxed(lean_object* v_inst_2105_, lean_object* v_____do__lift_2106_, lean_object* v_id_2107_, lean_object* v_toPure_2108_, lean_object* v_enableLog_2109_, lean_object* v___f_2110_, lean_object* v_inst_2111_, lean_object* v_inst_2112_, lean_object* v_inst_2113_, lean_object* v_inst_2114_, lean_object* v_inst_2115_, lean_object* v_toBind_2116_, lean_object* v_getEnv_2117_, lean_object* v_____do__lift_2118_){
_start:
{
uint8_t v_enableLog_boxed_2119_; lean_object* v_res_2120_; 
v_enableLog_boxed_2119_ = lean_unbox(v_enableLog_2109_);
v_res_2120_ = l_Lean_resolveGlobalName___redArg___lam__5(v_inst_2105_, v_____do__lift_2106_, v_id_2107_, v_toPure_2108_, v_enableLog_boxed_2119_, v___f_2110_, v_inst_2111_, v_inst_2112_, v_inst_2113_, v_inst_2114_, v_inst_2115_, v_toBind_2116_, v_getEnv_2117_, v_____do__lift_2118_);
return v_res_2120_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__6(lean_object* v_inst_2121_, lean_object* v_inst_2122_, lean_object* v_id_2123_, lean_object* v_toPure_2124_, uint8_t v_enableLog_2125_, lean_object* v___f_2126_, lean_object* v_inst_2127_, lean_object* v_inst_2128_, lean_object* v_inst_2129_, lean_object* v_inst_2130_, lean_object* v_toBind_2131_, lean_object* v_getEnv_2132_, lean_object* v_____do__lift_2133_){
_start:
{
lean_object* v_getOptions_2134_; lean_object* v___x_2135_; lean_object* v___f_2136_; lean_object* v___x_2137_; 
v_getOptions_2134_ = lean_ctor_get(v_inst_2121_, 0);
lean_inc(v_getOptions_2134_);
v___x_2135_ = lean_box(v_enableLog_2125_);
lean_inc(v_toBind_2131_);
v___f_2136_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__5___boxed), 14, 13);
lean_closure_set(v___f_2136_, 0, v_inst_2122_);
lean_closure_set(v___f_2136_, 1, v_____do__lift_2133_);
lean_closure_set(v___f_2136_, 2, v_id_2123_);
lean_closure_set(v___f_2136_, 3, v_toPure_2124_);
lean_closure_set(v___f_2136_, 4, v___x_2135_);
lean_closure_set(v___f_2136_, 5, v___f_2126_);
lean_closure_set(v___f_2136_, 6, v_inst_2127_);
lean_closure_set(v___f_2136_, 7, v_inst_2128_);
lean_closure_set(v___f_2136_, 8, v_inst_2121_);
lean_closure_set(v___f_2136_, 9, v_inst_2129_);
lean_closure_set(v___f_2136_, 10, v_inst_2130_);
lean_closure_set(v___f_2136_, 11, v_toBind_2131_);
lean_closure_set(v___f_2136_, 12, v_getEnv_2132_);
v___x_2137_ = lean_apply_4(v_toBind_2131_, lean_box(0), lean_box(0), v_getOptions_2134_, v___f_2136_);
return v___x_2137_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__6___boxed(lean_object* v_inst_2138_, lean_object* v_inst_2139_, lean_object* v_id_2140_, lean_object* v_toPure_2141_, lean_object* v_enableLog_2142_, lean_object* v___f_2143_, lean_object* v_inst_2144_, lean_object* v_inst_2145_, lean_object* v_inst_2146_, lean_object* v_inst_2147_, lean_object* v_toBind_2148_, lean_object* v_getEnv_2149_, lean_object* v_____do__lift_2150_){
_start:
{
uint8_t v_enableLog_boxed_2151_; lean_object* v_res_2152_; 
v_enableLog_boxed_2151_ = lean_unbox(v_enableLog_2142_);
v_res_2152_ = l_Lean_resolveGlobalName___redArg___lam__6(v_inst_2138_, v_inst_2139_, v_id_2140_, v_toPure_2141_, v_enableLog_boxed_2151_, v___f_2143_, v_inst_2144_, v_inst_2145_, v_inst_2146_, v_inst_2147_, v_toBind_2148_, v_getEnv_2149_, v_____do__lift_2150_);
return v_res_2152_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg(lean_object* v_inst_2154_, lean_object* v_inst_2155_, lean_object* v_inst_2156_, lean_object* v_inst_2157_, lean_object* v_inst_2158_, lean_object* v_inst_2159_, lean_object* v_id_2160_, uint8_t v_enableLog_2161_){
_start:
{
lean_object* v_toApplicative_2162_; lean_object* v_toBind_2163_; lean_object* v_getEnv_2164_; lean_object* v_toPure_2165_; lean_object* v___f_2166_; lean_object* v___x_2167_; lean_object* v___f_2168_; lean_object* v___x_2169_; 
v_toApplicative_2162_ = lean_ctor_get(v_inst_2154_, 0);
v_toBind_2163_ = lean_ctor_get(v_inst_2154_, 1);
lean_inc_n(v_toBind_2163_, 2);
v_getEnv_2164_ = lean_ctor_get(v_inst_2156_, 0);
lean_inc_n(v_getEnv_2164_, 2);
v_toPure_2165_ = lean_ctor_get(v_toApplicative_2162_, 1);
lean_inc(v_toPure_2165_);
v___f_2166_ = ((lean_object*)(l_Lean_resolveGlobalName___redArg___closed__0));
v___x_2167_ = lean_box(v_enableLog_2161_);
v___f_2168_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__6___boxed), 13, 12);
lean_closure_set(v___f_2168_, 0, v_inst_2157_);
lean_closure_set(v___f_2168_, 1, v_inst_2155_);
lean_closure_set(v___f_2168_, 2, v_id_2160_);
lean_closure_set(v___f_2168_, 3, v_toPure_2165_);
lean_closure_set(v___f_2168_, 4, v___x_2167_);
lean_closure_set(v___f_2168_, 5, v___f_2166_);
lean_closure_set(v___f_2168_, 6, v_inst_2154_);
lean_closure_set(v___f_2168_, 7, v_inst_2156_);
lean_closure_set(v___f_2168_, 8, v_inst_2158_);
lean_closure_set(v___f_2168_, 9, v_inst_2159_);
lean_closure_set(v___f_2168_, 10, v_toBind_2163_);
lean_closure_set(v___f_2168_, 11, v_getEnv_2164_);
v___x_2169_ = lean_apply_4(v_toBind_2163_, lean_box(0), lean_box(0), v_getEnv_2164_, v___f_2168_);
return v___x_2169_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___boxed(lean_object* v_inst_2170_, lean_object* v_inst_2171_, lean_object* v_inst_2172_, lean_object* v_inst_2173_, lean_object* v_inst_2174_, lean_object* v_inst_2175_, lean_object* v_id_2176_, lean_object* v_enableLog_2177_){
_start:
{
uint8_t v_enableLog_boxed_2178_; lean_object* v_res_2179_; 
v_enableLog_boxed_2178_ = lean_unbox(v_enableLog_2177_);
v_res_2179_ = l_Lean_resolveGlobalName___redArg(v_inst_2170_, v_inst_2171_, v_inst_2172_, v_inst_2173_, v_inst_2174_, v_inst_2175_, v_id_2176_, v_enableLog_boxed_2178_);
return v_res_2179_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName(lean_object* v_m_2180_, lean_object* v_inst_2181_, lean_object* v_inst_2182_, lean_object* v_inst_2183_, lean_object* v_inst_2184_, lean_object* v_inst_2185_, lean_object* v_inst_2186_, lean_object* v_id_2187_, uint8_t v_enableLog_2188_){
_start:
{
lean_object* v___x_2189_; 
v___x_2189_ = l_Lean_resolveGlobalName___redArg(v_inst_2181_, v_inst_2182_, v_inst_2183_, v_inst_2184_, v_inst_2185_, v_inst_2186_, v_id_2187_, v_enableLog_2188_);
return v___x_2189_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___boxed(lean_object* v_m_2190_, lean_object* v_inst_2191_, lean_object* v_inst_2192_, lean_object* v_inst_2193_, lean_object* v_inst_2194_, lean_object* v_inst_2195_, lean_object* v_inst_2196_, lean_object* v_id_2197_, lean_object* v_enableLog_2198_){
_start:
{
uint8_t v_enableLog_boxed_2199_; lean_object* v_res_2200_; 
v_enableLog_boxed_2199_ = lean_unbox(v_enableLog_2198_);
v_res_2200_ = l_Lean_resolveGlobalName(v_m_2190_, v_inst_2191_, v_inst_2192_, v_inst_2193_, v_inst_2194_, v_inst_2195_, v_inst_2196_, v_id_2197_, v_enableLog_boxed_2199_);
return v_res_2200_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__0(lean_object* v_toPure_2201_, lean_object* v_nss_2202_, lean_object* v_____r_2203_){
_start:
{
lean_object* v___x_2204_; 
v___x_2204_ = lean_apply_2(v_toPure_2201_, lean_box(0), v_nss_2202_);
return v___x_2204_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1(lean_object* v_____do__lift_2207_, lean_object* v_____do__lift_2208_, lean_object* v_id_2209_, uint8_t v_allowEmpty_2210_, lean_object* v_toPure_2211_, lean_object* v_inst_2212_, lean_object* v_inst_2213_, lean_object* v_toBind_2214_, lean_object* v_____do__lift_2215_){
_start:
{
lean_object* v_nss_2216_; 
lean_inc(v_id_2209_);
v_nss_2216_ = l_Lean_ResolveName_resolveNamespace(v_____do__lift_2207_, v_____do__lift_2208_, v_____do__lift_2215_, v_id_2209_);
if (v_allowEmpty_2210_ == 0)
{
uint8_t v___x_2217_; 
v___x_2217_ = l_List_isEmpty___redArg(v_nss_2216_);
if (v___x_2217_ == 0)
{
lean_object* v___x_2218_; 
lean_dec(v_toBind_2214_);
lean_dec_ref(v_inst_2213_);
lean_dec_ref(v_inst_2212_);
lean_dec(v_id_2209_);
v___x_2218_ = lean_apply_2(v_toPure_2211_, lean_box(0), v_nss_2216_);
return v___x_2218_;
}
else
{
lean_object* v___f_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; 
v___f_2219_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2219_, 0, v_toPure_2211_);
lean_closure_set(v___f_2219_, 1, v_nss_2216_);
v___x_2220_ = ((lean_object*)(l_Lean_resolveNamespaceCore___redArg___lam__1___closed__0));
v___x_2221_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_id_2209_, v___x_2217_);
v___x_2222_ = lean_string_append(v___x_2220_, v___x_2221_);
lean_dec_ref(v___x_2221_);
v___x_2223_ = ((lean_object*)(l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1));
v___x_2224_ = lean_string_append(v___x_2222_, v___x_2223_);
v___x_2225_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2225_, 0, v___x_2224_);
v___x_2226_ = l_Lean_MessageData_ofFormat(v___x_2225_);
v___x_2227_ = l_Lean_throwError___redArg(v_inst_2212_, v_inst_2213_, v___x_2226_);
v___x_2228_ = lean_apply_4(v_toBind_2214_, lean_box(0), lean_box(0), v___x_2227_, v___f_2219_);
return v___x_2228_;
}
}
else
{
lean_object* v___x_2229_; 
lean_dec(v_toBind_2214_);
lean_dec_ref(v_inst_2213_);
lean_dec_ref(v_inst_2212_);
lean_dec(v_id_2209_);
v___x_2229_ = lean_apply_2(v_toPure_2211_, lean_box(0), v_nss_2216_);
return v___x_2229_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1___boxed(lean_object* v_____do__lift_2230_, lean_object* v_____do__lift_2231_, lean_object* v_id_2232_, lean_object* v_allowEmpty_2233_, lean_object* v_toPure_2234_, lean_object* v_inst_2235_, lean_object* v_inst_2236_, lean_object* v_toBind_2237_, lean_object* v_____do__lift_2238_){
_start:
{
uint8_t v_allowEmpty_boxed_2239_; lean_object* v_res_2240_; 
v_allowEmpty_boxed_2239_ = lean_unbox(v_allowEmpty_2233_);
v_res_2240_ = l_Lean_resolveNamespaceCore___redArg___lam__1(v_____do__lift_2230_, v_____do__lift_2231_, v_id_2232_, v_allowEmpty_boxed_2239_, v_toPure_2234_, v_inst_2235_, v_inst_2236_, v_toBind_2237_, v_____do__lift_2238_);
lean_dec_ref(v_____do__lift_2230_);
return v_res_2240_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__2(lean_object* v_____do__lift_2241_, lean_object* v_id_2242_, uint8_t v_allowEmpty_2243_, lean_object* v_toPure_2244_, lean_object* v_inst_2245_, lean_object* v_inst_2246_, lean_object* v_toBind_2247_, lean_object* v_getOpenDecls_2248_, lean_object* v_____do__lift_2249_){
_start:
{
lean_object* v___x_2250_; lean_object* v___f_2251_; lean_object* v___x_2252_; 
v___x_2250_ = lean_box(v_allowEmpty_2243_);
lean_inc(v_toBind_2247_);
v___f_2251_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_2251_, 0, v_____do__lift_2241_);
lean_closure_set(v___f_2251_, 1, v_____do__lift_2249_);
lean_closure_set(v___f_2251_, 2, v_id_2242_);
lean_closure_set(v___f_2251_, 3, v___x_2250_);
lean_closure_set(v___f_2251_, 4, v_toPure_2244_);
lean_closure_set(v___f_2251_, 5, v_inst_2245_);
lean_closure_set(v___f_2251_, 6, v_inst_2246_);
lean_closure_set(v___f_2251_, 7, v_toBind_2247_);
v___x_2252_ = lean_apply_4(v_toBind_2247_, lean_box(0), lean_box(0), v_getOpenDecls_2248_, v___f_2251_);
return v___x_2252_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__2___boxed(lean_object* v_____do__lift_2253_, lean_object* v_id_2254_, lean_object* v_allowEmpty_2255_, lean_object* v_toPure_2256_, lean_object* v_inst_2257_, lean_object* v_inst_2258_, lean_object* v_toBind_2259_, lean_object* v_getOpenDecls_2260_, lean_object* v_____do__lift_2261_){
_start:
{
uint8_t v_allowEmpty_boxed_2262_; lean_object* v_res_2263_; 
v_allowEmpty_boxed_2262_ = lean_unbox(v_allowEmpty_2255_);
v_res_2263_ = l_Lean_resolveNamespaceCore___redArg___lam__2(v_____do__lift_2253_, v_id_2254_, v_allowEmpty_boxed_2262_, v_toPure_2256_, v_inst_2257_, v_inst_2258_, v_toBind_2259_, v_getOpenDecls_2260_, v_____do__lift_2261_);
return v_res_2263_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__3(lean_object* v_inst_2264_, lean_object* v_id_2265_, uint8_t v_allowEmpty_2266_, lean_object* v_toPure_2267_, lean_object* v_inst_2268_, lean_object* v_inst_2269_, lean_object* v_toBind_2270_, lean_object* v_____do__lift_2271_){
_start:
{
lean_object* v_getCurrNamespace_2272_; lean_object* v_getOpenDecls_2273_; lean_object* v___x_2274_; lean_object* v___f_2275_; lean_object* v___x_2276_; 
v_getCurrNamespace_2272_ = lean_ctor_get(v_inst_2264_, 0);
lean_inc(v_getCurrNamespace_2272_);
v_getOpenDecls_2273_ = lean_ctor_get(v_inst_2264_, 1);
lean_inc(v_getOpenDecls_2273_);
lean_dec_ref(v_inst_2264_);
v___x_2274_ = lean_box(v_allowEmpty_2266_);
lean_inc(v_toBind_2270_);
v___f_2275_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__2___boxed), 9, 8);
lean_closure_set(v___f_2275_, 0, v_____do__lift_2271_);
lean_closure_set(v___f_2275_, 1, v_id_2265_);
lean_closure_set(v___f_2275_, 2, v___x_2274_);
lean_closure_set(v___f_2275_, 3, v_toPure_2267_);
lean_closure_set(v___f_2275_, 4, v_inst_2268_);
lean_closure_set(v___f_2275_, 5, v_inst_2269_);
lean_closure_set(v___f_2275_, 6, v_toBind_2270_);
lean_closure_set(v___f_2275_, 7, v_getOpenDecls_2273_);
v___x_2276_ = lean_apply_4(v_toBind_2270_, lean_box(0), lean_box(0), v_getCurrNamespace_2272_, v___f_2275_);
return v___x_2276_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__3___boxed(lean_object* v_inst_2277_, lean_object* v_id_2278_, lean_object* v_allowEmpty_2279_, lean_object* v_toPure_2280_, lean_object* v_inst_2281_, lean_object* v_inst_2282_, lean_object* v_toBind_2283_, lean_object* v_____do__lift_2284_){
_start:
{
uint8_t v_allowEmpty_boxed_2285_; lean_object* v_res_2286_; 
v_allowEmpty_boxed_2285_ = lean_unbox(v_allowEmpty_2279_);
v_res_2286_ = l_Lean_resolveNamespaceCore___redArg___lam__3(v_inst_2277_, v_id_2278_, v_allowEmpty_boxed_2285_, v_toPure_2280_, v_inst_2281_, v_inst_2282_, v_toBind_2283_, v_____do__lift_2284_);
return v_res_2286_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg(lean_object* v_inst_2287_, lean_object* v_inst_2288_, lean_object* v_inst_2289_, lean_object* v_inst_2290_, lean_object* v_id_2291_, uint8_t v_allowEmpty_2292_){
_start:
{
lean_object* v_toApplicative_2293_; lean_object* v_toBind_2294_; lean_object* v_getEnv_2295_; lean_object* v_toPure_2296_; lean_object* v___x_2297_; lean_object* v___f_2298_; lean_object* v___x_2299_; 
v_toApplicative_2293_ = lean_ctor_get(v_inst_2287_, 0);
v_toBind_2294_ = lean_ctor_get(v_inst_2287_, 1);
lean_inc_n(v_toBind_2294_, 2);
v_getEnv_2295_ = lean_ctor_get(v_inst_2289_, 0);
lean_inc(v_getEnv_2295_);
lean_dec_ref(v_inst_2289_);
v_toPure_2296_ = lean_ctor_get(v_toApplicative_2293_, 1);
lean_inc(v_toPure_2296_);
v___x_2297_ = lean_box(v_allowEmpty_2292_);
v___f_2298_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_2298_, 0, v_inst_2288_);
lean_closure_set(v___f_2298_, 1, v_id_2291_);
lean_closure_set(v___f_2298_, 2, v___x_2297_);
lean_closure_set(v___f_2298_, 3, v_toPure_2296_);
lean_closure_set(v___f_2298_, 4, v_inst_2287_);
lean_closure_set(v___f_2298_, 5, v_inst_2290_);
lean_closure_set(v___f_2298_, 6, v_toBind_2294_);
v___x_2299_ = lean_apply_4(v_toBind_2294_, lean_box(0), lean_box(0), v_getEnv_2295_, v___f_2298_);
return v___x_2299_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___boxed(lean_object* v_inst_2300_, lean_object* v_inst_2301_, lean_object* v_inst_2302_, lean_object* v_inst_2303_, lean_object* v_id_2304_, lean_object* v_allowEmpty_2305_){
_start:
{
uint8_t v_allowEmpty_boxed_2306_; lean_object* v_res_2307_; 
v_allowEmpty_boxed_2306_ = lean_unbox(v_allowEmpty_2305_);
v_res_2307_ = l_Lean_resolveNamespaceCore___redArg(v_inst_2300_, v_inst_2301_, v_inst_2302_, v_inst_2303_, v_id_2304_, v_allowEmpty_boxed_2306_);
return v_res_2307_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore(lean_object* v_m_2308_, lean_object* v_inst_2309_, lean_object* v_inst_2310_, lean_object* v_inst_2311_, lean_object* v_inst_2312_, lean_object* v_id_2313_, uint8_t v_allowEmpty_2314_){
_start:
{
lean_object* v___x_2315_; 
v___x_2315_ = l_Lean_resolveNamespaceCore___redArg(v_inst_2309_, v_inst_2310_, v_inst_2311_, v_inst_2312_, v_id_2313_, v_allowEmpty_2314_);
return v___x_2315_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___boxed(lean_object* v_m_2316_, lean_object* v_inst_2317_, lean_object* v_inst_2318_, lean_object* v_inst_2319_, lean_object* v_inst_2320_, lean_object* v_id_2321_, lean_object* v_allowEmpty_2322_){
_start:
{
uint8_t v_allowEmpty_boxed_2323_; lean_object* v_res_2324_; 
v_allowEmpty_boxed_2323_ = lean_unbox(v_allowEmpty_2322_);
v_res_2324_ = l_Lean_resolveNamespaceCore(v_m_2316_, v_inst_2317_, v_inst_2318_, v_inst_2319_, v_inst_2320_, v_id_2321_, v_allowEmpty_boxed_2323_);
return v_res_2324_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__0(lean_object* v_x_2325_){
_start:
{
if (lean_ptr_tag(v_x_2325_) == 0)
{
lean_object* v_ns_2326_; lean_object* v___x_2328_; uint8_t v_isShared_2329_; uint8_t v_isSharedCheck_2333_; 
v_ns_2326_ = lean_ctor_get(v_x_2325_, 0);
v_isSharedCheck_2333_ = !lean_is_exclusive(v_x_2325_);
if (v_isSharedCheck_2333_ == 0)
{
v___x_2328_ = v_x_2325_;
v_isShared_2329_ = v_isSharedCheck_2333_;
goto v_resetjp_2327_;
}
else
{
lean_inc(v_ns_2326_);
lean_dec(v_x_2325_);
v___x_2328_ = lean_box(0);
v_isShared_2329_ = v_isSharedCheck_2333_;
goto v_resetjp_2327_;
}
v_resetjp_2327_:
{
lean_object* v___x_2331_; 
if (v_isShared_2329_ == 0)
{
lean_ctor_set_tag(v___x_2328_, 1);
v___x_2331_ = v___x_2328_;
goto v_reusejp_2330_;
}
else
{
lean_object* v_reuseFailAlloc_2332_; 
v_reuseFailAlloc_2332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2332_, 0, v_ns_2326_);
v___x_2331_ = v_reuseFailAlloc_2332_;
goto v_reusejp_2330_;
}
v_reusejp_2330_:
{
return v___x_2331_;
}
}
}
else
{
lean_object* v___x_2334_; 
lean_dec_ref(v_x_2325_);
v___x_2334_ = lean_box(0);
return v___x_2334_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__1(lean_object* v_x_2335_, lean_object* v_withRef_2336_, lean_object* v___x_2337_, lean_object* v_oldRef_2338_){
_start:
{
lean_object* v_ref_2339_; lean_object* v___x_2340_; 
v_ref_2339_ = l_Lean_replaceRef(v_x_2335_, v_oldRef_2338_);
v___x_2340_ = lean_apply_3(v_withRef_2336_, lean_box(0), v_ref_2339_, v___x_2337_);
return v___x_2340_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__1___boxed(lean_object* v_x_2341_, lean_object* v_withRef_2342_, lean_object* v___x_2343_, lean_object* v_oldRef_2344_){
_start:
{
lean_object* v_res_2345_; 
v_res_2345_ = l_Lean_resolveNamespace___redArg___lam__1(v_x_2341_, v_withRef_2342_, v___x_2343_, v_oldRef_2344_);
lean_dec(v_oldRef_2344_);
lean_dec(v_x_2341_);
return v_res_2345_;
}
}
static lean_object* _init_l_Lean_resolveNamespace___redArg___closed__4(void){
_start:
{
lean_object* v___x_2352_; lean_object* v___x_2353_; 
v___x_2352_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__3));
v___x_2353_ = l_Lean_MessageData_ofFormat(v___x_2352_);
return v___x_2353_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg(lean_object* v_inst_2354_, lean_object* v_inst_2355_, lean_object* v_inst_2356_, lean_object* v_inst_2357_, lean_object* v_x_2358_){
_start:
{
if (lean_obj_tag(v_x_2358_) == 3)
{
lean_object* v_toApplicative_2359_; lean_object* v_toBind_2360_; lean_object* v_toPure_2361_; lean_object* v_toMonadRef_2362_; lean_object* v_val_2363_; lean_object* v_preresolved_2364_; lean_object* v___f_2365_; lean_object* v___x_2366_; lean_object* v_pre_2367_; uint8_t v___x_2368_; 
v_toApplicative_2359_ = lean_ctor_get(v_inst_2354_, 0);
v_toBind_2360_ = lean_ctor_get(v_inst_2354_, 1);
lean_inc(v_toBind_2360_);
v_toPure_2361_ = lean_ctor_get(v_toApplicative_2359_, 1);
v_toMonadRef_2362_ = lean_ctor_get(v_inst_2357_, 1);
v_val_2363_ = lean_ctor_get(v_x_2358_, 2);
v_preresolved_2364_ = lean_ctor_get(v_x_2358_, 3);
v___f_2365_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__0));
v___x_2366_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__1));
lean_inc(v_preresolved_2364_);
v_pre_2367_ = l_List_filterMapTR_go___redArg(v___f_2365_, v_preresolved_2364_, v___x_2366_);
v___x_2368_ = l_List_isEmpty___redArg(v_pre_2367_);
if (v___x_2368_ == 0)
{
lean_object* v___x_2369_; 
lean_inc(v_toPure_2361_);
lean_dec(v_toBind_2360_);
lean_dec_ref_known(v_x_2358_, 4);
lean_dec_ref(v_inst_2357_);
lean_dec_ref(v_inst_2356_);
lean_dec_ref(v_inst_2355_);
lean_dec_ref(v_inst_2354_);
v___x_2369_ = lean_apply_2(v_toPure_2361_, lean_box(0), v_pre_2367_);
return v___x_2369_;
}
else
{
lean_object* v_getRef_2370_; lean_object* v_withRef_2371_; uint8_t v___x_2372_; lean_object* v___x_2373_; lean_object* v___f_2374_; lean_object* v___x_2375_; 
lean_dec(v_pre_2367_);
v_getRef_2370_ = lean_ctor_get(v_toMonadRef_2362_, 0);
lean_inc(v_getRef_2370_);
v_withRef_2371_ = lean_ctor_get(v_toMonadRef_2362_, 1);
lean_inc(v_withRef_2371_);
v___x_2372_ = 0;
lean_inc(v_val_2363_);
v___x_2373_ = l_Lean_resolveNamespaceCore___redArg(v_inst_2354_, v_inst_2355_, v_inst_2356_, v_inst_2357_, v_val_2363_, v___x_2372_);
v___f_2374_ = lean_alloc_closure((void*)(l_Lean_resolveNamespace___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2374_, 0, v_x_2358_);
lean_closure_set(v___f_2374_, 1, v_withRef_2371_);
lean_closure_set(v___f_2374_, 2, v___x_2373_);
v___x_2375_ = lean_apply_4(v_toBind_2360_, lean_box(0), lean_box(0), v_getRef_2370_, v___f_2374_);
return v___x_2375_;
}
}
else
{
lean_object* v___x_2376_; lean_object* v___x_2377_; 
lean_dec_ref(v_inst_2356_);
lean_dec_ref(v_inst_2355_);
v___x_2376_ = lean_obj_once(&l_Lean_resolveNamespace___redArg___closed__4, &l_Lean_resolveNamespace___redArg___closed__4_once, _init_l_Lean_resolveNamespace___redArg___closed__4);
v___x_2377_ = l_Lean_throwErrorAt___redArg(v_inst_2354_, v_inst_2357_, v_x_2358_, v___x_2376_);
return v___x_2377_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace(lean_object* v_m_2378_, lean_object* v_inst_2379_, lean_object* v_inst_2380_, lean_object* v_inst_2381_, lean_object* v_inst_2382_, lean_object* v_x_2383_){
_start:
{
lean_object* v___x_2384_; 
v___x_2384_ = l_Lean_resolveNamespace___redArg(v_inst_2379_, v_inst_2380_, v_inst_2381_, v_inst_2382_, v_x_2383_);
return v___x_2384_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0(lean_object* v_id_2387_, lean_object* v___f_2388_, lean_object* v_inst_2389_, lean_object* v_inst_2390_, lean_object* v_toPure_2391_, lean_object* v_____do__lift_2392_){
_start:
{
if (lean_obj_tag(v_____do__lift_2392_) == 1)
{
lean_object* v_tail_2408_; 
v_tail_2408_ = lean_ctor_get(v_____do__lift_2392_, 1);
if (lean_obj_tag(v_tail_2408_) == 0)
{
lean_object* v_head_2409_; lean_object* v___x_2410_; 
lean_dec_ref(v_inst_2390_);
lean_dec_ref(v_inst_2389_);
lean_dec_ref(v___f_2388_);
v_head_2409_ = lean_ctor_get(v_____do__lift_2392_, 0);
lean_inc(v_head_2409_);
lean_dec_ref_known(v_____do__lift_2392_, 2);
v___x_2410_ = lean_apply_2(v_toPure_2391_, lean_box(0), v_head_2409_);
return v___x_2410_;
}
else
{
lean_dec(v_toPure_2391_);
goto v___jp_2393_;
}
}
else
{
lean_dec(v_toPure_2391_);
goto v___jp_2393_;
}
v___jp_2393_:
{
lean_object* v___x_2394_; lean_object* v___x_2395_; uint8_t v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; 
v___x_2394_ = ((lean_object*)(l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__0));
v___x_2395_ = l_Lean_TSyntax_getId(v_id_2387_);
v___x_2396_ = 1;
v___x_2397_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2395_, v___x_2396_);
v___x_2398_ = lean_string_append(v___x_2394_, v___x_2397_);
lean_dec_ref(v___x_2397_);
v___x_2399_ = ((lean_object*)(l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__1));
v___x_2400_ = lean_string_append(v___x_2398_, v___x_2399_);
v___x_2401_ = l_List_toString___redArg(v___f_2388_, v_____do__lift_2392_);
v___x_2402_ = lean_string_append(v___x_2400_, v___x_2401_);
lean_dec_ref(v___x_2401_);
v___x_2403_ = ((lean_object*)(l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1));
v___x_2404_ = lean_string_append(v___x_2402_, v___x_2403_);
v___x_2405_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2405_, 0, v___x_2404_);
v___x_2406_ = l_Lean_MessageData_ofFormat(v___x_2405_);
v___x_2407_ = l_Lean_throwError___redArg(v_inst_2389_, v_inst_2390_, v___x_2406_);
return v___x_2407_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0___boxed(lean_object* v_id_2411_, lean_object* v___f_2412_, lean_object* v_inst_2413_, lean_object* v_inst_2414_, lean_object* v_toPure_2415_, lean_object* v_____do__lift_2416_){
_start:
{
lean_object* v_res_2417_; 
v_res_2417_ = l_Lean_resolveUniqueNamespace___redArg___lam__0(v_id_2411_, v___f_2412_, v_inst_2413_, v_inst_2414_, v_toPure_2415_, v_____do__lift_2416_);
lean_dec(v_id_2411_);
return v_res_2417_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg(lean_object* v_inst_2419_, lean_object* v_inst_2420_, lean_object* v_inst_2421_, lean_object* v_inst_2422_, lean_object* v_id_2423_){
_start:
{
lean_object* v_toApplicative_2424_; lean_object* v_toBind_2425_; lean_object* v_toPure_2426_; lean_object* v___f_2427_; lean_object* v___x_2428_; lean_object* v___f_2429_; lean_object* v___x_2430_; 
v_toApplicative_2424_ = lean_ctor_get(v_inst_2419_, 0);
v_toBind_2425_ = lean_ctor_get(v_inst_2419_, 1);
lean_inc(v_toBind_2425_);
v_toPure_2426_ = lean_ctor_get(v_toApplicative_2424_, 1);
lean_inc(v_toPure_2426_);
v___f_2427_ = ((lean_object*)(l_Lean_resolveUniqueNamespace___redArg___closed__0));
lean_inc(v_id_2423_);
lean_inc_ref(v_inst_2422_);
lean_inc_ref(v_inst_2419_);
v___x_2428_ = l_Lean_resolveNamespace___redArg(v_inst_2419_, v_inst_2420_, v_inst_2421_, v_inst_2422_, v_id_2423_);
v___f_2429_ = lean_alloc_closure((void*)(l_Lean_resolveUniqueNamespace___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2429_, 0, v_id_2423_);
lean_closure_set(v___f_2429_, 1, v___f_2427_);
lean_closure_set(v___f_2429_, 2, v_inst_2419_);
lean_closure_set(v___f_2429_, 3, v_inst_2422_);
lean_closure_set(v___f_2429_, 4, v_toPure_2426_);
v___x_2430_ = lean_apply_4(v_toBind_2425_, lean_box(0), lean_box(0), v___x_2428_, v___f_2429_);
return v___x_2430_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace(lean_object* v_m_2431_, lean_object* v_inst_2432_, lean_object* v_inst_2433_, lean_object* v_inst_2434_, lean_object* v_inst_2435_, lean_object* v_id_2436_){
_start:
{
lean_object* v___x_2437_; 
v___x_2437_ = l_Lean_resolveUniqueNamespace___redArg(v_inst_2432_, v_inst_2433_, v_inst_2434_, v_inst_2435_, v_id_2436_);
return v___x_2437_;
}
}
LEAN_EXPORT uint8_t l_Lean_filterFieldList___redArg___lam__0(lean_object* v_x_2438_){
_start:
{
lean_object* v_snd_2439_; uint8_t v___x_2440_; 
v_snd_2439_ = lean_ctor_get(v_x_2438_, 1);
v___x_2440_ = l_List_isEmpty___redArg(v_snd_2439_);
return v___x_2440_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__0___boxed(lean_object* v_x_2441_){
_start:
{
uint8_t v_res_2442_; lean_object* v_r_2443_; 
v_res_2442_ = l_Lean_filterFieldList___redArg___lam__0(v_x_2441_);
lean_dec_ref(v_x_2441_);
v_r_2443_ = lean_box(v_res_2442_);
return v_r_2443_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__1(lean_object* v_x_2444_){
_start:
{
lean_object* v_fst_2445_; 
v_fst_2445_ = lean_ctor_get(v_x_2444_, 0);
lean_inc(v_fst_2445_);
return v_fst_2445_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__1___boxed(lean_object* v_x_2446_){
_start:
{
lean_object* v_res_2447_; 
v_res_2447_ = l_Lean_filterFieldList___redArg___lam__1(v_x_2446_);
lean_dec_ref(v_x_2446_);
return v_res_2447_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__2(lean_object* v___f_2448_, lean_object* v_cs_2449_, lean_object* v_toPure_2450_, lean_object* v_____r_2451_){
_start:
{
lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; 
v___x_2452_ = lean_box(0);
v___x_2453_ = l_List_mapTR_loop___redArg(v___f_2448_, v_cs_2449_, v___x_2452_);
v___x_2454_ = lean_apply_2(v_toPure_2450_, lean_box(0), v___x_2453_);
return v___x_2454_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__3(lean_object* v___f_2455_, lean_object* v_____r_2456_){
_start:
{
lean_object* v___x_2457_; 
v___x_2457_ = lean_apply_1(v___f_2455_, v_____r_2456_);
return v___x_2457_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__4(lean_object* v_inst_2458_, lean_object* v_inst_2459_, lean_object* v_inst_2460_, lean_object* v_n_2461_, lean_object* v_toBind_2462_, lean_object* v___f_2463_, lean_object* v_____do__lift_2464_){
_start:
{
lean_object* v___x_2465_; lean_object* v___x_2466_; 
v___x_2465_ = l_Lean_throwUnknownConstantAt___redArg(v_inst_2458_, v_inst_2459_, v_inst_2460_, v_____do__lift_2464_, v_n_2461_);
v___x_2466_ = lean_apply_4(v_toBind_2462_, lean_box(0), lean_box(0), v___x_2465_, v___f_2463_);
return v___x_2466_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg(lean_object* v_inst_2469_, lean_object* v_inst_2470_, lean_object* v_inst_2471_, lean_object* v_n_2472_, lean_object* v_cs_2473_){
_start:
{
lean_object* v_toApplicative_2474_; lean_object* v_toBind_2475_; lean_object* v_toPure_2476_; lean_object* v_toMonadRef_2477_; lean_object* v___f_2478_; lean_object* v___f_2479_; lean_object* v___x_2480_; lean_object* v_cs_2481_; lean_object* v___f_2482_; uint8_t v___x_2483_; 
v_toApplicative_2474_ = lean_ctor_get(v_inst_2469_, 0);
v_toBind_2475_ = lean_ctor_get(v_inst_2469_, 1);
lean_inc(v_toBind_2475_);
v_toPure_2476_ = lean_ctor_get(v_toApplicative_2474_, 1);
v_toMonadRef_2477_ = lean_ctor_get(v_inst_2471_, 1);
v___f_2478_ = ((lean_object*)(l_Lean_filterFieldList___redArg___closed__0));
v___f_2479_ = ((lean_object*)(l_Lean_filterFieldList___redArg___closed__1));
v___x_2480_ = lean_box(0);
v_cs_2481_ = l_List_filterTR_loop___redArg(v___f_2478_, v_cs_2473_, v___x_2480_);
lean_inc(v_toPure_2476_);
lean_inc(v_cs_2481_);
v___f_2482_ = lean_alloc_closure((void*)(l_Lean_filterFieldList___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2482_, 0, v___f_2479_);
lean_closure_set(v___f_2482_, 1, v_cs_2481_);
lean_closure_set(v___f_2482_, 2, v_toPure_2476_);
v___x_2483_ = l_List_isEmpty___redArg(v_cs_2481_);
if (v___x_2483_ == 0)
{
lean_object* v___x_2484_; lean_object* v___x_2485_; 
lean_inc(v_toPure_2476_);
lean_dec_ref(v___f_2482_);
lean_dec(v_toBind_2475_);
lean_dec(v_n_2472_);
lean_dec_ref(v_inst_2471_);
lean_dec_ref(v_inst_2470_);
lean_dec_ref(v_inst_2469_);
v___x_2484_ = lean_box(0);
v___x_2485_ = l_Lean_filterFieldList___redArg___lam__2(v___f_2479_, v_cs_2481_, v_toPure_2476_, v___x_2484_);
return v___x_2485_;
}
else
{
lean_object* v_getRef_2486_; lean_object* v___f_2487_; lean_object* v___f_2488_; lean_object* v___x_2489_; 
lean_dec(v_cs_2481_);
v_getRef_2486_ = lean_ctor_get(v_toMonadRef_2477_, 0);
lean_inc(v_getRef_2486_);
v___f_2487_ = lean_alloc_closure((void*)(l_Lean_filterFieldList___redArg___lam__3), 2, 1);
lean_closure_set(v___f_2487_, 0, v___f_2482_);
lean_inc(v_toBind_2475_);
v___f_2488_ = lean_alloc_closure((void*)(l_Lean_filterFieldList___redArg___lam__4), 7, 6);
lean_closure_set(v___f_2488_, 0, v_inst_2469_);
lean_closure_set(v___f_2488_, 1, v_inst_2470_);
lean_closure_set(v___f_2488_, 2, v_inst_2471_);
lean_closure_set(v___f_2488_, 3, v_n_2472_);
lean_closure_set(v___f_2488_, 4, v_toBind_2475_);
lean_closure_set(v___f_2488_, 5, v___f_2487_);
v___x_2489_ = lean_apply_4(v_toBind_2475_, lean_box(0), lean_box(0), v_getRef_2486_, v___f_2488_);
return v___x_2489_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList(lean_object* v_m_2490_, lean_object* v_inst_2491_, lean_object* v_inst_2492_, lean_object* v_inst_2493_, lean_object* v_n_2494_, lean_object* v_cs_2495_){
_start:
{
lean_object* v___x_2496_; 
v___x_2496_ = l_Lean_filterFieldList___redArg(v_inst_2491_, v_inst_2492_, v_inst_2493_, v_n_2494_, v_cs_2495_);
return v___x_2496_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg___lam__0(lean_object* v_inst_2497_, lean_object* v_inst_2498_, lean_object* v_inst_2499_, lean_object* v_n_2500_, lean_object* v_cs_2501_){
_start:
{
lean_object* v___x_2502_; 
v___x_2502_ = l_Lean_filterFieldList___redArg(v_inst_2497_, v_inst_2498_, v_inst_2499_, v_n_2500_, v_cs_2501_);
return v___x_2502_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(lean_object* v_inst_2503_, lean_object* v_inst_2504_, lean_object* v_inst_2505_, lean_object* v_inst_2506_, lean_object* v_inst_2507_, lean_object* v_inst_2508_, lean_object* v_inst_2509_, lean_object* v_n_2510_){
_start:
{
lean_object* v_toBind_2511_; lean_object* v___f_2512_; uint8_t v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; 
v_toBind_2511_ = lean_ctor_get(v_inst_2503_, 1);
lean_inc(v_toBind_2511_);
lean_inc(v_n_2510_);
lean_inc_ref(v_inst_2505_);
lean_inc_ref(v_inst_2503_);
v___f_2512_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg___lam__0), 5, 4);
lean_closure_set(v___f_2512_, 0, v_inst_2503_);
lean_closure_set(v___f_2512_, 1, v_inst_2505_);
lean_closure_set(v___f_2512_, 2, v_inst_2509_);
lean_closure_set(v___f_2512_, 3, v_n_2510_);
v___x_2513_ = 1;
v___x_2514_ = l_Lean_resolveGlobalName___redArg(v_inst_2503_, v_inst_2504_, v_inst_2505_, v_inst_2506_, v_inst_2507_, v_inst_2508_, v_n_2510_, v___x_2513_);
v___x_2515_ = lean_apply_4(v_toBind_2511_, lean_box(0), lean_box(0), v___x_2514_, v___f_2512_);
return v___x_2515_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore(lean_object* v_m_2516_, lean_object* v_inst_2517_, lean_object* v_inst_2518_, lean_object* v_inst_2519_, lean_object* v_inst_2520_, lean_object* v_inst_2521_, lean_object* v_inst_2522_, lean_object* v_inst_2523_, lean_object* v_n_2524_){
_start:
{
lean_object* v___x_2525_; 
v___x_2525_ = l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(v_inst_2517_, v_inst_2518_, v_inst_2519_, v_inst_2520_, v_inst_2521_, v_inst_2522_, v_inst_2523_, v_n_2524_);
return v___x_2525_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___redArg___lam__0(lean_object* v_declName_2526_){
_start:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; 
v___x_2527_ = lean_box(0);
v___x_2528_ = l_Lean_mkConst(v_declName_2526_, v___x_2527_);
return v___x_2528_;
}
}
static lean_object* _init_l_Lean_ensureNoOverload___redArg___closed__2(void){
_start:
{
lean_object* v___x_2531_; lean_object* v___x_2532_; 
v___x_2531_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__1));
v___x_2532_ = l_Lean_stringToMessageData(v___x_2531_);
return v___x_2532_;
}
}
static lean_object* _init_l_Lean_ensureNoOverload___redArg___closed__4(void){
_start:
{
lean_object* v___x_2534_; lean_object* v___x_2535_; 
v___x_2534_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__3));
v___x_2535_ = l_Lean_stringToMessageData(v___x_2534_);
return v___x_2535_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___redArg(lean_object* v_inst_2537_, lean_object* v_inst_2538_, lean_object* v_n_2539_, lean_object* v_cs_2540_){
_start:
{
lean_object* v_toApplicative_2541_; lean_object* v_toPure_2542_; lean_object* v___f_2543_; 
v_toApplicative_2541_ = lean_ctor_get(v_inst_2537_, 0);
v_toPure_2542_ = lean_ctor_get(v_toApplicative_2541_, 1);
v___f_2543_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__0));
if (lean_obj_tag(v_cs_2540_) == 1)
{
lean_object* v_tail_2557_; 
v_tail_2557_ = lean_ctor_get(v_cs_2540_, 1);
if (lean_obj_tag(v_tail_2557_) == 0)
{
lean_object* v_head_2558_; lean_object* v___x_2559_; 
lean_inc(v_toPure_2542_);
lean_dec(v_n_2539_);
lean_dec_ref(v_inst_2538_);
lean_dec_ref(v_inst_2537_);
v_head_2558_ = lean_ctor_get(v_cs_2540_, 0);
lean_inc(v_head_2558_);
lean_dec_ref_known(v_cs_2540_, 2);
v___x_2559_ = lean_apply_2(v_toPure_2542_, lean_box(0), v_head_2558_);
return v___x_2559_;
}
else
{
goto v___jp_2544_;
}
}
else
{
goto v___jp_2544_;
}
v___jp_2544_:
{
lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2545_ = lean_obj_once(&l_Lean_ensureNoOverload___redArg___closed__2, &l_Lean_ensureNoOverload___redArg___closed__2_once, _init_l_Lean_ensureNoOverload___redArg___closed__2);
v___x_2546_ = l_Lean_MessageData_ofName(v_n_2539_);
v___x_2547_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2547_, 0, v___x_2545_);
lean_ctor_set(v___x_2547_, 1, v___x_2546_);
v___x_2548_ = lean_obj_once(&l_Lean_ensureNoOverload___redArg___closed__4, &l_Lean_ensureNoOverload___redArg___closed__4_once, _init_l_Lean_ensureNoOverload___redArg___closed__4);
v___x_2549_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2549_, 0, v___x_2547_);
lean_ctor_set(v___x_2549_, 1, v___x_2548_);
v___x_2550_ = lean_box(0);
v___x_2551_ = l_List_mapTR_loop___redArg(v___f_2543_, v_cs_2540_, v___x_2550_);
v___x_2552_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__5));
v___x_2553_ = l_List_mapTR_loop___redArg(v___x_2552_, v___x_2551_, v___x_2550_);
v___x_2554_ = l_Lean_MessageData_ofList(v___x_2553_);
v___x_2555_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2555_, 0, v___x_2549_);
lean_ctor_set(v___x_2555_, 1, v___x_2554_);
v___x_2556_ = l_Lean_throwError___redArg(v_inst_2537_, v_inst_2538_, v___x_2555_);
return v___x_2556_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload(lean_object* v_m_2560_, lean_object* v_inst_2561_, lean_object* v_inst_2562_, lean_object* v_n_2563_, lean_object* v_cs_2564_){
_start:
{
lean_object* v___x_2565_; 
v___x_2565_ = l_Lean_ensureNoOverload___redArg(v_inst_2561_, v_inst_2562_, v_n_2563_, v_cs_2564_);
return v___x_2565_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore___redArg___lam__0(lean_object* v_inst_2566_, lean_object* v_inst_2567_, lean_object* v_n_2568_, lean_object* v_____do__lift_2569_){
_start:
{
lean_object* v___x_2570_; 
v___x_2570_ = l_Lean_ensureNoOverload___redArg(v_inst_2566_, v_inst_2567_, v_n_2568_, v_____do__lift_2569_);
return v___x_2570_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore___redArg(lean_object* v_inst_2571_, lean_object* v_inst_2572_, lean_object* v_inst_2573_, lean_object* v_inst_2574_, lean_object* v_inst_2575_, lean_object* v_inst_2576_, lean_object* v_inst_2577_, lean_object* v_n_2578_){
_start:
{
lean_object* v_toBind_2579_; lean_object* v___f_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; 
v_toBind_2579_ = lean_ctor_get(v_inst_2571_, 1);
lean_inc(v_toBind_2579_);
lean_inc(v_n_2578_);
lean_inc_ref(v_inst_2577_);
lean_inc_ref(v_inst_2571_);
v___f_2580_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalConstNoOverloadCore___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2580_, 0, v_inst_2571_);
lean_closure_set(v___f_2580_, 1, v_inst_2577_);
lean_closure_set(v___f_2580_, 2, v_n_2578_);
v___x_2581_ = l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(v_inst_2571_, v_inst_2572_, v_inst_2573_, v_inst_2574_, v_inst_2575_, v_inst_2576_, v_inst_2577_, v_n_2578_);
v___x_2582_ = lean_apply_4(v_toBind_2579_, lean_box(0), lean_box(0), v___x_2581_, v___f_2580_);
return v___x_2582_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore(lean_object* v_m_2583_, lean_object* v_inst_2584_, lean_object* v_inst_2585_, lean_object* v_inst_2586_, lean_object* v_inst_2587_, lean_object* v_inst_2588_, lean_object* v_inst_2589_, lean_object* v_inst_2590_, lean_object* v_n_2591_){
_start:
{
lean_object* v___x_2592_; 
v___x_2592_ = l_Lean_resolveGlobalConstNoOverloadCore___redArg(v_inst_2584_, v_inst_2585_, v_inst_2586_, v_inst_2587_, v_inst_2588_, v_inst_2589_, v_inst_2590_, v_n_2591_);
return v___x_2592_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__0(lean_object* v_x_2593_){
_start:
{
if (lean_ptr_tag(v_x_2593_) == 1)
{
lean_object* v_fields_2594_; 
v_fields_2594_ = lean_ctor_get(v_x_2593_, 1);
if (lean_obj_tag(v_fields_2594_) == 0)
{
lean_object* v_n_2595_; lean_object* v___x_2596_; 
v_n_2595_ = lean_ctor_get(v_x_2593_, 0);
lean_inc(v_n_2595_);
v___x_2596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2596_, 0, v_n_2595_);
return v___x_2596_;
}
else
{
lean_object* v___x_2597_; 
v___x_2597_ = lean_box(0);
return v___x_2597_;
}
}
else
{
lean_object* v___x_2598_; 
v___x_2598_ = lean_box(0);
return v___x_2598_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__0___boxed(lean_object* v_x_2599_){
_start:
{
lean_object* v_res_2600_; 
v_res_2600_ = l_Lean_preprocessSyntaxAndResolve___redArg___lam__0(v_x_2599_);
lean_dec_ref(v_x_2599_);
return v_res_2600_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__1(lean_object* v_stx_2601_, lean_object* v_withRef_2602_, lean_object* v___x_2603_, lean_object* v_oldRef_2604_){
_start:
{
lean_object* v_ref_2605_; lean_object* v___x_2606_; 
v_ref_2605_ = l_Lean_replaceRef(v_stx_2601_, v_oldRef_2604_);
v___x_2606_ = lean_apply_3(v_withRef_2602_, lean_box(0), v_ref_2605_, v___x_2603_);
return v___x_2606_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__1___boxed(lean_object* v_stx_2607_, lean_object* v_withRef_2608_, lean_object* v___x_2609_, lean_object* v_oldRef_2610_){
_start:
{
lean_object* v_res_2611_; 
v_res_2611_ = l_Lean_preprocessSyntaxAndResolve___redArg___lam__1(v_stx_2607_, v_withRef_2608_, v___x_2609_, v_oldRef_2610_);
lean_dec(v_oldRef_2610_);
lean_dec(v_stx_2607_);
return v_res_2611_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg(lean_object* v_inst_2613_, lean_object* v_inst_2614_, lean_object* v_stx_2615_, lean_object* v_k_2616_){
_start:
{
if (lean_obj_tag(v_stx_2615_) == 3)
{
lean_object* v_toApplicative_2617_; lean_object* v_toBind_2618_; lean_object* v_toPure_2619_; lean_object* v_toMonadRef_2620_; lean_object* v_val_2621_; lean_object* v_preresolved_2622_; lean_object* v___f_2623_; lean_object* v___x_2624_; lean_object* v_pre_2625_; uint8_t v___x_2626_; 
v_toApplicative_2617_ = lean_ctor_get(v_inst_2613_, 0);
lean_inc_ref(v_toApplicative_2617_);
v_toBind_2618_ = lean_ctor_get(v_inst_2613_, 1);
lean_inc(v_toBind_2618_);
lean_dec_ref(v_inst_2613_);
v_toPure_2619_ = lean_ctor_get(v_toApplicative_2617_, 1);
lean_inc(v_toPure_2619_);
lean_dec_ref(v_toApplicative_2617_);
v_toMonadRef_2620_ = lean_ctor_get(v_inst_2614_, 1);
lean_inc_ref(v_toMonadRef_2620_);
lean_dec_ref(v_inst_2614_);
v_val_2621_ = lean_ctor_get(v_stx_2615_, 2);
v_preresolved_2622_ = lean_ctor_get(v_stx_2615_, 3);
v___f_2623_ = ((lean_object*)(l_Lean_preprocessSyntaxAndResolve___redArg___closed__0));
v___x_2624_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__1));
lean_inc(v_preresolved_2622_);
v_pre_2625_ = l_List_filterMapTR_go___redArg(v___f_2623_, v_preresolved_2622_, v___x_2624_);
v___x_2626_ = l_List_isEmpty___redArg(v_pre_2625_);
if (v___x_2626_ == 0)
{
lean_object* v___x_2627_; 
lean_dec_ref(v_toMonadRef_2620_);
lean_dec(v_toBind_2618_);
lean_dec_ref_known(v_stx_2615_, 4);
lean_dec(v_k_2616_);
v___x_2627_ = lean_apply_2(v_toPure_2619_, lean_box(0), v_pre_2625_);
return v___x_2627_;
}
else
{
lean_object* v_getRef_2628_; lean_object* v_withRef_2629_; lean_object* v___x_2630_; lean_object* v___f_2631_; lean_object* v___x_2632_; 
lean_dec(v_pre_2625_);
lean_dec(v_toPure_2619_);
v_getRef_2628_ = lean_ctor_get(v_toMonadRef_2620_, 0);
lean_inc(v_getRef_2628_);
v_withRef_2629_ = lean_ctor_get(v_toMonadRef_2620_, 1);
lean_inc(v_withRef_2629_);
lean_dec_ref(v_toMonadRef_2620_);
lean_inc(v_val_2621_);
v___x_2630_ = lean_apply_1(v_k_2616_, v_val_2621_);
v___f_2631_ = lean_alloc_closure((void*)(l_Lean_preprocessSyntaxAndResolve___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2631_, 0, v_stx_2615_);
lean_closure_set(v___f_2631_, 1, v_withRef_2629_);
lean_closure_set(v___f_2631_, 2, v___x_2630_);
v___x_2632_ = lean_apply_4(v_toBind_2618_, lean_box(0), lean_box(0), v_getRef_2628_, v___f_2631_);
return v___x_2632_;
}
}
else
{
lean_object* v___x_2633_; lean_object* v___x_2634_; 
lean_dec(v_k_2616_);
v___x_2633_ = lean_obj_once(&l_Lean_resolveNamespace___redArg___closed__4, &l_Lean_resolveNamespace___redArg___closed__4_once, _init_l_Lean_resolveNamespace___redArg___closed__4);
v___x_2634_ = l_Lean_throwErrorAt___redArg(v_inst_2613_, v_inst_2614_, v_stx_2615_, v___x_2633_);
return v___x_2634_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve(lean_object* v_m_2635_, lean_object* v_inst_2636_, lean_object* v_inst_2637_, lean_object* v_stx_2638_, lean_object* v_k_2639_){
_start:
{
lean_object* v___x_2640_; 
v___x_2640_ = l_Lean_preprocessSyntaxAndResolve___redArg(v_inst_2636_, v_inst_2637_, v_stx_2638_, v_k_2639_);
return v___x_2640_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst___redArg(lean_object* v_inst_2641_, lean_object* v_inst_2642_, lean_object* v_inst_2643_, lean_object* v_inst_2644_, lean_object* v_inst_2645_, lean_object* v_inst_2646_, lean_object* v_inst_2647_, lean_object* v_stx_2648_){
_start:
{
lean_object* v___x_2649_; lean_object* v___x_2650_; 
lean_inc_ref(v_inst_2647_);
lean_inc_ref(v_inst_2641_);
v___x_2649_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore), 9, 8);
lean_closure_set(v___x_2649_, 0, lean_box(0));
lean_closure_set(v___x_2649_, 1, v_inst_2641_);
lean_closure_set(v___x_2649_, 2, v_inst_2642_);
lean_closure_set(v___x_2649_, 3, v_inst_2643_);
lean_closure_set(v___x_2649_, 4, v_inst_2644_);
lean_closure_set(v___x_2649_, 5, v_inst_2645_);
lean_closure_set(v___x_2649_, 6, v_inst_2646_);
lean_closure_set(v___x_2649_, 7, v_inst_2647_);
v___x_2650_ = l_Lean_preprocessSyntaxAndResolve___redArg(v_inst_2641_, v_inst_2647_, v_stx_2648_, v___x_2649_);
return v___x_2650_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst(lean_object* v_m_2651_, lean_object* v_inst_2652_, lean_object* v_inst_2653_, lean_object* v_inst_2654_, lean_object* v_inst_2655_, lean_object* v_inst_2656_, lean_object* v_inst_2657_, lean_object* v_inst_2658_, lean_object* v_stx_2659_){
_start:
{
lean_object* v___x_2660_; 
v___x_2660_ = l_Lean_resolveGlobalConst___redArg(v_inst_2652_, v_inst_2653_, v_inst_2654_, v_inst_2655_, v_inst_2656_, v_inst_2657_, v_inst_2658_, v_stx_2659_);
return v___x_2660_;
}
}
static lean_object* _init_l_Lean_ensureNonAmbiguous___redArg___closed__1(void){
_start:
{
lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; 
v___x_2662_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2));
v___x_2663_ = lean_unsigned_to_nat(11u);
v___x_2664_ = lean_unsigned_to_nat(457u);
v___x_2665_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__0));
v___x_2666_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0));
v___x_2667_ = l_mkPanicMessageWithDecl(v___x_2666_, v___x_2665_, v___x_2664_, v___x_2663_, v___x_2662_);
return v___x_2667_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous___redArg(lean_object* v_inst_2671_, lean_object* v_inst_2672_, lean_object* v_id_2673_, lean_object* v_cs_2674_){
_start:
{
if (!lean_is_scalar(v_cs_2674_))
{
lean_object* v_tail_2679_; 
v_tail_2679_ = lean_ctor_get(v_cs_2674_, 1);
if (lean_obj_tag(v_tail_2679_) == 0)
{
lean_object* v_toApplicative_2680_; lean_object* v_toPure_2681_; lean_object* v_head_2682_; lean_object* v___x_2683_; 
v_toApplicative_2680_ = lean_ctor_get(v_inst_2671_, 0);
lean_inc_ref(v_toApplicative_2680_);
lean_dec(v_id_2673_);
lean_dec_ref(v_inst_2672_);
lean_dec_ref(v_inst_2671_);
v_toPure_2681_ = lean_ctor_get(v_toApplicative_2680_, 1);
lean_inc(v_toPure_2681_);
lean_dec_ref(v_toApplicative_2680_);
v_head_2682_ = lean_ctor_get(v_cs_2674_, 0);
lean_inc(v_head_2682_);
lean_dec_ref_known(v_cs_2674_, 2);
v___x_2683_ = lean_apply_2(v_toPure_2681_, lean_box(0), v_head_2682_);
return v___x_2683_;
}
else
{
lean_object* v___f_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; uint8_t v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; 
v___f_2684_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__0));
v___x_2685_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__2));
v___x_2686_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__3));
v___x_2687_ = lean_box(0);
v___x_2688_ = 0;
lean_inc(v_id_2673_);
v___x_2689_ = l_Lean_Syntax_formatStx(v_id_2673_, v___x_2687_, v___x_2688_);
v___x_2690_ = l_Std_Format_defWidth;
v___x_2691_ = lean_unsigned_to_nat(0u);
v___x_2692_ = l_Std_Format_pretty(v___x_2689_, v___x_2690_, v___x_2691_, v___x_2691_);
v___x_2693_ = lean_string_append(v___x_2686_, v___x_2692_);
lean_dec_ref(v___x_2692_);
v___x_2694_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__4));
v___x_2695_ = lean_string_append(v___x_2693_, v___x_2694_);
v___x_2696_ = lean_box(0);
v___x_2697_ = l_List_mapTR_loop___redArg(v___f_2684_, v_cs_2674_, v___x_2696_);
v___x_2698_ = l_List_toString___redArg(v___x_2685_, v___x_2697_);
v___x_2699_ = lean_string_append(v___x_2695_, v___x_2698_);
lean_dec_ref(v___x_2698_);
v___x_2700_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2700_, 0, v___x_2699_);
v___x_2701_ = l_Lean_MessageData_ofFormat(v___x_2700_);
v___x_2702_ = l_Lean_throwErrorAt___redArg(v_inst_2671_, v_inst_2672_, v_id_2673_, v___x_2701_);
return v___x_2702_;
}
}
else
{
lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; 
lean_dec(v_id_2673_);
lean_dec_ref(v_inst_2672_);
v___x_2675_ = lean_box(0);
v___x_2676_ = l_instInhabitedOfMonad___redArg(v_inst_2671_, v___x_2675_);
v___x_2677_ = lean_obj_once(&l_Lean_ensureNonAmbiguous___redArg___closed__1, &l_Lean_ensureNonAmbiguous___redArg___closed__1_once, _init_l_Lean_ensureNonAmbiguous___redArg___closed__1);
v___x_2678_ = l_panic___redArg(v___x_2676_, v___x_2677_);
lean_dec(v___x_2676_);
return v___x_2678_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous(lean_object* v_m_2703_, lean_object* v_inst_2704_, lean_object* v_inst_2705_, lean_object* v_id_2706_, lean_object* v_cs_2707_){
_start:
{
lean_object* v___x_2708_; 
v___x_2708_ = l_Lean_ensureNonAmbiguous___redArg(v_inst_2704_, v_inst_2705_, v_id_2706_, v_cs_2707_);
return v___x_2708_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload___redArg___lam__0(lean_object* v_inst_2709_, lean_object* v_inst_2710_, lean_object* v_id_2711_, lean_object* v_____do__lift_2712_){
_start:
{
lean_object* v___x_2713_; 
v___x_2713_ = l_Lean_ensureNonAmbiguous___redArg(v_inst_2709_, v_inst_2710_, v_id_2711_, v_____do__lift_2712_);
return v___x_2713_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload___redArg(lean_object* v_inst_2714_, lean_object* v_inst_2715_, lean_object* v_inst_2716_, lean_object* v_inst_2717_, lean_object* v_inst_2718_, lean_object* v_inst_2719_, lean_object* v_inst_2720_, lean_object* v_id_2721_){
_start:
{
lean_object* v_toBind_2722_; lean_object* v___f_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; 
v_toBind_2722_ = lean_ctor_get(v_inst_2714_, 1);
lean_inc(v_toBind_2722_);
lean_inc(v_id_2721_);
lean_inc_ref(v_inst_2720_);
lean_inc_ref(v_inst_2714_);
v___f_2723_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalConstNoOverload___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2723_, 0, v_inst_2714_);
lean_closure_set(v___f_2723_, 1, v_inst_2720_);
lean_closure_set(v___f_2723_, 2, v_id_2721_);
v___x_2724_ = l_Lean_resolveGlobalConst___redArg(v_inst_2714_, v_inst_2715_, v_inst_2716_, v_inst_2717_, v_inst_2718_, v_inst_2719_, v_inst_2720_, v_id_2721_);
v___x_2725_ = lean_apply_4(v_toBind_2722_, lean_box(0), lean_box(0), v___x_2724_, v___f_2723_);
return v___x_2725_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload(lean_object* v_m_2726_, lean_object* v_inst_2727_, lean_object* v_inst_2728_, lean_object* v_inst_2729_, lean_object* v_inst_2730_, lean_object* v_inst_2731_, lean_object* v_inst_2732_, lean_object* v_inst_2733_, lean_object* v_id_2734_){
_start:
{
lean_object* v___x_2735_; 
v___x_2735_ = l_Lean_resolveGlobalConstNoOverload___redArg(v_inst_2727_, v_inst_2728_, v_inst_2729_, v_inst_2730_, v_inst_2731_, v_inst_2732_, v_inst_2733_, v_id_2734_);
return v___x_2735_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0(lean_object* v_fst_2736_, lean_object* v_snd_2737_, lean_object* v_toPure_2738_, lean_object* v_____r_2739_){
_start:
{
lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; 
v___x_2740_ = l_Lean_LocalDecl_toExpr(v_fst_2736_);
v___x_2741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2741_, 0, v___x_2740_);
lean_ctor_set(v___x_2741_, 1, v_snd_2737_);
v___x_2742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2742_, 0, v___x_2741_);
v___x_2743_ = lean_apply_2(v_toPure_2738_, lean_box(0), v___x_2742_);
return v___x_2743_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1(lean_object* v_snd_2744_, lean_object* v_x_2745_){
_start:
{
lean_object* v_snd_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; uint8_t v___x_2749_; 
v_snd_2746_ = lean_ctor_get(v_x_2745_, 1);
v___x_2747_ = l_List_lengthTR___redArg(v_snd_2746_);
v___x_2748_ = l_List_lengthTR___redArg(v_snd_2744_);
v___x_2749_ = lean_nat_dec_lt(v___x_2747_, v___x_2748_);
lean_dec(v___x_2748_);
lean_dec(v___x_2747_);
return v___x_2749_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1___boxed(lean_object* v_snd_2750_, lean_object* v_x_2751_){
_start:
{
uint8_t v_res_2752_; lean_object* v_r_2753_; 
v_res_2752_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1(v_snd_2750_, v_x_2751_);
lean_dec_ref(v_x_2751_);
lean_dec(v_snd_2750_);
v_r_2753_ = lean_box(v_res_2752_);
return v_r_2753_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__2(lean_object* v___f_2754_, lean_object* v___f_2755_, lean_object* v_toPure_2756_, lean_object* v_r_2757_){
_start:
{
uint8_t v___x_2758_; 
v___x_2758_ = l_List_any___redArg(v_r_2757_, v___f_2754_);
if (v___x_2758_ == 0)
{
lean_object* v___x_2759_; lean_object* v___x_2760_; 
lean_dec(v_toPure_2756_);
v___x_2759_ = lean_box(0);
v___x_2760_ = lean_apply_1(v___f_2755_, v___x_2759_);
return v___x_2760_;
}
else
{
lean_object* v___x_2761_; lean_object* v___x_2762_; 
lean_dec(v___f_2755_);
v___x_2761_ = lean_box(0);
v___x_2762_ = lean_apply_2(v_toPure_2756_, lean_box(0), v___x_2761_);
return v___x_2762_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(lean_object* v_inst_2763_, lean_object* v_inst_2764_, lean_object* v_inst_2765_, lean_object* v_inst_2766_, lean_object* v_inst_2767_, lean_object* v_inst_2768_, lean_object* v_view_2769_, lean_object* v_findLocalDecl_x3f_2770_, lean_object* v_n_2771_, lean_object* v_projs_2772_, lean_object* v_auxDecl_x3f_2773_){
_start:
{
lean_object* v_toApplicative_2774_; lean_object* v_toBind_2775_; lean_object* v_toPure_2776_; lean_object* v_auxDecl_x3f_2778_; lean_object* v_imported_2797_; lean_object* v_ctx_2798_; lean_object* v_scopes_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; 
v_toApplicative_2774_ = lean_ctor_get(v_inst_2763_, 0);
v_toBind_2775_ = lean_ctor_get(v_inst_2763_, 1);
v_toPure_2776_ = lean_ctor_get(v_toApplicative_2774_, 1);
v_imported_2797_ = lean_ctor_get(v_view_2769_, 1);
v_ctx_2798_ = lean_ctor_get(v_view_2769_, 2);
v_scopes_2799_ = lean_ctor_get(v_view_2769_, 3);
lean_inc(v_scopes_2799_);
lean_inc(v_ctx_2798_);
lean_inc(v_imported_2797_);
lean_inc(v_n_2771_);
v___x_2800_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2800_, 0, v_n_2771_);
lean_ctor_set(v___x_2800_, 1, v_imported_2797_);
lean_ctor_set(v___x_2800_, 2, v_ctx_2798_);
lean_ctor_set(v___x_2800_, 3, v_scopes_2799_);
lean_inc_ref(v_findLocalDecl_x3f_2770_);
v___x_2801_ = lean_apply_1(v_findLocalDecl_x3f_2770_, v___x_2800_);
if (lean_obj_tag(v___x_2801_) == 1)
{
lean_object* v_val_2802_; lean_object* v___x_2804_; uint8_t v_isShared_2805_; uint8_t v_isSharedCheck_2825_; 
v_val_2802_ = lean_ctor_get(v___x_2801_, 0);
v_isSharedCheck_2825_ = !lean_is_exclusive(v___x_2801_);
if (v_isSharedCheck_2825_ == 0)
{
v___x_2804_ = v___x_2801_;
v_isShared_2805_ = v_isSharedCheck_2825_;
goto v_resetjp_2803_;
}
else
{
lean_inc(v_val_2802_);
lean_dec(v___x_2801_);
v___x_2804_ = lean_box(0);
v_isShared_2805_ = v_isSharedCheck_2825_;
goto v_resetjp_2803_;
}
v_resetjp_2803_:
{
uint8_t v___x_2806_; 
v___x_2806_ = l_Lean_LocalDecl_isAuxDecl(v_val_2802_);
if (v___x_2806_ == 0)
{
lean_object* v___x_2808_; uint8_t v_isShared_2809_; uint8_t v_isSharedCheck_2818_; 
lean_inc(v_toPure_2776_);
lean_dec(v_auxDecl_x3f_2773_);
lean_dec(v_n_2771_);
lean_dec_ref(v_findLocalDecl_x3f_2770_);
lean_dec_ref(v_view_2769_);
lean_dec(v_inst_2768_);
lean_dec_ref(v_inst_2767_);
lean_dec_ref(v_inst_2766_);
lean_dec_ref(v_inst_2765_);
lean_dec_ref(v_inst_2764_);
v_isSharedCheck_2818_ = !lean_is_exclusive(v_inst_2763_);
if (v_isSharedCheck_2818_ == 0)
{
lean_object* v_unused_2819_; lean_object* v_unused_2820_; 
v_unused_2819_ = lean_ctor_get(v_inst_2763_, 1);
lean_dec(v_unused_2819_);
v_unused_2820_ = lean_ctor_get(v_inst_2763_, 0);
lean_dec(v_unused_2820_);
v___x_2808_ = v_inst_2763_;
v_isShared_2809_ = v_isSharedCheck_2818_;
goto v_resetjp_2807_;
}
else
{
lean_dec(v_inst_2763_);
v___x_2808_ = lean_box(0);
v_isShared_2809_ = v_isSharedCheck_2818_;
goto v_resetjp_2807_;
}
v_resetjp_2807_:
{
lean_object* v___x_2810_; lean_object* v___x_2812_; 
v___x_2810_ = l_Lean_LocalDecl_toExpr(v_val_2802_);
if (v_isShared_2809_ == 0)
{
lean_ctor_set(v___x_2808_, 1, v_projs_2772_);
lean_ctor_set(v___x_2808_, 0, v___x_2810_);
v___x_2812_ = v___x_2808_;
goto v_reusejp_2811_;
}
else
{
lean_object* v_reuseFailAlloc_2817_; 
v_reuseFailAlloc_2817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2817_, 0, v___x_2810_);
lean_ctor_set(v_reuseFailAlloc_2817_, 1, v_projs_2772_);
v___x_2812_ = v_reuseFailAlloc_2817_;
goto v_reusejp_2811_;
}
v_reusejp_2811_:
{
lean_object* v___x_2814_; 
if (v_isShared_2805_ == 0)
{
lean_ctor_set(v___x_2804_, 0, v___x_2812_);
v___x_2814_ = v___x_2804_;
goto v_reusejp_2813_;
}
else
{
lean_object* v_reuseFailAlloc_2816_; 
v_reuseFailAlloc_2816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2816_, 0, v___x_2812_);
v___x_2814_ = v_reuseFailAlloc_2816_;
goto v_reusejp_2813_;
}
v_reusejp_2813_:
{
lean_object* v___x_2815_; 
v___x_2815_ = lean_apply_2(v_toPure_2776_, lean_box(0), v___x_2814_);
return v___x_2815_;
}
}
}
}
else
{
if (!lean_is_scalar(v_auxDecl_x3f_2773_))
{
lean_del_object(v___x_2804_);
lean_dec(v_val_2802_);
v_auxDecl_x3f_2778_ = v_auxDecl_x3f_2773_;
goto v___jp_2777_;
}
else
{
lean_object* v___x_2821_; lean_object* v___x_2823_; 
lean_inc(v_projs_2772_);
v___x_2821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2821_, 0, v_val_2802_);
lean_ctor_set(v___x_2821_, 1, v_projs_2772_);
if (v_isShared_2805_ == 0)
{
lean_ctor_set(v___x_2804_, 0, v___x_2821_);
v___x_2823_ = v___x_2804_;
goto v_reusejp_2822_;
}
else
{
lean_object* v_reuseFailAlloc_2824_; 
v_reuseFailAlloc_2824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2824_, 0, v___x_2821_);
v___x_2823_ = v_reuseFailAlloc_2824_;
goto v_reusejp_2822_;
}
v_reusejp_2822_:
{
v_auxDecl_x3f_2778_ = v___x_2823_;
goto v___jp_2777_;
}
}
}
}
}
else
{
lean_dec(v___x_2801_);
v_auxDecl_x3f_2778_ = v_auxDecl_x3f_2773_;
goto v___jp_2777_;
}
v___jp_2777_:
{
if (lean_obj_tag(v_n_2771_) == 1)
{
lean_object* v_pre_2779_; lean_object* v_str_2780_; lean_object* v___x_2781_; 
v_pre_2779_ = lean_ctor_get(v_n_2771_, 0);
lean_inc(v_pre_2779_);
v_str_2780_ = lean_ctor_get(v_n_2771_, 1);
lean_inc_ref(v_str_2780_);
lean_dec_ref_known(v_n_2771_, 2);
v___x_2781_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2781_, 0, v_str_2780_);
lean_ctor_set(v___x_2781_, 1, v_projs_2772_);
v_n_2771_ = v_pre_2779_;
v_projs_2772_ = v___x_2781_;
v_auxDecl_x3f_2773_ = v_auxDecl_x3f_2778_;
goto _start;
}
else
{
lean_inc(v_toBind_2775_);
lean_dec(v_projs_2772_);
lean_dec(v_n_2771_);
lean_dec_ref(v_findLocalDecl_x3f_2770_);
if (lean_obj_tag(v_auxDecl_x3f_2778_) == 1)
{
lean_object* v_val_2783_; lean_object* v_fst_2784_; lean_object* v_snd_2785_; lean_object* v___f_2786_; uint8_t v___x_2787_; 
v_val_2783_ = lean_ctor_get(v_auxDecl_x3f_2778_, 0);
lean_inc(v_val_2783_);
lean_dec_ref_known(v_auxDecl_x3f_2778_, 1);
v_fst_2784_ = lean_ctor_get(v_val_2783_, 0);
lean_inc_n(v_fst_2784_, 2);
v_snd_2785_ = lean_ctor_get(v_val_2783_, 1);
lean_inc_n(v_snd_2785_, 2);
lean_dec(v_val_2783_);
lean_inc(v_toPure_2776_);
v___f_2786_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2786_, 0, v_fst_2784_);
lean_closure_set(v___f_2786_, 1, v_snd_2785_);
lean_closure_set(v___f_2786_, 2, v_toPure_2776_);
v___x_2787_ = l_List_isEmpty___redArg(v_snd_2785_);
if (v___x_2787_ == 0)
{
lean_object* v___f_2788_; lean_object* v___f_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; 
lean_dec(v_fst_2784_);
v___f_2788_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2788_, 0, v_snd_2785_);
lean_inc(v_toPure_2776_);
v___f_2789_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2789_, 0, v___f_2788_);
lean_closure_set(v___f_2789_, 1, v___f_2786_);
lean_closure_set(v___f_2789_, 2, v_toPure_2776_);
v___x_2790_ = l_Lean_MacroScopesView_review(v_view_2769_);
v___x_2791_ = l_Lean_resolveGlobalName___redArg(v_inst_2763_, v_inst_2764_, v_inst_2765_, v_inst_2766_, v_inst_2767_, v_inst_2768_, v___x_2790_, v___x_2787_);
v___x_2792_ = lean_apply_4(v_toBind_2775_, lean_box(0), lean_box(0), v___x_2791_, v___f_2789_);
return v___x_2792_;
}
else
{
lean_object* v___x_2793_; lean_object* v___x_2794_; 
lean_inc(v_toPure_2776_);
lean_dec_ref(v___f_2786_);
lean_dec(v_toBind_2775_);
lean_dec_ref(v_view_2769_);
lean_dec(v_inst_2768_);
lean_dec_ref(v_inst_2767_);
lean_dec_ref(v_inst_2766_);
lean_dec_ref(v_inst_2765_);
lean_dec_ref(v_inst_2764_);
lean_dec_ref(v_inst_2763_);
v___x_2793_ = lean_box(0);
v___x_2794_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0(v_fst_2784_, v_snd_2785_, v_toPure_2776_, v___x_2793_);
return v___x_2794_;
}
}
else
{
lean_object* v___x_2795_; lean_object* v___x_2796_; 
lean_inc(v_toPure_2776_);
lean_dec(v_auxDecl_x3f_2778_);
lean_dec(v_toBind_2775_);
lean_dec_ref(v_view_2769_);
lean_dec(v_inst_2768_);
lean_dec_ref(v_inst_2767_);
lean_dec_ref(v_inst_2766_);
lean_dec_ref(v_inst_2765_);
lean_dec_ref(v_inst_2764_);
lean_dec_ref(v_inst_2763_);
v___x_2795_ = lean_box(0);
v___x_2796_ = lean_apply_2(v_toPure_2776_, lean_box(0), v___x_2795_);
return v___x_2796_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop(lean_object* v_m_2826_, lean_object* v_inst_2827_, lean_object* v_inst_2828_, lean_object* v_inst_2829_, lean_object* v_inst_2830_, lean_object* v_inst_2831_, lean_object* v_inst_2832_, lean_object* v_view_2833_, lean_object* v_findLocalDecl_x3f_2834_, lean_object* v_n_2835_, lean_object* v_projs_2836_, lean_object* v_auxDecl_x3f_2837_){
_start:
{
lean_object* v___x_2838_; 
v___x_2838_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(v_inst_2827_, v_inst_2828_, v_inst_2829_, v_inst_2830_, v_inst_2831_, v_inst_2832_, v_view_2833_, v_findLocalDecl_x3f_2834_, v_n_2835_, v_projs_2836_, v_auxDecl_x3f_2837_);
return v___x_2838_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(lean_object* v_localDecl_2839_, lean_object* v_givenNameView_2840_, lean_object* v_fullDeclName_2841_, lean_object* v_ns_2842_){
_start:
{
lean_object* v_name_2843_; lean_object* v_imported_2844_; lean_object* v_ctx_2845_; lean_object* v_scopes_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; uint8_t v___x_2850_; 
v_name_2843_ = lean_ctor_get(v_givenNameView_2840_, 0);
v_imported_2844_ = lean_ctor_get(v_givenNameView_2840_, 1);
v_ctx_2845_ = lean_ctor_get(v_givenNameView_2840_, 2);
v_scopes_2846_ = lean_ctor_get(v_givenNameView_2840_, 3);
lean_inc(v_name_2843_);
lean_inc(v_ns_2842_);
v___x_2847_ = l_Lean_Name_append(v_ns_2842_, v_name_2843_);
lean_inc(v_scopes_2846_);
lean_inc(v_ctx_2845_);
lean_inc(v_imported_2844_);
v___x_2848_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2848_, 0, v___x_2847_);
lean_ctor_set(v___x_2848_, 1, v_imported_2844_);
lean_ctor_set(v___x_2848_, 2, v_ctx_2845_);
lean_ctor_set(v___x_2848_, 3, v_scopes_2846_);
v___x_2849_ = l_Lean_MacroScopesView_review(v___x_2848_);
v___x_2850_ = lean_name_eq(v___x_2849_, v_fullDeclName_2841_);
lean_dec(v___x_2849_);
if (v___x_2850_ == 0)
{
if (lean_obj_tag(v_ns_2842_) == 1)
{
lean_object* v_pre_2851_; 
v_pre_2851_ = lean_ctor_get(v_ns_2842_, 0);
lean_inc(v_pre_2851_);
lean_dec_ref_known(v_ns_2842_, 2);
v_ns_2842_ = v_pre_2851_;
goto _start;
}
else
{
lean_object* v___x_2853_; 
lean_dec(v_ns_2842_);
lean_dec_ref(v_givenNameView_2840_);
lean_dec_ref(v_localDecl_2839_);
v___x_2853_ = lean_box(0);
return v___x_2853_;
}
}
else
{
lean_object* v___x_2854_; 
lean_dec(v_ns_2842_);
lean_dec_ref(v_givenNameView_2840_);
v___x_2854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2854_, 0, v_localDecl_2839_);
return v___x_2854_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go___boxed(lean_object* v_localDecl_2855_, lean_object* v_givenNameView_2856_, lean_object* v_fullDeclName_2857_, lean_object* v_ns_2858_){
_start:
{
lean_object* v_res_2859_; 
v_res_2859_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(v_localDecl_2855_, v_givenNameView_2856_, v_fullDeclName_2857_, v_ns_2858_);
lean_dec(v_fullDeclName_2857_);
return v_res_2859_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__0(lean_object* v_localDecl_2860_, lean_object* v_givenName_2861_){
_start:
{
lean_object* v___x_2862_; uint8_t v___x_2863_; 
v___x_2862_ = l_Lean_LocalDecl_userName(v_localDecl_2860_);
v___x_2863_ = lean_name_eq(v___x_2862_, v_givenName_2861_);
lean_dec(v___x_2862_);
if (v___x_2863_ == 0)
{
lean_object* v___x_2864_; 
lean_dec_ref(v_localDecl_2860_);
v___x_2864_ = lean_box(0);
return v___x_2864_;
}
else
{
lean_object* v___x_2865_; 
v___x_2865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2865_, 0, v_localDecl_2860_);
return v___x_2865_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__0___boxed(lean_object* v_localDecl_2866_, lean_object* v_givenName_2867_){
_start:
{
lean_object* v_res_2868_; 
v_res_2868_ = l_Lean_resolveLocalNameCore___redArg___lam__0(v_localDecl_2866_, v_givenName_2867_);
lean_dec(v_givenName_2867_);
return v_res_2868_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__1(lean_object* v_matchLocalDecl_x3f_2869_, lean_object* v_givenName_2870_, lean_object* v___f_2871_, lean_object* v_auxDeclToFullName_2872_, lean_object* v_currNamespace_2873_, lean_object* v_givenNameView_2874_, lean_object* v_x_2875_){
_start:
{
if (!lean_is_scalar(v_x_2875_))
{
lean_object* v_val_2876_; uint8_t v___x_2877_; 
v_val_2876_ = lean_ctor_get(v_x_2875_, 0);
v___x_2877_ = l_Lean_LocalDecl_isAuxDecl(v_val_2876_);
if (v___x_2877_ == 0)
{
lean_object* v___x_2878_; 
lean_inc(v_val_2876_);
lean_dec_ref_known(v_x_2875_, 1);
lean_dec_ref(v_givenNameView_2874_);
lean_dec(v_currNamespace_2873_);
lean_dec(v_auxDeclToFullName_2872_);
lean_dec_ref(v___f_2871_);
v___x_2878_ = lean_apply_2(v_matchLocalDecl_x3f_2869_, v_val_2876_, v_givenName_2870_);
return v___x_2878_;
}
else
{
lean_object* v___x_2879_; lean_object* v___x_2880_; 
v___x_2879_ = l_Lean_LocalDecl_fvarId(v_val_2876_);
v___x_2880_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_2871_, v_auxDeclToFullName_2872_, v___x_2879_);
if (lean_obj_tag(v___x_2880_) == 1)
{
lean_object* v_val_2881_; lean_object* v_fullDeclView_2882_; lean_object* v_name_2883_; lean_object* v_imported_2884_; lean_object* v_ctx_2885_; lean_object* v_scopes_2886_; lean_object* v___x_2888_; uint8_t v_isShared_2889_; uint8_t v_isSharedCheck_2906_; 
lean_dec(v_givenName_2870_);
lean_dec_ref(v_matchLocalDecl_x3f_2869_);
v_val_2881_ = lean_ctor_get(v___x_2880_, 0);
lean_inc(v_val_2881_);
lean_dec_ref_known(v___x_2880_, 1);
v_fullDeclView_2882_ = l_Lean_extractMacroScopes(v_val_2881_);
v_name_2883_ = lean_ctor_get(v_fullDeclView_2882_, 0);
v_imported_2884_ = lean_ctor_get(v_fullDeclView_2882_, 1);
v_ctx_2885_ = lean_ctor_get(v_fullDeclView_2882_, 2);
v_scopes_2886_ = lean_ctor_get(v_fullDeclView_2882_, 3);
v_isSharedCheck_2906_ = !lean_is_exclusive(v_fullDeclView_2882_);
if (v_isSharedCheck_2906_ == 0)
{
v___x_2888_ = v_fullDeclView_2882_;
v_isShared_2889_ = v_isSharedCheck_2906_;
goto v_resetjp_2887_;
}
else
{
lean_inc(v_scopes_2886_);
lean_inc(v_ctx_2885_);
lean_inc(v_imported_2884_);
lean_inc(v_name_2883_);
lean_dec(v_fullDeclView_2882_);
v___x_2888_ = lean_box(0);
v_isShared_2889_ = v_isSharedCheck_2906_;
goto v_resetjp_2887_;
}
v_resetjp_2887_:
{
lean_object* v___y_2891_; lean_object* v___x_2904_; 
lean_inc(v_name_2883_);
v___x_2904_ = l_Lean_privateToUserName_x3f(v_name_2883_);
if (!lean_is_scalar(v___x_2904_))
{
lean_object* v_val_2905_; 
lean_dec(v_name_2883_);
v_val_2905_ = lean_ctor_get(v___x_2904_, 0);
lean_inc(v_val_2905_);
lean_dec_ref_known(v___x_2904_, 1);
v___y_2891_ = v_val_2905_;
goto v___jp_2890_;
}
else
{
v___y_2891_ = v_name_2883_;
goto v___jp_2890_;
}
v___jp_2890_:
{
lean_object* v_fullDeclView_2893_; 
if (v_isShared_2889_ == 0)
{
lean_ctor_set(v___x_2888_, 0, v___y_2891_);
v_fullDeclView_2893_ = v___x_2888_;
goto v_reusejp_2892_;
}
else
{
lean_object* v_reuseFailAlloc_2903_; 
v_reuseFailAlloc_2903_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2903_, 0, v___y_2891_);
lean_ctor_set(v_reuseFailAlloc_2903_, 1, v_imported_2884_);
lean_ctor_set(v_reuseFailAlloc_2903_, 2, v_ctx_2885_);
lean_ctor_set(v_reuseFailAlloc_2903_, 3, v_scopes_2886_);
v_fullDeclView_2893_ = v_reuseFailAlloc_2903_;
goto v_reusejp_2892_;
}
v_reusejp_2892_:
{
lean_object* v_fullDeclName_2894_; uint8_t v___x_2895_; 
lean_inc_ref(v_fullDeclView_2893_);
v_fullDeclName_2894_ = l_Lean_MacroScopesView_review(v_fullDeclView_2893_);
v___x_2895_ = l_Lean_Name_isPrefixOf(v_currNamespace_2873_, v_fullDeclName_2894_);
if (v___x_2895_ == 0)
{
lean_object* v___x_2896_; 
lean_inc(v_val_2876_);
lean_dec_ref(v_fullDeclView_2893_);
lean_dec_ref_known(v_x_2875_, 1);
v___x_2896_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(v_val_2876_, v_givenNameView_2874_, v_fullDeclName_2894_, v_currNamespace_2873_);
lean_dec(v_fullDeclName_2894_);
return v___x_2896_;
}
else
{
lean_object* v___x_2897_; lean_object* v_localDeclNameView_2898_; uint8_t v___x_2899_; 
lean_dec(v_fullDeclName_2894_);
lean_dec(v_currNamespace_2873_);
v___x_2897_ = l_Lean_LocalDecl_userName(v_val_2876_);
v_localDeclNameView_2898_ = l_Lean_extractMacroScopes(v___x_2897_);
v___x_2899_ = l_Lean_MacroScopesView_isSuffixOf(v_localDeclNameView_2898_, v_givenNameView_2874_);
lean_dec_ref(v_localDeclNameView_2898_);
if (v___x_2899_ == 0)
{
lean_object* v___x_2900_; 
lean_dec_ref(v_fullDeclView_2893_);
lean_dec_ref_known(v_x_2875_, 1);
lean_dec_ref(v_givenNameView_2874_);
v___x_2900_ = lean_box(0);
return v___x_2900_;
}
else
{
uint8_t v___x_2901_; 
v___x_2901_ = l_Lean_MacroScopesView_isSuffixOf(v_givenNameView_2874_, v_fullDeclView_2893_);
lean_dec_ref(v_fullDeclView_2893_);
lean_dec_ref(v_givenNameView_2874_);
if (v___x_2901_ == 0)
{
lean_object* v___x_2902_; 
lean_dec_ref_known(v_x_2875_, 1);
v___x_2902_ = lean_box(0);
return v___x_2902_;
}
else
{
return v_x_2875_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2907_; 
lean_inc(v_val_2876_);
lean_dec(v___x_2880_);
lean_dec_ref_known(v_x_2875_, 1);
lean_dec_ref(v_givenNameView_2874_);
lean_dec(v_currNamespace_2873_);
v___x_2907_ = lean_apply_2(v_matchLocalDecl_x3f_2869_, v_val_2876_, v_givenName_2870_);
return v___x_2907_;
}
}
}
else
{
lean_dec_ref(v_givenNameView_2874_);
lean_dec(v_currNamespace_2873_);
lean_dec(v_auxDeclToFullName_2872_);
lean_dec_ref(v___f_2871_);
lean_dec(v_givenName_2870_);
lean_dec_ref(v_matchLocalDecl_x3f_2869_);
return v_x_2875_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__2(lean_object* v_localDecl_x3f_2908_, lean_object* v_matchLocalDecl_x3f_2909_, lean_object* v_givenName_2910_, lean_object* v_x_2911_){
_start:
{
if (!lean_is_scalar(v_x_2911_))
{
lean_object* v_val_2912_; uint8_t v___x_2913_; 
v_val_2912_ = lean_ctor_get(v_x_2911_, 0);
lean_inc(v_val_2912_);
lean_dec_ref_known(v_x_2911_, 1);
v___x_2913_ = l_Lean_LocalDecl_isAuxDecl(v_val_2912_);
if (v___x_2913_ == 0)
{
lean_dec(v_val_2912_);
lean_dec(v_givenName_2910_);
lean_dec_ref(v_matchLocalDecl_x3f_2909_);
lean_inc(v_localDecl_x3f_2908_);
return v_localDecl_x3f_2908_;
}
else
{
lean_object* v___x_2914_; 
v___x_2914_ = lean_apply_2(v_matchLocalDecl_x3f_2909_, v_val_2912_, v_givenName_2910_);
return v___x_2914_;
}
}
else
{
lean_dec(v_givenName_2910_);
lean_dec_ref(v_matchLocalDecl_x3f_2909_);
return v_x_2911_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__2___boxed(lean_object* v_localDecl_x3f_2915_, lean_object* v_matchLocalDecl_x3f_2916_, lean_object* v_givenName_2917_, lean_object* v_x_2918_){
_start:
{
lean_object* v_res_2919_; 
v_res_2919_ = l_Lean_resolveLocalNameCore___redArg___lam__2(v_localDecl_x3f_2915_, v_matchLocalDecl_x3f_2916_, v_givenName_2917_, v_x_2918_);
lean_dec(v_localDecl_x3f_2915_);
return v_res_2919_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3(lean_object* v_matchLocalDecl_x3f_2939_, lean_object* v___f_2940_, lean_object* v_auxDeclToFullName_2941_, lean_object* v_currNamespace_2942_, lean_object* v_decls_2943_, lean_object* v_givenNameView_2944_){
_start:
{
lean_object* v_givenName_2945_; lean_object* v___f_2946_; lean_object* v___x_2947_; lean_object* v_localDecl_x3f_2948_; 
lean_inc_ref(v_givenNameView_2944_);
v_givenName_2945_ = l_Lean_MacroScopesView_review(v_givenNameView_2944_);
lean_inc(v_givenName_2945_);
lean_inc_ref(v_matchLocalDecl_x3f_2939_);
v___f_2946_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2946_, 0, v_matchLocalDecl_x3f_2939_);
lean_closure_set(v___f_2946_, 1, v_givenName_2945_);
lean_closure_set(v___f_2946_, 2, v___f_2940_);
lean_closure_set(v___f_2946_, 3, v_auxDeclToFullName_2941_);
lean_closure_set(v___f_2946_, 4, v_currNamespace_2942_);
lean_closure_set(v___f_2946_, 5, v_givenNameView_2944_);
v___x_2947_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9));
lean_inc_ref(v_decls_2943_);
v_localDecl_x3f_2948_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v___x_2947_, v_decls_2943_, v___f_2946_);
if (!lean_is_scalar(v_localDecl_x3f_2948_))
{
lean_dec(v_givenName_2945_);
lean_dec_ref(v_decls_2943_);
lean_dec_ref(v_matchLocalDecl_x3f_2939_);
return v_localDecl_x3f_2948_;
}
else
{
lean_object* v___f_2949_; lean_object* v___x_2950_; 
v___f_2949_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2949_, 0, v_localDecl_x3f_2948_);
lean_closure_set(v___f_2949_, 1, v_matchLocalDecl_x3f_2939_);
lean_closure_set(v___f_2949_, 2, v_givenName_2945_);
v___x_2950_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v___x_2947_, v_decls_2943_, v___f_2949_);
return v___x_2950_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__4(lean_object* v_view_2951_, lean_object* v_matchLocalDecl_x3f_2952_, lean_object* v___f_2953_, lean_object* v_auxDeclToFullName_2954_, lean_object* v_decls_2955_, lean_object* v_inst_2956_, lean_object* v_inst_2957_, lean_object* v_inst_2958_, lean_object* v_inst_2959_, lean_object* v_inst_2960_, lean_object* v_inst_2961_, lean_object* v_currNamespace_2962_){
_start:
{
lean_object* v_name_2963_; lean_object* v_findLocalDecl_x3f_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; 
v_name_2963_ = lean_ctor_get(v_view_2951_, 0);
lean_inc(v_name_2963_);
v_findLocalDecl_x3f_2964_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__3), 6, 5);
lean_closure_set(v_findLocalDecl_x3f_2964_, 0, v_matchLocalDecl_x3f_2952_);
lean_closure_set(v_findLocalDecl_x3f_2964_, 1, v___f_2953_);
lean_closure_set(v_findLocalDecl_x3f_2964_, 2, v_auxDeclToFullName_2954_);
lean_closure_set(v_findLocalDecl_x3f_2964_, 3, v_currNamespace_2962_);
lean_closure_set(v_findLocalDecl_x3f_2964_, 4, v_decls_2955_);
v___x_2965_ = lean_box(0);
v___x_2966_ = lean_box(0);
v___x_2967_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(v_inst_2956_, v_inst_2957_, v_inst_2958_, v_inst_2959_, v_inst_2960_, v_inst_2961_, v_view_2951_, v_findLocalDecl_x3f_2964_, v_name_2963_, v___x_2965_, v___x_2966_);
return v___x_2967_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg(lean_object* v_inst_2970_, lean_object* v_inst_2971_, lean_object* v_inst_2972_, lean_object* v_inst_2973_, lean_object* v_inst_2974_, lean_object* v_inst_2975_, lean_object* v_view_2976_, lean_object* v_decls_2977_, lean_object* v_auxDeclToFullName_2978_){
_start:
{
lean_object* v_toBind_2979_; lean_object* v_getCurrNamespace_2980_; lean_object* v___f_2981_; lean_object* v_matchLocalDecl_x3f_2982_; lean_object* v___f_2983_; lean_object* v___x_2984_; 
v_toBind_2979_ = lean_ctor_get(v_inst_2970_, 1);
lean_inc(v_toBind_2979_);
v_getCurrNamespace_2980_ = lean_ctor_get(v_inst_2971_, 0);
lean_inc(v_getCurrNamespace_2980_);
v___f_2981_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___closed__0));
v_matchLocalDecl_x3f_2982_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___closed__1));
v___f_2983_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__4), 12, 11);
lean_closure_set(v___f_2983_, 0, v_view_2976_);
lean_closure_set(v___f_2983_, 1, v_matchLocalDecl_x3f_2982_);
lean_closure_set(v___f_2983_, 2, v___f_2981_);
lean_closure_set(v___f_2983_, 3, v_auxDeclToFullName_2978_);
lean_closure_set(v___f_2983_, 4, v_decls_2977_);
lean_closure_set(v___f_2983_, 5, v_inst_2970_);
lean_closure_set(v___f_2983_, 6, v_inst_2971_);
lean_closure_set(v___f_2983_, 7, v_inst_2972_);
lean_closure_set(v___f_2983_, 8, v_inst_2973_);
lean_closure_set(v___f_2983_, 9, v_inst_2974_);
lean_closure_set(v___f_2983_, 10, v_inst_2975_);
v___x_2984_ = lean_apply_4(v_toBind_2979_, lean_box(0), lean_box(0), v_getCurrNamespace_2980_, v___f_2983_);
return v___x_2984_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore(lean_object* v_m_2985_, lean_object* v_inst_2986_, lean_object* v_inst_2987_, lean_object* v_inst_2988_, lean_object* v_inst_2989_, lean_object* v_inst_2990_, lean_object* v_inst_2991_, lean_object* v_view_2992_, lean_object* v_decls_2993_, lean_object* v_auxDeclToFullName_2994_){
_start:
{
lean_object* v___x_2995_; 
v___x_2995_ = l_Lean_resolveLocalNameCore___redArg(v_inst_2986_, v_inst_2987_, v_inst_2988_, v_inst_2989_, v_inst_2990_, v_inst_2991_, v_view_2992_, v_decls_2993_, v_auxDeclToFullName_2994_);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___redArg___lam__0(lean_object* v_n_2996_, lean_object* v_inst_2997_, lean_object* v_inst_2998_, lean_object* v_inst_2999_, lean_object* v_inst_3000_, lean_object* v_inst_3001_, lean_object* v_inst_3002_, lean_object* v_lctx_3003_){
_start:
{
lean_object* v_decls_3004_; lean_object* v_auxDeclToFullName_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; 
v_decls_3004_ = lean_ctor_get(v_lctx_3003_, 1);
lean_inc_ref(v_decls_3004_);
v_auxDeclToFullName_3005_ = lean_ctor_get(v_lctx_3003_, 2);
lean_inc(v_auxDeclToFullName_3005_);
lean_dec_ref(v_lctx_3003_);
v___x_3006_ = l_Lean_extractMacroScopes(v_n_2996_);
v___x_3007_ = l_Lean_resolveLocalNameCore___redArg(v_inst_2997_, v_inst_2998_, v_inst_2999_, v_inst_3000_, v_inst_3001_, v_inst_3002_, v___x_3006_, v_decls_3004_, v_auxDeclToFullName_3005_);
return v___x_3007_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___redArg(lean_object* v_inst_3008_, lean_object* v_inst_3009_, lean_object* v_inst_3010_, lean_object* v_inst_3011_, lean_object* v_inst_3012_, lean_object* v_inst_3013_, lean_object* v_inst_3014_, lean_object* v_n_3015_){
_start:
{
lean_object* v_toBind_3016_; lean_object* v___f_3017_; lean_object* v___x_3018_; 
v_toBind_3016_ = lean_ctor_get(v_inst_3008_, 1);
lean_inc(v_toBind_3016_);
v___f_3017_ = lean_alloc_closure((void*)(l_Lean_resolveLocalName___redArg___lam__0), 8, 7);
lean_closure_set(v___f_3017_, 0, v_n_3015_);
lean_closure_set(v___f_3017_, 1, v_inst_3008_);
lean_closure_set(v___f_3017_, 2, v_inst_3009_);
lean_closure_set(v___f_3017_, 3, v_inst_3010_);
lean_closure_set(v___f_3017_, 4, v_inst_3011_);
lean_closure_set(v___f_3017_, 5, v_inst_3012_);
lean_closure_set(v___f_3017_, 6, v_inst_3013_);
v___x_3018_ = lean_apply_4(v_toBind_3016_, lean_box(0), lean_box(0), v_inst_3014_, v___f_3017_);
return v___x_3018_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName(lean_object* v_m_3019_, lean_object* v_inst_3020_, lean_object* v_inst_3021_, lean_object* v_inst_3022_, lean_object* v_inst_3023_, lean_object* v_inst_3024_, lean_object* v_inst_3025_, lean_object* v_inst_3026_, lean_object* v_n_3027_){
_start:
{
lean_object* v___x_3028_; 
v___x_3028_ = l_Lean_resolveLocalName___redArg(v_inst_3020_, v_inst_3021_, v_inst_3022_, v_inst_3023_, v_inst_3024_, v_inst_3025_, v_inst_3026_, v_n_3027_);
return v___x_3028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0(lean_object* v_toPure_3029_, uint8_t v_____do__lift_3030_){
_start:
{
lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; 
v___x_3031_ = lean_box(v_____do__lift_3030_);
v___x_3032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3032_, 0, v___x_3031_);
v___x_3033_ = lean_apply_2(v_toPure_3029_, lean_box(0), v___x_3032_);
return v___x_3033_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0___boxed(lean_object* v_toPure_3034_, lean_object* v_____do__lift_3035_){
_start:
{
uint8_t v_____do__lift_604__boxed_3036_; lean_object* v_res_3037_; 
v_____do__lift_604__boxed_3036_ = lean_unbox(v_____do__lift_3035_);
v_res_3037_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0(v_toPure_3034_, v_____do__lift_604__boxed_3036_);
return v_res_3037_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__1(lean_object* v_toPure_3038_, lean_object* v___y_3039_, lean_object* v_____do__lift_3040_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3040_))
{
lean_object* v___x_3044_; uint8_t v_isShared_3045_; uint8_t v_isSharedCheck_3050_; 
v_isSharedCheck_3050_ = !lean_is_exclusive(v_____do__lift_3040_);
if (v_isSharedCheck_3050_ == 0)
{
lean_object* v_unused_3051_; 
v_unused_3051_ = lean_ctor_get(v_____do__lift_3040_, 0);
lean_dec(v_unused_3051_);
v___x_3044_ = v_____do__lift_3040_;
v_isShared_3045_ = v_isSharedCheck_3050_;
goto v_resetjp_3043_;
}
else
{
lean_dec(v_____do__lift_3040_);
v___x_3044_ = lean_box(0);
v_isShared_3045_ = v_isSharedCheck_3050_;
goto v_resetjp_3043_;
}
v_resetjp_3043_:
{
lean_object* v___x_3047_; 
if (v_isShared_3045_ == 0)
{
lean_ctor_set(v___x_3044_, 0, v___y_3039_);
v___x_3047_ = v___x_3044_;
goto v_reusejp_3046_;
}
else
{
lean_object* v_reuseFailAlloc_3049_; 
v_reuseFailAlloc_3049_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3049_, 0, v___y_3039_);
v___x_3047_ = v_reuseFailAlloc_3049_;
goto v_reusejp_3046_;
}
v_reusejp_3046_:
{
lean_object* v___x_3048_; 
v___x_3048_ = lean_apply_2(v_toPure_3038_, lean_box(0), v___x_3047_);
return v___x_3048_;
}
}
}
else
{
lean_object* v___x_3041_; lean_object* v___x_3042_; 
lean_dec(v___y_3039_);
v___x_3041_ = lean_box(0);
v___x_3042_ = lean_apply_2(v_toPure_3038_, lean_box(0), v___x_3041_);
return v___x_3042_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2(lean_object* v_toPure_3054_, lean_object* v_toBind_3055_, lean_object* v___f_3056_, lean_object* v_____do__lift_3057_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3057_))
{
lean_object* v_val_3060_; uint8_t v___x_3061_; 
v_val_3060_ = lean_ctor_get(v_____do__lift_3057_, 0);
v___x_3061_ = lean_unbox(v_val_3060_);
if (v___x_3061_ == 0)
{
lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; 
v___x_3062_ = lean_box(0);
v___x_3063_ = lean_apply_2(v_toPure_3054_, lean_box(0), v___x_3062_);
v___x_3064_ = lean_apply_4(v_toBind_3055_, lean_box(0), lean_box(0), v___x_3063_, v___f_3056_);
return v___x_3064_;
}
else
{
lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; 
v___x_3065_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0));
v___x_3066_ = lean_apply_2(v_toPure_3054_, lean_box(0), v___x_3065_);
v___x_3067_ = lean_apply_4(v_toBind_3055_, lean_box(0), lean_box(0), v___x_3066_, v___f_3056_);
return v___x_3067_;
}
}
else
{
lean_object* v___x_3058_; lean_object* v___x_3059_; 
lean_dec(v___f_3056_);
lean_dec(v_toBind_3055_);
v___x_3058_ = lean_box(0);
v___x_3059_ = lean_apply_2(v_toPure_3054_, lean_box(0), v___x_3058_);
return v___x_3059_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___boxed(lean_object* v_toPure_3068_, lean_object* v_toBind_3069_, lean_object* v___f_3070_, lean_object* v_____do__lift_3071_){
_start:
{
lean_object* v_res_3072_; 
v_res_3072_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2(v_toPure_3068_, v_toBind_3069_, v___f_3070_, v_____do__lift_3071_);
lean_dec(v_____do__lift_3071_);
return v_res_3072_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3(lean_object* v_toPure_3073_, lean_object* v_filter_3074_, lean_object* v___y_3075_, lean_object* v_toBind_3076_, lean_object* v___f_3077_, lean_object* v___f_3078_, lean_object* v_____do__lift_3079_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3079_))
{
lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; 
lean_dec(v_toPure_3073_);
v___x_3082_ = lean_apply_1(v_filter_3074_, v___y_3075_);
lean_inc(v_toBind_3076_);
v___x_3083_ = lean_apply_4(v_toBind_3076_, lean_box(0), lean_box(0), v___x_3082_, v___f_3077_);
v___x_3084_ = lean_apply_4(v_toBind_3076_, lean_box(0), lean_box(0), v___x_3083_, v___f_3078_);
return v___x_3084_;
}
else
{
lean_object* v___x_3080_; lean_object* v___x_3081_; 
lean_dec(v___f_3078_);
lean_dec(v___f_3077_);
lean_dec(v_toBind_3076_);
lean_dec(v___y_3075_);
lean_dec(v_filter_3074_);
v___x_3080_ = lean_box(0);
v___x_3081_ = lean_apply_2(v_toPure_3073_, lean_box(0), v___x_3080_);
return v___x_3081_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3___boxed(lean_object* v_toPure_3085_, lean_object* v_filter_3086_, lean_object* v___y_3087_, lean_object* v_toBind_3088_, lean_object* v___f_3089_, lean_object* v___f_3090_, lean_object* v_____do__lift_3091_){
_start:
{
lean_object* v_res_3092_; 
v_res_3092_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3(v_toPure_3085_, v_filter_3086_, v___y_3087_, v_toBind_3088_, v___f_3089_, v___f_3090_, v_____do__lift_3091_);
lean_dec(v_____do__lift_3091_);
return v_res_3092_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4(lean_object* v_toPure_3093_, lean_object* v_n_u2080_3094_, lean_object* v_toBind_3095_, lean_object* v___f_3096_, lean_object* v_____do__lift_3097_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3097_))
{
lean_object* v_val_3103_; 
v_val_3103_ = lean_ctor_get(v_____do__lift_3097_, 0);
if (lean_obj_tag(v_val_3103_) == 1)
{
lean_object* v_tail_3104_; 
v_tail_3104_ = lean_ctor_get(v_val_3103_, 1);
if (lean_obj_tag(v_tail_3104_) == 0)
{
lean_object* v_head_3105_; lean_object* v_fst_3106_; uint8_t v___x_3107_; 
v_head_3105_ = lean_ctor_get(v_val_3103_, 0);
v_fst_3106_ = lean_ctor_get(v_head_3105_, 0);
v___x_3107_ = lean_name_eq(v_fst_3106_, v_n_u2080_3094_);
if (v___x_3107_ == 0)
{
lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; 
v___x_3108_ = lean_box(0);
v___x_3109_ = lean_apply_2(v_toPure_3093_, lean_box(0), v___x_3108_);
v___x_3110_ = lean_apply_4(v_toBind_3095_, lean_box(0), lean_box(0), v___x_3109_, v___f_3096_);
return v___x_3110_;
}
else
{
lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; 
v___x_3111_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0));
v___x_3112_ = lean_apply_2(v_toPure_3093_, lean_box(0), v___x_3111_);
v___x_3113_ = lean_apply_4(v_toBind_3095_, lean_box(0), lean_box(0), v___x_3112_, v___f_3096_);
return v___x_3113_;
}
}
else
{
lean_dec(v___f_3096_);
lean_dec(v_toBind_3095_);
goto v___jp_3098_;
}
}
else
{
lean_dec(v___f_3096_);
lean_dec(v_toBind_3095_);
goto v___jp_3098_;
}
}
else
{
lean_object* v___x_3101_; lean_object* v___x_3102_; 
lean_dec(v___f_3096_);
lean_dec(v_toBind_3095_);
v___x_3101_ = lean_box(0);
v___x_3102_ = lean_apply_2(v_toPure_3093_, lean_box(0), v___x_3101_);
return v___x_3102_;
}
v___jp_3098_:
{
lean_object* v___x_3099_; lean_object* v___x_3100_; 
v___x_3099_ = lean_box(0);
v___x_3100_ = lean_apply_2(v_toPure_3093_, lean_box(0), v___x_3099_);
return v___x_3100_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4___boxed(lean_object* v_toPure_3114_, lean_object* v_n_u2080_3115_, lean_object* v_toBind_3116_, lean_object* v___f_3117_, lean_object* v_____do__lift_3118_){
_start:
{
lean_object* v_res_3119_; 
v_res_3119_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4(v_toPure_3114_, v_n_u2080_3115_, v_toBind_3116_, v___f_3117_, v_____do__lift_3118_);
lean_dec(v_____do__lift_3118_);
lean_dec(v_n_u2080_3115_);
return v_res_3119_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(lean_object* v_inst_3120_, lean_object* v_inst_3121_, lean_object* v_inst_3122_, lean_object* v_inst_3123_, lean_object* v_inst_3124_, lean_object* v_inst_3125_, lean_object* v_n_u2080_3126_, lean_object* v_filter_3127_, lean_object* v_view_x3f_3128_, lean_object* v_n_3129_){
_start:
{
lean_object* v___f_3130_; lean_object* v___f_3131_; lean_object* v___f_3132_; lean_object* v___f_3133_; lean_object* v___f_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v_toApplicative_3142_; lean_object* v_getEnv_3143_; lean_object* v_modifyEnv_3144_; lean_object* v___x_3146_; uint8_t v_isShared_3147_; uint8_t v_isSharedCheck_3182_; 
lean_inc_ref_n(v_inst_3120_, 8);
v___f_3130_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_3130_, 0, v_inst_3120_);
v___f_3131_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_3131_, 0, v_inst_3120_);
v___f_3132_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__6), 5, 1);
lean_closure_set(v___f_3132_, 0, v_inst_3120_);
v___f_3133_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_3133_, 0, v_inst_3120_);
v___f_3134_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__11), 5, 1);
lean_closure_set(v___f_3134_, 0, v_inst_3120_);
v___x_3135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3135_, 0, v___f_3130_);
lean_ctor_set(v___x_3135_, 1, v___f_3131_);
v___x_3136_ = lean_alloc_closure((void*)(l_OptionT_pure), 4, 2);
lean_closure_set(v___x_3136_, 0, lean_box(0));
lean_closure_set(v___x_3136_, 1, v_inst_3120_);
v___x_3137_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3137_, 0, v___x_3135_);
lean_ctor_set(v___x_3137_, 1, v___x_3136_);
lean_ctor_set(v___x_3137_, 2, v___f_3132_);
lean_ctor_set(v___x_3137_, 3, v___f_3133_);
lean_ctor_set(v___x_3137_, 4, v___f_3134_);
v___x_3138_ = lean_alloc_closure((void*)(l_OptionT_bind), 6, 2);
lean_closure_set(v___x_3138_, 0, lean_box(0));
lean_closure_set(v___x_3138_, 1, v_inst_3120_);
v___x_3139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3139_, 0, v___x_3137_);
lean_ctor_set(v___x_3139_, 1, v___x_3138_);
v___x_3140_ = lean_alloc_closure((void*)(l_OptionT_lift), 4, 2);
lean_closure_set(v___x_3140_, 0, lean_box(0));
lean_closure_set(v___x_3140_, 1, v_inst_3120_);
lean_inc_ref(v___x_3140_);
v___x_3141_ = l_Lean_instMonadResolveNameOfMonadLift___redArg(v___x_3140_, v_inst_3121_);
v_toApplicative_3142_ = lean_ctor_get(v_inst_3120_, 0);
lean_inc_ref(v_toApplicative_3142_);
v_getEnv_3143_ = lean_ctor_get(v_inst_3122_, 0);
v_modifyEnv_3144_ = lean_ctor_get(v_inst_3122_, 1);
v_isSharedCheck_3182_ = !lean_is_exclusive(v_inst_3122_);
if (v_isSharedCheck_3182_ == 0)
{
v___x_3146_ = v_inst_3122_;
v_isShared_3147_ = v_isSharedCheck_3182_;
goto v_resetjp_3145_;
}
else
{
lean_inc(v_modifyEnv_3144_);
lean_inc(v_getEnv_3143_);
lean_dec(v_inst_3122_);
v___x_3146_ = lean_box(0);
v_isShared_3147_ = v_isSharedCheck_3182_;
goto v_resetjp_3145_;
}
v_resetjp_3145_:
{
lean_object* v_toBind_3148_; lean_object* v_toPure_3149_; lean_object* v___f_3150_; lean_object* v___f_3151_; lean_object* v___f_3152_; lean_object* v___x_3153_; lean_object* v___x_3155_; 
v_toBind_3148_ = lean_ctor_get(v_inst_3120_, 1);
lean_inc_n(v_toBind_3148_, 2);
lean_dec_ref(v_inst_3120_);
v_toPure_3149_ = lean_ctor_get(v_toApplicative_3142_, 1);
lean_inc_n(v_toPure_3149_, 3);
lean_dec_ref(v_toApplicative_3142_);
lean_inc_ref(v___x_3140_);
v___f_3150_ = lean_alloc_closure((void*)(l_Lean_instMonadEnvOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3150_, 0, v_modifyEnv_3144_);
lean_closure_set(v___f_3150_, 1, v___x_3140_);
v___f_3151_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3151_, 0, v_toPure_3149_);
v___f_3152_ = lean_alloc_closure((void*)(l_OptionT_lift___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3152_, 0, v_toPure_3149_);
v___x_3153_ = lean_apply_4(v_toBind_3148_, lean_box(0), lean_box(0), v_getEnv_3143_, v___f_3152_);
if (v_isShared_3147_ == 0)
{
lean_ctor_set(v___x_3146_, 1, v___f_3150_);
lean_ctor_set(v___x_3146_, 0, v___x_3153_);
v___x_3155_ = v___x_3146_;
goto v_reusejp_3154_;
}
else
{
lean_object* v_reuseFailAlloc_3181_; 
v_reuseFailAlloc_3181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3181_, 0, v___x_3153_);
lean_ctor_set(v_reuseFailAlloc_3181_, 1, v___f_3150_);
v___x_3155_ = v_reuseFailAlloc_3181_;
goto v_reusejp_3154_;
}
v_reusejp_3154_:
{
lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___f_3158_; lean_object* v___y_3160_; 
lean_inc_ref_n(v___x_3140_, 2);
v___x_3156_ = l_Lean_instMonadOptionsOfMonadLift___redArg(v___x_3140_, v_inst_3123_);
v___x_3157_ = l_Lean_instMonadLogOfMonadLift___redArg(v___x_3140_, v_inst_3124_);
v___f_3158_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3158_, 0, v_inst_3125_);
lean_closure_set(v___f_3158_, 1, v___x_3140_);
if (lean_obj_tag(v_view_x3f_3128_) == 1)
{
lean_object* v_val_3168_; lean_object* v_imported_3169_; lean_object* v_ctx_3170_; lean_object* v_scopes_3171_; lean_object* v___x_3173_; uint8_t v_isShared_3174_; uint8_t v_isSharedCheck_3179_; 
v_val_3168_ = lean_ctor_get(v_view_x3f_3128_, 0);
lean_inc(v_val_3168_);
lean_dec_ref_known(v_view_x3f_3128_, 1);
v_imported_3169_ = lean_ctor_get(v_val_3168_, 1);
v_ctx_3170_ = lean_ctor_get(v_val_3168_, 2);
v_scopes_3171_ = lean_ctor_get(v_val_3168_, 3);
v_isSharedCheck_3179_ = !lean_is_exclusive(v_val_3168_);
if (v_isSharedCheck_3179_ == 0)
{
lean_object* v_unused_3180_; 
v_unused_3180_ = lean_ctor_get(v_val_3168_, 0);
lean_dec(v_unused_3180_);
v___x_3173_ = v_val_3168_;
v_isShared_3174_ = v_isSharedCheck_3179_;
goto v_resetjp_3172_;
}
else
{
lean_inc(v_scopes_3171_);
lean_inc(v_ctx_3170_);
lean_inc(v_imported_3169_);
lean_dec(v_val_3168_);
v___x_3173_ = lean_box(0);
v_isShared_3174_ = v_isSharedCheck_3179_;
goto v_resetjp_3172_;
}
v_resetjp_3172_:
{
lean_object* v___x_3176_; 
if (v_isShared_3174_ == 0)
{
lean_ctor_set(v___x_3173_, 0, v_n_3129_);
v___x_3176_ = v___x_3173_;
goto v_reusejp_3175_;
}
else
{
lean_object* v_reuseFailAlloc_3178_; 
v_reuseFailAlloc_3178_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3178_, 0, v_n_3129_);
lean_ctor_set(v_reuseFailAlloc_3178_, 1, v_imported_3169_);
lean_ctor_set(v_reuseFailAlloc_3178_, 2, v_ctx_3170_);
lean_ctor_set(v_reuseFailAlloc_3178_, 3, v_scopes_3171_);
v___x_3176_ = v_reuseFailAlloc_3178_;
goto v_reusejp_3175_;
}
v_reusejp_3175_:
{
lean_object* v___x_3177_; 
v___x_3177_ = l_Lean_MacroScopesView_review(v___x_3176_);
v___y_3160_ = v___x_3177_;
goto v___jp_3159_;
}
}
}
else
{
lean_dec(v_view_x3f_3128_);
v___y_3160_ = v_n_3129_;
goto v___jp_3159_;
}
v___jp_3159_:
{
lean_object* v___f_3161_; lean_object* v___f_3162_; lean_object* v___f_3163_; lean_object* v___f_3164_; uint8_t v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; 
lean_inc_n(v___y_3160_, 2);
lean_inc_n(v_toPure_3149_, 3);
v___f_3161_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3161_, 0, v_toPure_3149_);
lean_closure_set(v___f_3161_, 1, v___y_3160_);
lean_inc_n(v_toBind_3148_, 3);
v___f_3162_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_3162_, 0, v_toPure_3149_);
lean_closure_set(v___f_3162_, 1, v_toBind_3148_);
lean_closure_set(v___f_3162_, 2, v___f_3161_);
v___f_3163_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3___boxed), 7, 6);
lean_closure_set(v___f_3163_, 0, v_toPure_3149_);
lean_closure_set(v___f_3163_, 1, v_filter_3127_);
lean_closure_set(v___f_3163_, 2, v___y_3160_);
lean_closure_set(v___f_3163_, 3, v_toBind_3148_);
lean_closure_set(v___f_3163_, 4, v___f_3151_);
lean_closure_set(v___f_3163_, 5, v___f_3162_);
v___f_3164_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4___boxed), 5, 4);
lean_closure_set(v___f_3164_, 0, v_toPure_3149_);
lean_closure_set(v___f_3164_, 1, v_n_u2080_3126_);
lean_closure_set(v___f_3164_, 2, v_toBind_3148_);
lean_closure_set(v___f_3164_, 3, v___f_3163_);
v___x_3165_ = 0;
v___x_3166_ = l_Lean_resolveGlobalName___redArg(v___x_3139_, v___x_3141_, v___x_3155_, v___x_3156_, v___x_3157_, v___f_3158_, v___y_3160_, v___x_3165_);
v___x_3167_ = lean_apply_4(v_toBind_3148_, lean_box(0), lean_box(0), v___x_3166_, v___f_3164_);
return v___x_3167_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve(lean_object* v_m_3183_, lean_object* v_inst_3184_, lean_object* v_inst_3185_, lean_object* v_inst_3186_, lean_object* v_inst_3187_, lean_object* v_inst_3188_, lean_object* v_inst_3189_, lean_object* v_n_u2080_3190_, lean_object* v_filter_3191_, lean_object* v_view_x3f_3192_, lean_object* v_n_3193_){
_start:
{
lean_object* v___x_3194_; 
v___x_3194_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3184_, v_inst_3185_, v_inst_3186_, v_inst_3187_, v_inst_3188_, v_inst_3189_, v_n_u2080_3190_, v_filter_3191_, v_view_x3f_3192_, v_n_3193_);
return v___x_3194_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__0(lean_object* v_toPure_3195_, lean_object* v_____do__lift_3196_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3196_))
{
lean_object* v_val_3199_; lean_object* v___x_3201_; uint8_t v_isShared_3202_; uint8_t v_isSharedCheck_3207_; 
v_val_3199_ = lean_ctor_get(v_____do__lift_3196_, 0);
v_isSharedCheck_3207_ = !lean_is_exclusive(v_____do__lift_3196_);
if (v_isSharedCheck_3207_ == 0)
{
v___x_3201_ = v_____do__lift_3196_;
v_isShared_3202_ = v_isSharedCheck_3207_;
goto v_resetjp_3200_;
}
else
{
lean_inc(v_val_3199_);
lean_dec(v_____do__lift_3196_);
v___x_3201_ = lean_box(0);
v_isShared_3202_ = v_isSharedCheck_3207_;
goto v_resetjp_3200_;
}
v_resetjp_3200_:
{
lean_object* v___x_3204_; 
if (v_isShared_3202_ == 0)
{
v___x_3204_ = v___x_3201_;
goto v_reusejp_3203_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v_val_3199_);
v___x_3204_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3203_;
}
v_reusejp_3203_:
{
lean_object* v___x_3205_; 
v___x_3205_ = lean_apply_2(v_toPure_3195_, lean_box(0), v___x_3204_);
return v___x_3205_;
}
}
}
else
{
lean_object* v___x_3197_; lean_object* v___x_3198_; 
v___x_3197_ = lean_box(0);
v___x_3198_ = lean_apply_2(v_toPure_3195_, lean_box(0), v___x_3197_);
return v___x_3198_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1(lean_object* v_toPure_3212_, lean_object* v_____x_3213_){
_start:
{
if (!lean_is_scalar(v_____x_3213_))
{
lean_object* v___x_3216_; 
v___x_3216_ = lean_apply_2(v_toPure_3212_, lean_box(0), v_____x_3213_);
return v___x_3216_;
}
else
{
lean_object* v___x_3214_; lean_object* v___x_3215_; 
v___x_3214_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__1));
v___x_3215_ = lean_apply_2(v_toPure_3212_, lean_box(0), v___x_3214_);
return v___x_3215_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__2(lean_object* v_toPure_3217_, lean_object* v_____do__lift_3218_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3218_))
{
lean_object* v_val_3221_; lean_object* v___x_3223_; uint8_t v_isShared_3224_; uint8_t v_isSharedCheck_3230_; 
v_val_3221_ = lean_ctor_get(v_____do__lift_3218_, 0);
v_isSharedCheck_3230_ = !lean_is_exclusive(v_____do__lift_3218_);
if (v_isSharedCheck_3230_ == 0)
{
v___x_3223_ = v_____do__lift_3218_;
v_isShared_3224_ = v_isSharedCheck_3230_;
goto v_resetjp_3222_;
}
else
{
lean_inc(v_val_3221_);
lean_dec(v_____do__lift_3218_);
v___x_3223_ = lean_box(0);
v_isShared_3224_ = v_isSharedCheck_3230_;
goto v_resetjp_3222_;
}
v_resetjp_3222_:
{
lean_object* v___x_3225_; lean_object* v___x_3227_; 
v___x_3225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3225_, 0, v_val_3221_);
if (v_isShared_3224_ == 0)
{
lean_ctor_set(v___x_3223_, 0, v___x_3225_);
v___x_3227_ = v___x_3223_;
goto v_reusejp_3226_;
}
else
{
lean_object* v_reuseFailAlloc_3229_; 
v_reuseFailAlloc_3229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3229_, 0, v___x_3225_);
v___x_3227_ = v_reuseFailAlloc_3229_;
goto v_reusejp_3226_;
}
v_reusejp_3226_:
{
lean_object* v___x_3228_; 
v___x_3228_ = lean_apply_2(v_toPure_3217_, lean_box(0), v___x_3227_);
return v___x_3228_;
}
}
}
else
{
lean_object* v___x_3219_; lean_object* v___x_3220_; 
v___x_3219_ = lean_box(0);
v___x_3220_ = lean_apply_2(v_toPure_3217_, lean_box(0), v___x_3219_);
return v___x_3220_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__3(lean_object* v_toPure_3231_, lean_object* v___x_3232_, lean_object* v_____do__lift_3233_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3233_))
{
lean_object* v_val_3235_; lean_object* v_fst_3236_; lean_object* v___x_3237_; 
lean_dec(v___x_3232_);
v_val_3235_ = lean_ctor_get(v_____do__lift_3233_, 0);
lean_inc(v_val_3235_);
lean_dec_ref_known(v_____do__lift_3233_, 1);
v_fst_3236_ = lean_ctor_get(v_val_3235_, 0);
lean_inc(v_fst_3236_);
lean_dec(v_val_3235_);
v___x_3237_ = lean_apply_2(v_toPure_3231_, lean_box(0), v_fst_3236_);
return v___x_3237_;
}
else
{
lean_object* v___x_3234_; 
v___x_3234_ = lean_apply_2(v_toPure_3231_, lean_box(0), v___x_3232_);
return v___x_3234_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__4(lean_object* v_toPure_3238_, lean_object* v_recur_3239_, lean_object* v_it_3240_, lean_object* v_____do__lift_3241_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3241_))
{
lean_object* v_val_3244_; lean_object* v___x_3246_; uint8_t v_isShared_3247_; uint8_t v_isSharedCheck_3255_; 
v_val_3244_ = lean_ctor_get(v_____do__lift_3241_, 0);
v_isSharedCheck_3255_ = !lean_is_exclusive(v_____do__lift_3241_);
if (v_isSharedCheck_3255_ == 0)
{
v___x_3246_ = v_____do__lift_3241_;
v_isShared_3247_ = v_isSharedCheck_3255_;
goto v_resetjp_3245_;
}
else
{
lean_inc(v_val_3244_);
lean_dec(v_____do__lift_3241_);
v___x_3246_ = lean_box(0);
v_isShared_3247_ = v_isSharedCheck_3255_;
goto v_resetjp_3245_;
}
v_resetjp_3245_:
{
if (lean_obj_tag(v_val_3244_) == 0)
{
lean_object* v_a_3248_; lean_object* v___x_3250_; 
lean_dec(v_it_3240_);
lean_dec(v_recur_3239_);
v_a_3248_ = lean_ctor_get(v_val_3244_, 0);
lean_inc(v_a_3248_);
lean_dec_ref_known(v_val_3244_, 1);
if (v_isShared_3247_ == 0)
{
lean_ctor_set(v___x_3246_, 0, v_a_3248_);
v___x_3250_ = v___x_3246_;
goto v_reusejp_3249_;
}
else
{
lean_object* v_reuseFailAlloc_3252_; 
v_reuseFailAlloc_3252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3252_, 0, v_a_3248_);
v___x_3250_ = v_reuseFailAlloc_3252_;
goto v_reusejp_3249_;
}
v_reusejp_3249_:
{
lean_object* v___x_3251_; 
v___x_3251_ = lean_apply_2(v_toPure_3238_, lean_box(0), v___x_3250_);
return v___x_3251_;
}
}
else
{
lean_object* v_a_3253_; lean_object* v___x_3254_; 
lean_del_object(v___x_3246_);
lean_dec(v_toPure_3238_);
v_a_3253_ = lean_ctor_get(v_val_3244_, 0);
lean_inc(v_a_3253_);
lean_dec_ref_known(v_val_3244_, 1);
v___x_3254_ = lean_apply_4(v_recur_3239_, v_it_3240_, v_a_3253_, lean_box(0), lean_box(0));
return v___x_3254_;
}
}
}
else
{
lean_object* v___x_3242_; lean_object* v___x_3243_; 
lean_dec(v_it_3240_);
lean_dec(v_recur_3239_);
v___x_3242_ = lean_box(0);
v___x_3243_ = lean_apply_2(v_toPure_3238_, lean_box(0), v___x_3242_);
return v___x_3243_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__5(lean_object* v_toPure_3256_, lean_object* v___x_3257_, lean_object* v___x_3258_, lean_object* v_____do__lift_3259_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3259_))
{
lean_object* v_val_3262_; lean_object* v___x_3264_; uint8_t v_isShared_3265_; uint8_t v_isSharedCheck_3293_; 
v_val_3262_ = lean_ctor_get(v_____do__lift_3259_, 0);
v_isSharedCheck_3293_ = !lean_is_exclusive(v_____do__lift_3259_);
if (v_isSharedCheck_3293_ == 0)
{
v___x_3264_ = v_____do__lift_3259_;
v_isShared_3265_ = v_isSharedCheck_3293_;
goto v_resetjp_3263_;
}
else
{
lean_inc(v_val_3262_);
lean_dec(v_____do__lift_3259_);
v___x_3264_ = lean_box(0);
v_isShared_3265_ = v_isSharedCheck_3293_;
goto v_resetjp_3263_;
}
v_resetjp_3263_:
{
if (lean_obj_tag(v_val_3262_) == 0)
{
lean_object* v_a_3266_; lean_object* v___x_3268_; uint8_t v_isShared_3269_; uint8_t v_isSharedCheck_3279_; 
lean_dec(v___x_3258_);
v_a_3266_ = lean_ctor_get(v_val_3262_, 0);
v_isSharedCheck_3279_ = !lean_is_exclusive(v_val_3262_);
if (v_isSharedCheck_3279_ == 0)
{
v___x_3268_ = v_val_3262_;
v_isShared_3269_ = v_isSharedCheck_3279_;
goto v_resetjp_3267_;
}
else
{
lean_inc(v_a_3266_);
lean_dec(v_val_3262_);
v___x_3268_ = lean_box(0);
v_isShared_3269_ = v_isSharedCheck_3279_;
goto v_resetjp_3267_;
}
v_resetjp_3267_:
{
lean_object* v___x_3271_; 
if (v_isShared_3265_ == 0)
{
lean_ctor_set(v___x_3264_, 0, v_a_3266_);
v___x_3271_ = v___x_3264_;
goto v_reusejp_3270_;
}
else
{
lean_object* v_reuseFailAlloc_3278_; 
v_reuseFailAlloc_3278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3278_, 0, v_a_3266_);
v___x_3271_ = v_reuseFailAlloc_3278_;
goto v_reusejp_3270_;
}
v_reusejp_3270_:
{
lean_object* v___x_3272_; lean_object* v___x_3274_; 
v___x_3272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3272_, 0, v___x_3271_);
lean_ctor_set(v___x_3272_, 1, v___x_3257_);
if (v_isShared_3269_ == 0)
{
lean_ctor_set(v___x_3268_, 0, v___x_3272_);
v___x_3274_ = v___x_3268_;
goto v_reusejp_3273_;
}
else
{
lean_object* v_reuseFailAlloc_3277_; 
v_reuseFailAlloc_3277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3277_, 0, v___x_3272_);
v___x_3274_ = v_reuseFailAlloc_3277_;
goto v_reusejp_3273_;
}
v_reusejp_3273_:
{
lean_object* v___x_3275_; lean_object* v___x_3276_; 
v___x_3275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3275_, 0, v___x_3274_);
v___x_3276_ = lean_apply_2(v_toPure_3256_, lean_box(0), v___x_3275_);
return v___x_3276_;
}
}
}
}
else
{
lean_object* v___x_3281_; uint8_t v_isShared_3282_; uint8_t v_isSharedCheck_3291_; 
v_isSharedCheck_3291_ = !lean_is_exclusive(v_val_3262_);
if (v_isSharedCheck_3291_ == 0)
{
lean_object* v_unused_3292_; 
v_unused_3292_ = lean_ctor_get(v_val_3262_, 0);
lean_dec(v_unused_3292_);
v___x_3281_ = v_val_3262_;
v_isShared_3282_ = v_isSharedCheck_3291_;
goto v_resetjp_3280_;
}
else
{
lean_dec(v_val_3262_);
v___x_3281_ = lean_box(0);
v_isShared_3282_ = v_isSharedCheck_3291_;
goto v_resetjp_3280_;
}
v_resetjp_3280_:
{
lean_object* v___x_3283_; lean_object* v___x_3285_; 
v___x_3283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3283_, 0, v___x_3258_);
lean_ctor_set(v___x_3283_, 1, v___x_3257_);
if (v_isShared_3282_ == 0)
{
lean_ctor_set(v___x_3281_, 0, v___x_3283_);
v___x_3285_ = v___x_3281_;
goto v_reusejp_3284_;
}
else
{
lean_object* v_reuseFailAlloc_3290_; 
v_reuseFailAlloc_3290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3290_, 0, v___x_3283_);
v___x_3285_ = v_reuseFailAlloc_3290_;
goto v_reusejp_3284_;
}
v_reusejp_3284_:
{
lean_object* v___x_3287_; 
if (v_isShared_3265_ == 0)
{
lean_ctor_set(v___x_3264_, 0, v___x_3285_);
v___x_3287_ = v___x_3264_;
goto v_reusejp_3286_;
}
else
{
lean_object* v_reuseFailAlloc_3289_; 
v_reuseFailAlloc_3289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3289_, 0, v___x_3285_);
v___x_3287_ = v_reuseFailAlloc_3289_;
goto v_reusejp_3286_;
}
v_reusejp_3286_:
{
lean_object* v___x_3288_; 
v___x_3288_ = lean_apply_2(v_toPure_3256_, lean_box(0), v___x_3287_);
return v___x_3288_;
}
}
}
}
}
}
else
{
lean_object* v___x_3260_; lean_object* v___x_3261_; 
lean_dec(v___x_3258_);
lean_dec(v___x_3257_);
v___x_3260_ = lean_box(0);
v___x_3261_ = lean_apply_2(v_toPure_3256_, lean_box(0), v___x_3260_);
return v___x_3261_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6(lean_object* v_toPure_3294_, lean_object* v___x_3295_, lean_object* v_inst_3296_, lean_object* v_inst_3297_, lean_object* v_inst_3298_, lean_object* v_inst_3299_, lean_object* v_inst_3300_, lean_object* v_inst_3301_, lean_object* v_n_u2080_3302_, lean_object* v_filter_3303_, lean_object* v_view_x3f_3304_, lean_object* v_toBind_3305_, lean_object* v___f_3306_, lean_object* v___f_3307_, lean_object* v___f_3308_, lean_object* v___x_3309_, lean_object* v_it_3310_, lean_object* v_acc_3311_, lean_object* v_hP_3312_, lean_object* v_recur_3313_){
_start:
{
lean_object* v_it_3315_; lean_object* v_out_3316_; 
switch(lean_obj_tag(v_it_3310_))
{
case 0:
{
lean_object* v___x_3327_; lean_object* v___x_3328_; 
lean_dec(v_recur_3313_);
lean_dec(v___x_3309_);
lean_dec(v___f_3308_);
lean_dec(v___f_3307_);
lean_dec(v___f_3306_);
lean_dec(v_toBind_3305_);
lean_dec(v_view_x3f_3304_);
lean_dec(v_filter_3303_);
lean_dec(v_n_u2080_3302_);
lean_dec(v_inst_3301_);
lean_dec_ref(v_inst_3300_);
lean_dec_ref(v_inst_3299_);
lean_dec_ref(v_inst_3298_);
lean_dec_ref(v_inst_3297_);
lean_dec_ref(v_inst_3296_);
lean_dec(v___x_3295_);
v___x_3327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3327_, 0, v_acc_3311_);
v___x_3328_ = lean_apply_2(v_toPure_3294_, lean_box(0), v___x_3327_);
return v___x_3328_;
}
case 1:
{
lean_object* v_pre_3329_; lean_object* v_str_3330_; lean_object* v___x_3331_; 
v_pre_3329_ = lean_ctor_get(v_it_3310_, 0);
lean_inc(v_pre_3329_);
v_str_3330_ = lean_ctor_get(v_it_3310_, 1);
lean_inc_ref(v_str_3330_);
lean_dec_ref_known(v_it_3310_, 2);
v___x_3331_ = l_Lean_Name_str___override(v___x_3309_, v_str_3330_);
v_it_3315_ = v_pre_3329_;
v_out_3316_ = v___x_3331_;
goto v___jp_3314_;
}
case 2:
{
lean_object* v_pre_3332_; lean_object* v_i_3333_; lean_object* v___x_3334_; 
v_pre_3332_ = lean_ctor_get(v_it_3310_, 0);
lean_inc(v_pre_3332_);
v_i_3333_ = lean_ctor_get(v_it_3310_, 1);
lean_inc(v_i_3333_);
lean_dec_ref_known(v_it_3310_, 2);
v___x_3334_ = l_Lean_Name_num___override(v___x_3309_, v_i_3333_);
v_it_3315_ = v_pre_3332_;
v_out_3316_ = v___x_3334_;
goto v___jp_3314_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3314_:
{
lean_object* v_snd_3317_; lean_object* v___f_3318_; lean_object* v___x_3319_; lean_object* v___f_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; 
v_snd_3317_ = lean_ctor_get(v_acc_3311_, 1);
lean_inc(v_snd_3317_);
lean_dec_ref(v_acc_3311_);
lean_inc(v_toPure_3294_);
v___f_3318_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__4), 4, 3);
lean_closure_set(v___f_3318_, 0, v_toPure_3294_);
lean_closure_set(v___f_3318_, 1, v_recur_3313_);
lean_closure_set(v___f_3318_, 2, v_it_3315_);
v___x_3319_ = l_Lean_Name_appendCore(v_out_3316_, v_snd_3317_);
lean_dec(v_out_3316_);
lean_inc(v___x_3319_);
v___f_3320_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__5), 4, 3);
lean_closure_set(v___f_3320_, 0, v_toPure_3294_);
lean_closure_set(v___f_3320_, 1, v___x_3319_);
lean_closure_set(v___f_3320_, 2, v___x_3295_);
v___x_3321_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3296_, v_inst_3297_, v_inst_3298_, v_inst_3299_, v_inst_3300_, v_inst_3301_, v_n_u2080_3302_, v_filter_3303_, v_view_x3f_3304_, v___x_3319_);
lean_inc_n(v_toBind_3305_, 4);
v___x_3322_ = lean_apply_4(v_toBind_3305_, lean_box(0), lean_box(0), v___x_3321_, v___f_3306_);
v___x_3323_ = lean_apply_4(v_toBind_3305_, lean_box(0), lean_box(0), v___x_3322_, v___f_3307_);
v___x_3324_ = lean_apply_4(v_toBind_3305_, lean_box(0), lean_box(0), v___x_3323_, v___f_3320_);
v___x_3325_ = lean_apply_4(v_toBind_3305_, lean_box(0), lean_box(0), v___x_3324_, v___f_3308_);
v___x_3326_ = lean_apply_4(v_toBind_3305_, lean_box(0), lean_box(0), v___x_3325_, v___f_3318_);
return v___x_3326_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6___boxed(lean_object** _args){
lean_object* v_toPure_3335_ = _args[0];
lean_object* v___x_3336_ = _args[1];
lean_object* v_inst_3337_ = _args[2];
lean_object* v_inst_3338_ = _args[3];
lean_object* v_inst_3339_ = _args[4];
lean_object* v_inst_3340_ = _args[5];
lean_object* v_inst_3341_ = _args[6];
lean_object* v_inst_3342_ = _args[7];
lean_object* v_n_u2080_3343_ = _args[8];
lean_object* v_filter_3344_ = _args[9];
lean_object* v_view_x3f_3345_ = _args[10];
lean_object* v_toBind_3346_ = _args[11];
lean_object* v___f_3347_ = _args[12];
lean_object* v___f_3348_ = _args[13];
lean_object* v___f_3349_ = _args[14];
lean_object* v___x_3350_ = _args[15];
lean_object* v_it_3351_ = _args[16];
lean_object* v_acc_3352_ = _args[17];
lean_object* v_hP_3353_ = _args[18];
lean_object* v_recur_3354_ = _args[19];
_start:
{
lean_object* v_res_3355_; 
v_res_3355_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6(v_toPure_3335_, v___x_3336_, v_inst_3337_, v_inst_3338_, v_inst_3339_, v_inst_3340_, v_inst_3341_, v_inst_3342_, v_n_u2080_3343_, v_filter_3344_, v_view_x3f_3345_, v_toBind_3346_, v___f_3347_, v___f_3348_, v___f_3349_, v___x_3350_, v_it_3351_, v_acc_3352_, v_hP_3353_, v_recur_3354_);
return v_res_3355_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7(lean_object* v_toPure_3359_, lean_object* v_n_3360_, lean_object* v_inst_3361_, lean_object* v_inst_3362_, lean_object* v_inst_3363_, lean_object* v_inst_3364_, lean_object* v_inst_3365_, lean_object* v_inst_3366_, lean_object* v_n_u2080_3367_, lean_object* v_filter_3368_, lean_object* v_view_x3f_3369_, lean_object* v_toBind_3370_, lean_object* v___f_3371_, lean_object* v___f_3372_, lean_object* v___f_3373_, lean_object* v_____do__lift_3374_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3374_))
{
lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___f_3381_; lean_object* v___f_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; 
v___x_3377_ = l_Lean_privateToUserName(v_n_3360_);
v___x_3378_ = lean_box(0);
v___x_3379_ = l_Lean_Name_revIter(v___x_3377_);
lean_dec(v___x_3377_);
v___x_3380_ = lean_box(0);
lean_inc(v_toPure_3359_);
v___f_3381_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__3), 3, 2);
lean_closure_set(v___f_3381_, 0, v_toPure_3359_);
lean_closure_set(v___f_3381_, 1, v___x_3380_);
lean_inc(v_toBind_3370_);
v___f_3382_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6___boxed), 20, 16);
lean_closure_set(v___f_3382_, 0, v_toPure_3359_);
lean_closure_set(v___f_3382_, 1, v___x_3380_);
lean_closure_set(v___f_3382_, 2, v_inst_3361_);
lean_closure_set(v___f_3382_, 3, v_inst_3362_);
lean_closure_set(v___f_3382_, 4, v_inst_3363_);
lean_closure_set(v___f_3382_, 5, v_inst_3364_);
lean_closure_set(v___f_3382_, 6, v_inst_3365_);
lean_closure_set(v___f_3382_, 7, v_inst_3366_);
lean_closure_set(v___f_3382_, 8, v_n_u2080_3367_);
lean_closure_set(v___f_3382_, 9, v_filter_3368_);
lean_closure_set(v___f_3382_, 10, v_view_x3f_3369_);
lean_closure_set(v___f_3382_, 11, v_toBind_3370_);
lean_closure_set(v___f_3382_, 12, v___f_3371_);
lean_closure_set(v___f_3382_, 13, v___f_3372_);
lean_closure_set(v___f_3382_, 14, v___f_3373_);
lean_closure_set(v___f_3382_, 15, v___x_3378_);
v___x_3383_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___closed__0));
v___x_3384_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_3382_, v___x_3379_, v___x_3383_, lean_box(0));
v___x_3385_ = lean_apply_4(v_toBind_3370_, lean_box(0), lean_box(0), v___x_3384_, v___f_3381_);
return v___x_3385_;
}
else
{
lean_object* v___x_3375_; lean_object* v___x_3376_; 
lean_dec(v___f_3373_);
lean_dec(v___f_3372_);
lean_dec(v___f_3371_);
lean_dec(v_toBind_3370_);
lean_dec(v_view_x3f_3369_);
lean_dec(v_filter_3368_);
lean_dec(v_n_u2080_3367_);
lean_dec(v_inst_3366_);
lean_dec_ref(v_inst_3365_);
lean_dec_ref(v_inst_3364_);
lean_dec_ref(v_inst_3363_);
lean_dec_ref(v_inst_3362_);
lean_dec_ref(v_inst_3361_);
lean_dec(v_n_3360_);
v___x_3375_ = lean_box(0);
v___x_3376_ = lean_apply_2(v_toPure_3359_, lean_box(0), v___x_3375_);
return v___x_3376_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___boxed(lean_object* v_toPure_3386_, lean_object* v_n_3387_, lean_object* v_inst_3388_, lean_object* v_inst_3389_, lean_object* v_inst_3390_, lean_object* v_inst_3391_, lean_object* v_inst_3392_, lean_object* v_inst_3393_, lean_object* v_n_u2080_3394_, lean_object* v_filter_3395_, lean_object* v_view_x3f_3396_, lean_object* v_toBind_3397_, lean_object* v___f_3398_, lean_object* v___f_3399_, lean_object* v___f_3400_, lean_object* v_____do__lift_3401_){
_start:
{
lean_object* v_res_3402_; 
v_res_3402_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7(v_toPure_3386_, v_n_3387_, v_inst_3388_, v_inst_3389_, v_inst_3390_, v_inst_3391_, v_inst_3392_, v_inst_3393_, v_n_u2080_3394_, v_filter_3395_, v_view_x3f_3396_, v_toBind_3397_, v___f_3398_, v___f_3399_, v___f_3400_, v_____do__lift_3401_);
lean_dec(v_____do__lift_3401_);
return v_res_3402_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(lean_object* v_inst_3403_, lean_object* v_inst_3404_, lean_object* v_inst_3405_, lean_object* v_inst_3406_, lean_object* v_inst_3407_, lean_object* v_inst_3408_, lean_object* v_n_u2080_3409_, lean_object* v_filter_3410_, lean_object* v_view_x3f_3411_, lean_object* v_n_3412_){
_start:
{
lean_object* v___y_3414_; uint8_t v___x_3423_; 
v___x_3423_ = l_Lean_Name_hasMacroScopes(v_n_3412_);
if (v___x_3423_ == 0)
{
lean_object* v_toApplicative_3424_; lean_object* v_toPure_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; 
v_toApplicative_3424_ = lean_ctor_get(v_inst_3403_, 0);
v_toPure_3425_ = lean_ctor_get(v_toApplicative_3424_, 1);
v___x_3426_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0));
lean_inc(v_toPure_3425_);
v___x_3427_ = lean_apply_2(v_toPure_3425_, lean_box(0), v___x_3426_);
v___y_3414_ = v___x_3427_;
goto v___jp_3413_;
}
else
{
lean_object* v_toApplicative_3428_; lean_object* v_toPure_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; 
v_toApplicative_3428_ = lean_ctor_get(v_inst_3403_, 0);
v_toPure_3429_ = lean_ctor_get(v_toApplicative_3428_, 1);
v___x_3430_ = lean_box(0);
lean_inc(v_toPure_3429_);
v___x_3431_ = lean_apply_2(v_toPure_3429_, lean_box(0), v___x_3430_);
v___y_3414_ = v___x_3431_;
goto v___jp_3413_;
}
v___jp_3413_:
{
lean_object* v_toApplicative_3415_; lean_object* v_toBind_3416_; lean_object* v_toPure_3417_; lean_object* v___f_3418_; lean_object* v___f_3419_; lean_object* v___f_3420_; lean_object* v___f_3421_; lean_object* v___x_3422_; 
v_toApplicative_3415_ = lean_ctor_get(v_inst_3403_, 0);
v_toBind_3416_ = lean_ctor_get(v_inst_3403_, 1);
lean_inc_n(v_toBind_3416_, 2);
v_toPure_3417_ = lean_ctor_get(v_toApplicative_3415_, 1);
lean_inc_n(v_toPure_3417_, 4);
v___f_3418_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3418_, 0, v_toPure_3417_);
v___f_3419_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1), 2, 1);
lean_closure_set(v___f_3419_, 0, v_toPure_3417_);
v___f_3420_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3420_, 0, v_toPure_3417_);
v___f_3421_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___boxed), 16, 15);
lean_closure_set(v___f_3421_, 0, v_toPure_3417_);
lean_closure_set(v___f_3421_, 1, v_n_3412_);
lean_closure_set(v___f_3421_, 2, v_inst_3403_);
lean_closure_set(v___f_3421_, 3, v_inst_3404_);
lean_closure_set(v___f_3421_, 4, v_inst_3405_);
lean_closure_set(v___f_3421_, 5, v_inst_3406_);
lean_closure_set(v___f_3421_, 6, v_inst_3407_);
lean_closure_set(v___f_3421_, 7, v_inst_3408_);
lean_closure_set(v___f_3421_, 8, v_n_u2080_3409_);
lean_closure_set(v___f_3421_, 9, v_filter_3410_);
lean_closure_set(v___f_3421_, 10, v_view_x3f_3411_);
lean_closure_set(v___f_3421_, 11, v_toBind_3416_);
lean_closure_set(v___f_3421_, 12, v___f_3420_);
lean_closure_set(v___f_3421_, 13, v___f_3419_);
lean_closure_set(v___f_3421_, 14, v___f_3418_);
v___x_3422_ = lean_apply_4(v_toBind_3416_, lean_box(0), lean_box(0), v___y_3414_, v___f_3421_);
return v___x_3422_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore(lean_object* v_m_3432_, lean_object* v_inst_3433_, lean_object* v_inst_3434_, lean_object* v_inst_3435_, lean_object* v_inst_3436_, lean_object* v_inst_3437_, lean_object* v_inst_3438_, lean_object* v_n_u2080_3439_, lean_object* v_filter_3440_, lean_object* v_view_x3f_3441_, lean_object* v_n_3442_){
_start:
{
lean_object* v___x_3443_; 
v___x_3443_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(v_inst_3433_, v_inst_3434_, v_inst_3435_, v_inst_3436_, v_inst_3437_, v_inst_3438_, v_n_u2080_3439_, v_filter_3440_, v_view_x3f_3441_, v_n_3442_);
return v___x_3443_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__0(lean_object* v_n_u2081_3444_, lean_object* v_x1_3445_, lean_object* v_x2_3446_){
_start:
{
lean_object* v___x_3447_; lean_object* v___x_3448_; uint8_t v___x_3449_; 
v___x_3447_ = l_Lean_Name_getPrefix(v_x2_3446_);
v___x_3448_ = l_Lean_Name_getPrefix(v_n_u2081_3444_);
v___x_3449_ = l_Lean_Name_isPrefixOf(v___x_3447_, v___x_3448_);
lean_dec(v___x_3448_);
lean_dec(v___x_3447_);
if (v___x_3449_ == 0)
{
lean_dec(v_x2_3446_);
return v_x1_3445_;
}
else
{
lean_object* v___x_3450_; 
v___x_3450_ = lean_array_push(v_x1_3445_, v_x2_3446_);
return v___x_3450_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__0___boxed(lean_object* v_n_u2081_3451_, lean_object* v_x1_3452_, lean_object* v_x2_3453_){
_start:
{
lean_object* v_res_3454_; 
v_res_3454_ = l_Lean_unresolveNameGlobal_x3f___redArg___lam__0(v_n_u2081_3451_, v_x1_3452_, v_x2_3453_);
lean_dec(v_n_u2081_3451_);
return v_res_3454_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__1(lean_object* v_view_3455_, lean_object* v_n_u2081_3456_, lean_object* v_inst_3457_, lean_object* v_inst_3458_, lean_object* v_inst_3459_, lean_object* v_inst_3460_, lean_object* v_inst_3461_, lean_object* v_inst_3462_, lean_object* v_n_u2080_3463_, lean_object* v_filter_3464_, lean_object* v_toPure_3465_, lean_object* v_____do__lift_3466_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3466_))
{
lean_object* v___x_3471_; 
lean_dec(v_filter_3464_);
lean_dec(v_n_u2080_3463_);
lean_dec(v_inst_3462_);
lean_dec_ref(v_inst_3461_);
lean_dec_ref(v_inst_3460_);
lean_dec_ref(v_inst_3459_);
lean_dec_ref(v_inst_3458_);
lean_dec_ref(v_inst_3457_);
lean_dec(v_n_u2081_3456_);
lean_dec_ref(v_view_3455_);
v___x_3471_ = lean_apply_2(v_toPure_3465_, lean_box(0), v_____do__lift_3466_);
return v___x_3471_;
}
else
{
lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; 
lean_dec(v_toPure_3465_);
v___x_3467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3467_, 0, v_view_3455_);
v___x_3468_ = l_Lean_rootNamespace;
v___x_3469_ = l_Lean_Name_append(v___x_3468_, v_n_u2081_3456_);
v___x_3470_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(v_inst_3457_, v_inst_3458_, v_inst_3459_, v_inst_3460_, v_inst_3461_, v_inst_3462_, v_n_u2080_3463_, v_filter_3464_, v___x_3467_, v___x_3469_);
return v___x_3470_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__2(lean_object* v_toPure_3472_, lean_object* v_inst_3473_, lean_object* v_inst_3474_, lean_object* v_inst_3475_, lean_object* v_inst_3476_, lean_object* v_inst_3477_, lean_object* v_inst_3478_, lean_object* v_n_u2080_3479_, lean_object* v_filter_3480_, lean_object* v___x_3481_, lean_object* v_toBind_3482_, lean_object* v___f_3483_, uint8_t v_allowHorizAliases_3484_, lean_object* v___f_3485_, lean_object* v_____do__lift_3486_){
_start:
{
lean_object* v_aliases_3488_; 
if (!lean_is_scalar(v_____do__lift_3486_))
{
lean_object* v_val_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; 
lean_dec(v_toPure_3472_);
v_val_3496_ = lean_ctor_get(v_____do__lift_3486_, 0);
lean_inc(v_n_u2080_3479_);
v___x_3497_ = l_Lean_getRevAliases(v_val_3496_, v_n_u2080_3479_);
v___x_3498_ = lean_array_mk(v___x_3497_);
if (v_allowHorizAliases_3484_ == 0)
{
lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___x_3502_; uint8_t v___x_3503_; 
v___x_3499_ = lean_unsigned_to_nat(0u);
v___x_3500_ = lean_array_get_size(v___x_3498_);
v___x_3501_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__1));
v___x_3502_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9));
v___x_3503_ = lean_nat_dec_lt(v___x_3499_, v___x_3500_);
if (v___x_3503_ == 0)
{
lean_dec_ref(v___x_3498_);
lean_dec_ref(v___f_3485_);
v_aliases_3488_ = v___x_3501_;
goto v___jp_3487_;
}
else
{
size_t v___x_3504_; size_t v___x_3505_; lean_object* v___x_3506_; 
v___x_3504_ = ((size_t)0ULL);
v___x_3505_ = lean_usize_of_nat(v___x_3500_);
v___x_3506_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3502_, v___f_3485_, v___x_3498_, v___x_3504_, v___x_3505_, v___x_3501_);
v_aliases_3488_ = v___x_3506_;
goto v___jp_3487_;
}
}
else
{
lean_dec_ref(v___f_3485_);
v_aliases_3488_ = v___x_3498_;
goto v___jp_3487_;
}
}
else
{
lean_object* v___x_3494_; lean_object* v___x_3495_; 
lean_dec_ref(v___f_3485_);
lean_dec(v___f_3483_);
lean_dec(v_toBind_3482_);
lean_dec_ref(v___x_3481_);
lean_dec(v_filter_3480_);
lean_dec(v_n_u2080_3479_);
lean_dec(v_inst_3478_);
lean_dec_ref(v_inst_3477_);
lean_dec_ref(v_inst_3476_);
lean_dec_ref(v_inst_3475_);
lean_dec_ref(v_inst_3474_);
lean_dec_ref(v_inst_3473_);
v___x_3494_ = lean_box(0);
v___x_3495_ = lean_apply_2(v_toPure_3472_, lean_box(0), v___x_3494_);
return v___x_3495_;
}
v___jp_3487_:
{
lean_object* v___x_3489_; lean_object* v___x_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; 
v___x_3489_ = lean_box(0);
v___x_3490_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore), 11, 10);
lean_closure_set(v___x_3490_, 0, lean_box(0));
lean_closure_set(v___x_3490_, 1, v_inst_3473_);
lean_closure_set(v___x_3490_, 2, v_inst_3474_);
lean_closure_set(v___x_3490_, 3, v_inst_3475_);
lean_closure_set(v___x_3490_, 4, v_inst_3476_);
lean_closure_set(v___x_3490_, 5, v_inst_3477_);
lean_closure_set(v___x_3490_, 6, v_inst_3478_);
lean_closure_set(v___x_3490_, 7, v_n_u2080_3479_);
lean_closure_set(v___x_3490_, 8, v_filter_3480_);
lean_closure_set(v___x_3490_, 9, v___x_3489_);
v___x_3491_ = lean_unsigned_to_nat(0u);
v___x_3492_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_box(0), lean_box(0), lean_box(0), v___x_3481_, v___x_3490_, v_aliases_3488_, v___x_3491_);
v___x_3493_ = lean_apply_4(v_toBind_3482_, lean_box(0), lean_box(0), v___x_3492_, v___f_3483_);
return v___x_3493_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__2___boxed(lean_object* v_toPure_3507_, lean_object* v_inst_3508_, lean_object* v_inst_3509_, lean_object* v_inst_3510_, lean_object* v_inst_3511_, lean_object* v_inst_3512_, lean_object* v_inst_3513_, lean_object* v_n_u2080_3514_, lean_object* v_filter_3515_, lean_object* v___x_3516_, lean_object* v_toBind_3517_, lean_object* v___f_3518_, lean_object* v_allowHorizAliases_3519_, lean_object* v___f_3520_, lean_object* v_____do__lift_3521_){
_start:
{
uint8_t v_allowHorizAliases_boxed_3522_; lean_object* v_res_3523_; 
v_allowHorizAliases_boxed_3522_ = lean_unbox(v_allowHorizAliases_3519_);
v_res_3523_ = l_Lean_unresolveNameGlobal_x3f___redArg___lam__2(v_toPure_3507_, v_inst_3508_, v_inst_3509_, v_inst_3510_, v_inst_3511_, v_inst_3512_, v_inst_3513_, v_n_u2080_3514_, v_filter_3515_, v___x_3516_, v_toBind_3517_, v___f_3518_, v_allowHorizAliases_boxed_3522_, v___f_3520_, v_____do__lift_3521_);
lean_dec(v_____do__lift_3521_);
return v_res_3523_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__3(lean_object* v_toPure_3524_, lean_object* v_____do__lift_3525_){
_start:
{
lean_object* v___x_3526_; lean_object* v___x_3527_; 
v___x_3526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3526_, 0, v_____do__lift_3525_);
v___x_3527_ = lean_apply_2(v_toPure_3524_, lean_box(0), v___x_3526_);
return v___x_3527_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__4(lean_object* v_n_u2081_3528_, lean_object* v_inst_3529_, lean_object* v_inst_3530_, lean_object* v_inst_3531_, lean_object* v_inst_3532_, lean_object* v_inst_3533_, lean_object* v_inst_3534_, lean_object* v_n_u2080_3535_, lean_object* v_filter_3536_, lean_object* v___x_3537_, lean_object* v_toPure_3538_, lean_object* v_____do__lift_3539_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3539_))
{
lean_object* v___x_3543_; 
lean_dec(v___x_3537_);
lean_dec(v_filter_3536_);
lean_dec(v_n_u2080_3535_);
lean_dec(v_inst_3534_);
lean_dec_ref(v_inst_3533_);
lean_dec_ref(v_inst_3532_);
lean_dec_ref(v_inst_3531_);
lean_dec_ref(v_inst_3530_);
lean_dec_ref(v_inst_3529_);
lean_dec(v_n_u2081_3528_);
v___x_3543_ = lean_apply_2(v_toPure_3538_, lean_box(0), v_____do__lift_3539_);
return v___x_3543_;
}
else
{
lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; 
lean_dec(v_toPure_3538_);
v___x_3540_ = l_Lean_rootNamespace;
v___x_3541_ = l_Lean_Name_append(v___x_3540_, v_n_u2081_3528_);
v___x_3542_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3529_, v_inst_3530_, v_inst_3531_, v_inst_3532_, v_inst_3533_, v_inst_3534_, v_n_u2080_3535_, v_filter_3536_, v___x_3537_, v___x_3541_);
return v___x_3542_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg(lean_object* v_inst_3544_, lean_object* v_inst_3545_, lean_object* v_inst_3546_, lean_object* v_inst_3547_, lean_object* v_inst_3548_, lean_object* v_inst_3549_, lean_object* v_n_u2080_3550_, uint8_t v_fullNames_3551_, uint8_t v_allowHorizAliases_3552_, lean_object* v_filter_3553_){
_start:
{
lean_object* v_view_3554_; lean_object* v_name_3555_; lean_object* v_n_u2081_3556_; lean_object* v___x_3557_; 
lean_inc(v_n_u2080_3550_);
v_view_3554_ = l_Lean_extractMacroScopes(v_n_u2080_3550_);
v_name_3555_ = lean_ctor_get(v_view_3554_, 0);
lean_inc(v_name_3555_);
v_n_u2081_3556_ = l_Lean_privateToUserName(v_name_3555_);
lean_inc_ref(v_inst_3544_);
v___x_3557_ = l_OptionT_instAlternative___redArg(v_inst_3544_);
if (v_fullNames_3551_ == 0)
{
lean_object* v_toApplicative_3558_; lean_object* v_getEnv_3559_; lean_object* v_toBind_3560_; lean_object* v_toPure_3561_; lean_object* v___f_3562_; lean_object* v___f_3563_; lean_object* v___x_3564_; lean_object* v___f_3565_; lean_object* v___f_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; 
v_toApplicative_3558_ = lean_ctor_get(v_inst_3544_, 0);
v_getEnv_3559_ = lean_ctor_get(v_inst_3546_, 0);
lean_inc(v_getEnv_3559_);
v_toBind_3560_ = lean_ctor_get(v_inst_3544_, 1);
lean_inc_n(v_toBind_3560_, 3);
v_toPure_3561_ = lean_ctor_get(v_toApplicative_3558_, 1);
lean_inc_n(v_toPure_3561_, 3);
lean_inc(v_n_u2081_3556_);
v___f_3562_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3562_, 0, v_n_u2081_3556_);
lean_inc(v_filter_3553_);
lean_inc(v_n_u2080_3550_);
lean_inc(v_inst_3549_);
lean_inc_ref(v_inst_3548_);
lean_inc_ref(v_inst_3547_);
lean_inc_ref(v_inst_3546_);
lean_inc_ref(v_inst_3545_);
lean_inc_ref(v_inst_3544_);
v___f_3563_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__1), 12, 11);
lean_closure_set(v___f_3563_, 0, v_view_3554_);
lean_closure_set(v___f_3563_, 1, v_n_u2081_3556_);
lean_closure_set(v___f_3563_, 2, v_inst_3544_);
lean_closure_set(v___f_3563_, 3, v_inst_3545_);
lean_closure_set(v___f_3563_, 4, v_inst_3546_);
lean_closure_set(v___f_3563_, 5, v_inst_3547_);
lean_closure_set(v___f_3563_, 6, v_inst_3548_);
lean_closure_set(v___f_3563_, 7, v_inst_3549_);
lean_closure_set(v___f_3563_, 8, v_n_u2080_3550_);
lean_closure_set(v___f_3563_, 9, v_filter_3553_);
lean_closure_set(v___f_3563_, 10, v_toPure_3561_);
v___x_3564_ = lean_box(v_allowHorizAliases_3552_);
v___f_3565_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__2___boxed), 15, 14);
lean_closure_set(v___f_3565_, 0, v_toPure_3561_);
lean_closure_set(v___f_3565_, 1, v_inst_3544_);
lean_closure_set(v___f_3565_, 2, v_inst_3545_);
lean_closure_set(v___f_3565_, 3, v_inst_3546_);
lean_closure_set(v___f_3565_, 4, v_inst_3547_);
lean_closure_set(v___f_3565_, 5, v_inst_3548_);
lean_closure_set(v___f_3565_, 6, v_inst_3549_);
lean_closure_set(v___f_3565_, 7, v_n_u2080_3550_);
lean_closure_set(v___f_3565_, 8, v_filter_3553_);
lean_closure_set(v___f_3565_, 9, v___x_3557_);
lean_closure_set(v___f_3565_, 10, v_toBind_3560_);
lean_closure_set(v___f_3565_, 11, v___f_3563_);
lean_closure_set(v___f_3565_, 12, v___x_3564_);
lean_closure_set(v___f_3565_, 13, v___f_3562_);
v___f_3566_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3566_, 0, v_toPure_3561_);
v___x_3567_ = lean_apply_4(v_toBind_3560_, lean_box(0), lean_box(0), v_getEnv_3559_, v___f_3566_);
v___x_3568_ = lean_apply_4(v_toBind_3560_, lean_box(0), lean_box(0), v___x_3567_, v___f_3565_);
return v___x_3568_;
}
else
{
lean_object* v_toApplicative_3569_; lean_object* v_toBind_3570_; lean_object* v_toPure_3571_; lean_object* v___x_3572_; lean_object* v___x_3573_; lean_object* v___f_3574_; lean_object* v___x_3575_; 
lean_dec_ref(v___x_3557_);
v_toApplicative_3569_ = lean_ctor_get(v_inst_3544_, 0);
v_toBind_3570_ = lean_ctor_get(v_inst_3544_, 1);
lean_inc(v_toBind_3570_);
v_toPure_3571_ = lean_ctor_get(v_toApplicative_3569_, 1);
lean_inc(v_toPure_3571_);
v___x_3572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3572_, 0, v_view_3554_);
lean_inc(v_n_u2081_3556_);
lean_inc_ref(v___x_3572_);
lean_inc(v_filter_3553_);
lean_inc(v_n_u2080_3550_);
lean_inc(v_inst_3549_);
lean_inc_ref(v_inst_3548_);
lean_inc_ref(v_inst_3547_);
lean_inc_ref(v_inst_3546_);
lean_inc_ref(v_inst_3545_);
lean_inc_ref(v_inst_3544_);
v___x_3573_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3544_, v_inst_3545_, v_inst_3546_, v_inst_3547_, v_inst_3548_, v_inst_3549_, v_n_u2080_3550_, v_filter_3553_, v___x_3572_, v_n_u2081_3556_);
v___f_3574_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__4), 12, 11);
lean_closure_set(v___f_3574_, 0, v_n_u2081_3556_);
lean_closure_set(v___f_3574_, 1, v_inst_3544_);
lean_closure_set(v___f_3574_, 2, v_inst_3545_);
lean_closure_set(v___f_3574_, 3, v_inst_3546_);
lean_closure_set(v___f_3574_, 4, v_inst_3547_);
lean_closure_set(v___f_3574_, 5, v_inst_3548_);
lean_closure_set(v___f_3574_, 6, v_inst_3549_);
lean_closure_set(v___f_3574_, 7, v_n_u2080_3550_);
lean_closure_set(v___f_3574_, 8, v_filter_3553_);
lean_closure_set(v___f_3574_, 9, v___x_3572_);
lean_closure_set(v___f_3574_, 10, v_toPure_3571_);
v___x_3575_ = lean_apply_4(v_toBind_3570_, lean_box(0), lean_box(0), v___x_3573_, v___f_3574_);
return v___x_3575_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___boxed(lean_object* v_inst_3576_, lean_object* v_inst_3577_, lean_object* v_inst_3578_, lean_object* v_inst_3579_, lean_object* v_inst_3580_, lean_object* v_inst_3581_, lean_object* v_n_u2080_3582_, lean_object* v_fullNames_3583_, lean_object* v_allowHorizAliases_3584_, lean_object* v_filter_3585_){
_start:
{
uint8_t v_fullNames_boxed_3586_; uint8_t v_allowHorizAliases_boxed_3587_; lean_object* v_res_3588_; 
v_fullNames_boxed_3586_ = lean_unbox(v_fullNames_3583_);
v_allowHorizAliases_boxed_3587_ = lean_unbox(v_allowHorizAliases_3584_);
v_res_3588_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3576_, v_inst_3577_, v_inst_3578_, v_inst_3579_, v_inst_3580_, v_inst_3581_, v_n_u2080_3582_, v_fullNames_boxed_3586_, v_allowHorizAliases_boxed_3587_, v_filter_3585_);
return v_res_3588_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f(lean_object* v_m_3589_, lean_object* v_inst_3590_, lean_object* v_inst_3591_, lean_object* v_inst_3592_, lean_object* v_inst_3593_, lean_object* v_inst_3594_, lean_object* v_inst_3595_, lean_object* v_n_u2080_3596_, uint8_t v_fullNames_3597_, uint8_t v_allowHorizAliases_3598_, lean_object* v_filter_3599_){
_start:
{
lean_object* v___x_3600_; 
v___x_3600_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3590_, v_inst_3591_, v_inst_3592_, v_inst_3593_, v_inst_3594_, v_inst_3595_, v_n_u2080_3596_, v_fullNames_3597_, v_allowHorizAliases_3598_, v_filter_3599_);
return v___x_3600_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___boxed(lean_object* v_m_3601_, lean_object* v_inst_3602_, lean_object* v_inst_3603_, lean_object* v_inst_3604_, lean_object* v_inst_3605_, lean_object* v_inst_3606_, lean_object* v_inst_3607_, lean_object* v_n_u2080_3608_, lean_object* v_fullNames_3609_, lean_object* v_allowHorizAliases_3610_, lean_object* v_filter_3611_){
_start:
{
uint8_t v_fullNames_boxed_3612_; uint8_t v_allowHorizAliases_boxed_3613_; lean_object* v_res_3614_; 
v_fullNames_boxed_3612_ = lean_unbox(v_fullNames_3609_);
v_allowHorizAliases_boxed_3613_ = lean_unbox(v_allowHorizAliases_3610_);
v_res_3614_ = l_Lean_unresolveNameGlobal_x3f(v_m_3601_, v_inst_3602_, v_inst_3603_, v_inst_3604_, v_inst_3605_, v_inst_3606_, v_inst_3607_, v_n_u2080_3608_, v_fullNames_boxed_3612_, v_allowHorizAliases_boxed_3613_, v_filter_3611_);
return v_res_3614_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg___lam__0(lean_object* v_toPure_3615_, lean_object* v_n_u2080_3616_, lean_object* v_n_x3f_3617_){
_start:
{
if (!lean_is_scalar(v_n_x3f_3617_))
{
lean_object* v_val_3619_; lean_object* v___x_3620_; 
lean_dec(v_n_u2080_3616_);
v_val_3619_ = lean_ctor_get(v_n_x3f_3617_, 0);
lean_inc(v_val_3619_);
lean_dec_ref_known(v_n_x3f_3617_, 1);
v___x_3620_ = lean_apply_2(v_toPure_3615_, lean_box(0), v_val_3619_);
return v___x_3620_;
}
else
{
lean_object* v___x_3618_; 
v___x_3618_ = lean_apply_2(v_toPure_3615_, lean_box(0), v_n_u2080_3616_);
return v___x_3618_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg(lean_object* v_inst_3621_, lean_object* v_inst_3622_, lean_object* v_inst_3623_, lean_object* v_inst_3624_, lean_object* v_inst_3625_, lean_object* v_inst_3626_, lean_object* v_n_u2080_3627_, uint8_t v_fullNames_3628_, uint8_t v_allowHorizAliases_3629_, lean_object* v_filter_3630_){
_start:
{
lean_object* v_toApplicative_3631_; lean_object* v_toBind_3632_; lean_object* v_toPure_3633_; lean_object* v___x_3634_; lean_object* v___f_3635_; lean_object* v___x_3636_; 
v_toApplicative_3631_ = lean_ctor_get(v_inst_3621_, 0);
v_toBind_3632_ = lean_ctor_get(v_inst_3621_, 1);
lean_inc(v_toBind_3632_);
v_toPure_3633_ = lean_ctor_get(v_toApplicative_3631_, 1);
lean_inc(v_toPure_3633_);
lean_inc(v_n_u2080_3627_);
v___x_3634_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3621_, v_inst_3622_, v_inst_3623_, v_inst_3624_, v_inst_3625_, v_inst_3626_, v_n_u2080_3627_, v_fullNames_3628_, v_allowHorizAliases_3629_, v_filter_3630_);
v___f_3635_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3635_, 0, v_toPure_3633_);
lean_closure_set(v___f_3635_, 1, v_n_u2080_3627_);
v___x_3636_ = lean_apply_4(v_toBind_3632_, lean_box(0), lean_box(0), v___x_3634_, v___f_3635_);
return v___x_3636_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg___boxed(lean_object* v_inst_3637_, lean_object* v_inst_3638_, lean_object* v_inst_3639_, lean_object* v_inst_3640_, lean_object* v_inst_3641_, lean_object* v_inst_3642_, lean_object* v_n_u2080_3643_, lean_object* v_fullNames_3644_, lean_object* v_allowHorizAliases_3645_, lean_object* v_filter_3646_){
_start:
{
uint8_t v_fullNames_boxed_3647_; uint8_t v_allowHorizAliases_boxed_3648_; lean_object* v_res_3649_; 
v_fullNames_boxed_3647_ = lean_unbox(v_fullNames_3644_);
v_allowHorizAliases_boxed_3648_ = lean_unbox(v_allowHorizAliases_3645_);
v_res_3649_ = l_Lean_unresolveNameGlobal___redArg(v_inst_3637_, v_inst_3638_, v_inst_3639_, v_inst_3640_, v_inst_3641_, v_inst_3642_, v_n_u2080_3643_, v_fullNames_boxed_3647_, v_allowHorizAliases_boxed_3648_, v_filter_3646_);
return v_res_3649_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal(lean_object* v_m_3650_, lean_object* v_inst_3651_, lean_object* v_inst_3652_, lean_object* v_inst_3653_, lean_object* v_inst_3654_, lean_object* v_inst_3655_, lean_object* v_inst_3656_, lean_object* v_n_u2080_3657_, uint8_t v_fullNames_3658_, uint8_t v_allowHorizAliases_3659_, lean_object* v_filter_3660_){
_start:
{
lean_object* v___x_3661_; 
v___x_3661_ = l_Lean_unresolveNameGlobal___redArg(v_inst_3651_, v_inst_3652_, v_inst_3653_, v_inst_3654_, v_inst_3655_, v_inst_3656_, v_n_u2080_3657_, v_fullNames_3658_, v_allowHorizAliases_3659_, v_filter_3660_);
return v___x_3661_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___boxed(lean_object* v_m_3662_, lean_object* v_inst_3663_, lean_object* v_inst_3664_, lean_object* v_inst_3665_, lean_object* v_inst_3666_, lean_object* v_inst_3667_, lean_object* v_inst_3668_, lean_object* v_n_u2080_3669_, lean_object* v_fullNames_3670_, lean_object* v_allowHorizAliases_3671_, lean_object* v_filter_3672_){
_start:
{
uint8_t v_fullNames_boxed_3673_; uint8_t v_allowHorizAliases_boxed_3674_; lean_object* v_res_3675_; 
v_fullNames_boxed_3673_ = lean_unbox(v_fullNames_3670_);
v_allowHorizAliases_boxed_3674_ = lean_unbox(v_allowHorizAliases_3671_);
v_res_3675_ = l_Lean_unresolveNameGlobal(v_m_3662_, v_inst_3663_, v_inst_3664_, v_inst_3665_, v_inst_3666_, v_inst_3667_, v_inst_3668_, v_n_u2080_3669_, v_fullNames_boxed_3673_, v_allowHorizAliases_boxed_3674_, v_filter_3672_);
return v_res_3675_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0(lean_object* v_toFunctor_3677_, lean_object* v_inst_3678_, lean_object* v_inst_3679_, lean_object* v_inst_3680_, lean_object* v_inst_3681_, lean_object* v_inst_3682_, lean_object* v_inst_3683_, lean_object* v_inst_3684_, lean_object* v_n_3685_){
_start:
{
lean_object* v_map_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; 
v_map_3686_ = lean_ctor_get(v_toFunctor_3677_, 0);
lean_inc(v_map_3686_);
lean_dec_ref(v_toFunctor_3677_);
v___x_3687_ = ((lean_object*)(l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0___closed__0));
v___x_3688_ = l_Lean_resolveLocalName___redArg(v_inst_3678_, v_inst_3679_, v_inst_3680_, v_inst_3681_, v_inst_3682_, v_inst_3683_, v_inst_3684_, v_n_3685_);
v___x_3689_ = lean_apply_4(v_map_3686_, lean_box(0), lean_box(0), v___x_3687_, v___x_3688_);
return v___x_3689_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(lean_object* v_inst_3690_, lean_object* v_inst_3691_, lean_object* v_inst_3692_, lean_object* v_inst_3693_, lean_object* v_inst_3694_, lean_object* v_inst_3695_, lean_object* v_inst_3696_, lean_object* v_n_u2080_3697_, uint8_t v_fullNames_3698_){
_start:
{
lean_object* v_toApplicative_3699_; lean_object* v_toFunctor_3700_; uint8_t v___x_3701_; lean_object* v___f_3702_; lean_object* v___x_3703_; 
v_toApplicative_3699_ = lean_ctor_get(v_inst_3690_, 0);
v_toFunctor_3700_ = lean_ctor_get(v_toApplicative_3699_, 0);
v___x_3701_ = 0;
lean_inc(v_inst_3695_);
lean_inc_ref(v_inst_3694_);
lean_inc_ref(v_inst_3693_);
lean_inc_ref(v_inst_3692_);
lean_inc_ref(v_inst_3691_);
lean_inc_ref(v_inst_3690_);
lean_inc_ref(v_toFunctor_3700_);
v___f_3702_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0), 9, 8);
lean_closure_set(v___f_3702_, 0, v_toFunctor_3700_);
lean_closure_set(v___f_3702_, 1, v_inst_3690_);
lean_closure_set(v___f_3702_, 2, v_inst_3691_);
lean_closure_set(v___f_3702_, 3, v_inst_3692_);
lean_closure_set(v___f_3702_, 4, v_inst_3693_);
lean_closure_set(v___f_3702_, 5, v_inst_3694_);
lean_closure_set(v___f_3702_, 6, v_inst_3695_);
lean_closure_set(v___f_3702_, 7, v_inst_3696_);
v___x_3703_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3690_, v_inst_3691_, v_inst_3692_, v_inst_3693_, v_inst_3694_, v_inst_3695_, v_n_u2080_3697_, v_fullNames_3698_, v___x_3701_, v___f_3702_);
return v___x_3703_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___boxed(lean_object* v_inst_3704_, lean_object* v_inst_3705_, lean_object* v_inst_3706_, lean_object* v_inst_3707_, lean_object* v_inst_3708_, lean_object* v_inst_3709_, lean_object* v_inst_3710_, lean_object* v_n_u2080_3711_, lean_object* v_fullNames_3712_){
_start:
{
uint8_t v_fullNames_boxed_3713_; lean_object* v_res_3714_; 
v_fullNames_boxed_3713_ = lean_unbox(v_fullNames_3712_);
v_res_3714_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(v_inst_3704_, v_inst_3705_, v_inst_3706_, v_inst_3707_, v_inst_3708_, v_inst_3709_, v_inst_3710_, v_n_u2080_3711_, v_fullNames_boxed_3713_);
return v_res_3714_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f(lean_object* v_m_3715_, lean_object* v_inst_3716_, lean_object* v_inst_3717_, lean_object* v_inst_3718_, lean_object* v_inst_3719_, lean_object* v_inst_3720_, lean_object* v_inst_3721_, lean_object* v_inst_3722_, lean_object* v_n_u2080_3723_, uint8_t v_fullNames_3724_){
_start:
{
lean_object* v___x_3725_; 
v___x_3725_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(v_inst_3716_, v_inst_3717_, v_inst_3718_, v_inst_3719_, v_inst_3720_, v_inst_3721_, v_inst_3722_, v_n_u2080_3723_, v_fullNames_3724_);
return v___x_3725_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___boxed(lean_object* v_m_3726_, lean_object* v_inst_3727_, lean_object* v_inst_3728_, lean_object* v_inst_3729_, lean_object* v_inst_3730_, lean_object* v_inst_3731_, lean_object* v_inst_3732_, lean_object* v_inst_3733_, lean_object* v_n_u2080_3734_, lean_object* v_fullNames_3735_){
_start:
{
uint8_t v_fullNames_boxed_3736_; lean_object* v_res_3737_; 
v_fullNames_boxed_3736_ = lean_unbox(v_fullNames_3735_);
v_res_3737_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f(v_m_3726_, v_inst_3727_, v_inst_3728_, v_inst_3729_, v_inst_3730_, v_inst_3731_, v_inst_3732_, v_inst_3733_, v_n_u2080_3734_, v_fullNames_boxed_3736_);
return v_res_3737_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___redArg(lean_object* v_inst_3738_, lean_object* v_inst_3739_, lean_object* v_inst_3740_, lean_object* v_inst_3741_, lean_object* v_inst_3742_, lean_object* v_inst_3743_, lean_object* v_inst_3744_, lean_object* v_n_u2080_3745_, uint8_t v_fullNames_3746_){
_start:
{
lean_object* v_toApplicative_3747_; lean_object* v_toBind_3748_; lean_object* v_toPure_3749_; lean_object* v___x_3750_; lean_object* v___f_3751_; lean_object* v___x_3752_; 
v_toApplicative_3747_ = lean_ctor_get(v_inst_3738_, 0);
v_toBind_3748_ = lean_ctor_get(v_inst_3738_, 1);
lean_inc(v_toBind_3748_);
v_toPure_3749_ = lean_ctor_get(v_toApplicative_3747_, 1);
lean_inc(v_toPure_3749_);
lean_inc(v_n_u2080_3745_);
v___x_3750_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(v_inst_3738_, v_inst_3739_, v_inst_3740_, v_inst_3741_, v_inst_3742_, v_inst_3743_, v_inst_3744_, v_n_u2080_3745_, v_fullNames_3746_);
v___f_3751_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3751_, 0, v_toPure_3749_);
lean_closure_set(v___f_3751_, 1, v_n_u2080_3745_);
v___x_3752_ = lean_apply_4(v_toBind_3748_, lean_box(0), lean_box(0), v___x_3750_, v___f_3751_);
return v___x_3752_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___redArg___boxed(lean_object* v_inst_3753_, lean_object* v_inst_3754_, lean_object* v_inst_3755_, lean_object* v_inst_3756_, lean_object* v_inst_3757_, lean_object* v_inst_3758_, lean_object* v_inst_3759_, lean_object* v_n_u2080_3760_, lean_object* v_fullNames_3761_){
_start:
{
uint8_t v_fullNames_boxed_3762_; lean_object* v_res_3763_; 
v_fullNames_boxed_3762_ = lean_unbox(v_fullNames_3761_);
v_res_3763_ = l_Lean_unresolveNameGlobalAvoidingLocals___redArg(v_inst_3753_, v_inst_3754_, v_inst_3755_, v_inst_3756_, v_inst_3757_, v_inst_3758_, v_inst_3759_, v_n_u2080_3760_, v_fullNames_boxed_3762_);
return v_res_3763_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals(lean_object* v_m_3764_, lean_object* v_inst_3765_, lean_object* v_inst_3766_, lean_object* v_inst_3767_, lean_object* v_inst_3768_, lean_object* v_inst_3769_, lean_object* v_inst_3770_, lean_object* v_inst_3771_, lean_object* v_n_u2080_3772_, uint8_t v_fullNames_3773_){
_start:
{
lean_object* v___x_3774_; 
v___x_3774_ = l_Lean_unresolveNameGlobalAvoidingLocals___redArg(v_inst_3765_, v_inst_3766_, v_inst_3767_, v_inst_3768_, v_inst_3769_, v_inst_3770_, v_inst_3771_, v_n_u2080_3772_, v_fullNames_3773_);
return v___x_3774_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___boxed(lean_object* v_m_3775_, lean_object* v_inst_3776_, lean_object* v_inst_3777_, lean_object* v_inst_3778_, lean_object* v_inst_3779_, lean_object* v_inst_3780_, lean_object* v_inst_3781_, lean_object* v_inst_3782_, lean_object* v_n_u2080_3783_, lean_object* v_fullNames_3784_){
_start:
{
uint8_t v_fullNames_boxed_3785_; lean_object* v_res_3786_; 
v_fullNames_boxed_3785_ = lean_unbox(v_fullNames_3784_);
v_res_3786_ = l_Lean_unresolveNameGlobalAvoidingLocals(v_m_3775_, v_inst_3776_, v_inst_3777_, v_inst_3778_, v_inst_3779_, v_inst_3780_, v_inst_3781_, v_inst_3782_, v_n_u2080_3783_, v_fullNames_boxed_3785_);
return v_res_3786_;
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
