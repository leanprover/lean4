// Lean compiler output
// Module: Lean.Compiler.IR.EmitUtil
// Imports: public import Lean.Compiler.InitAttr public import Lean.Compiler.IR.CompilerM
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
uint8_t l_Lean_IR_instBEqVarId_beq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_IR_instHashableVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_IR_instHashableJoinPointId_hash___boxed(lean_object*);
uint64_t l_Lean_IR_instHashableJoinPointId_hash(lean_object*);
uint8_t l_Lean_IR_instBEqJoinPointId_beq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l_Lean_instBEqIRPhases_beq(uint8_t, uint8_t);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* l_Lean_IR_Alt_body(lean_object*);
uint8_t l_Lean_IR_FnBody_isTerminal(lean_object*);
lean_object* l_Lean_IR_FnBody_body(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* lean_get_init_fn_name_for(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_IR_Decl_name(lean_object*);
lean_object* l_Lean_IR_instBEqJoinPointId_beq___boxed(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_IR_instBEqVarId_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_IR_instHashableVarId_hash___boxed(lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_isTailCallTo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_isTailCallTo___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_usesModuleFrom_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_usesModuleFrom_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_usesModuleFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_usesModuleFrom___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_CollectUsedDecls_collect___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_CollectUsedDecls_collect___redArg___closed__0 = (const lean_object*)&l_Lean_IR_CollectUsedDecls_collect___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collect___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collect(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collect___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectFnBody(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectFnBody___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectInitDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectInitDecl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDecl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDeclLoop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDeclLoop___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_IR_collectUsedDecls___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_IR_collectUsedDecls___closed__0 = (const lean_object*)&l_Lean_IR_collectUsedDecls___closed__0_value;
static lean_once_cell_t l_Lean_IR_collectUsedDecls___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_collectUsedDecls___closed__1;
LEAN_EXPORT lean_object* l_Lean_IR_collectUsedDecls(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_collectUsedDecls___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_CollectMaps_collectVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instBEqVarId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_CollectMaps_collectVar___closed__0 = (const lean_object*)&l_Lean_IR_CollectMaps_collectVar___closed__0_value;
static const lean_closure_object l_Lean_IR_CollectMaps_collectVar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instHashableVarId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_CollectMaps_collectVar___closed__1 = (const lean_object*)&l_Lean_IR_CollectMaps_collectVar___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectVar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectParams(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectParams___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_CollectMaps_collectJP___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instBEqJoinPointId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_CollectMaps_collectJP___closed__0 = (const lean_object*)&l_Lean_IR_CollectMaps_collectJP___closed__0_value;
static const lean_closure_object l_Lean_IR_CollectMaps_collectJP___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instHashableJoinPointId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_CollectMaps_collectJP___closed__1 = (const lean_object*)&l_Lean_IR_CollectMaps_collectJP___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectJP(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectFnBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectDecl(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_IR_mkVarJPMaps___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_mkVarJPMaps___closed__0;
static lean_once_cell_t l_Lean_IR_mkVarJPMaps___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_mkVarJPMaps___closed__1;
static lean_once_cell_t l_Lean_IR_mkVarJPMaps___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_mkVarJPMaps___closed__2;
LEAN_EXPORT lean_object* l_Lean_IR_mkVarJPMaps(lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_isTailCallTo(lean_object* v_g_1_, lean_object* v_b_2_){
_start:
{
if (lean_obj_tag(v_b_2_) == 0)
{
lean_object* v_e_3_; 
v_e_3_ = lean_ctor_get(v_b_2_, 2);
if (lean_ptr_tag(v_e_3_) == 6)
{
lean_object* v_b_4_; 
v_b_4_ = lean_ctor_get(v_b_2_, 3);
if (lean_obj_tag(v_b_4_) == 10)
{
lean_object* v_x_5_; 
v_x_5_ = lean_ctor_get(v_b_4_, 0);
if (lean_obj_tag(v_x_5_) == 0)
{
lean_object* v_x_6_; lean_object* v_c_7_; lean_object* v_id_8_; uint8_t v___x_9_; 
v_x_6_ = lean_ctor_get(v_b_2_, 0);
v_c_7_ = lean_ctor_get(v_e_3_, 0);
v_id_8_ = lean_ctor_get(v_x_5_, 0);
v___x_9_ = l_Lean_IR_instBEqVarId_beq(v_x_6_, v_id_8_);
if (v___x_9_ == 0)
{
return v___x_9_;
}
else
{
uint8_t v___x_10_; 
v___x_10_ = lean_name_eq(v_c_7_, v_g_1_);
return v___x_10_;
}
}
else
{
uint8_t v___x_11_; 
v___x_11_ = 0;
return v___x_11_;
}
}
else
{
uint8_t v___x_12_; 
v___x_12_ = 0;
return v___x_12_;
}
}
else
{
uint8_t v___x_13_; 
v___x_13_ = 0;
return v___x_13_;
}
}
else
{
uint8_t v___x_14_; 
v___x_14_ = 0;
return v___x_14_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_isTailCallTo___boxed(lean_object* v_g_15_, lean_object* v_b_16_){
_start:
{
uint8_t v_res_17_; lean_object* v_r_18_; 
v_res_17_ = l_Lean_IR_isTailCallTo(v_g_15_, v_b_16_);
lean_dec(v_b_16_);
lean_dec(v_g_15_);
v_r_18_ = lean_box(v_res_17_);
return v_r_18_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_usesModuleFrom_spec__0(lean_object* v_modulePrefix_19_, lean_object* v_as_20_, size_t v_i_21_, size_t v_stop_22_){
_start:
{
uint8_t v___x_27_; 
v___x_27_ = lean_usize_dec_eq(v_i_21_, v_stop_22_);
if (v___x_27_ == 0)
{
lean_object* v___x_28_; lean_object* v_toImport_29_; uint8_t v_irPhases_30_; uint8_t v___x_31_; uint8_t v___x_32_; 
v___x_28_ = lean_array_uget_borrowed(v_as_20_, v_i_21_);
v_toImport_29_ = lean_ctor_get(v___x_28_, 0);
v_irPhases_30_ = lean_ctor_get_uint8(v___x_28_, sizeof(void*)*1);
v___x_31_ = 1;
v___x_32_ = l_Lean_instBEqIRPhases_beq(v_irPhases_30_, v___x_31_);
if (v___x_32_ == 0)
{
lean_object* v_module_33_; uint8_t v___x_34_; 
v_module_33_ = lean_ctor_get(v_toImport_29_, 0);
v___x_34_ = l_Lean_Name_isPrefixOf(v_modulePrefix_19_, v_module_33_);
if (v___x_34_ == 0)
{
goto v___jp_23_;
}
else
{
return v___x_34_;
}
}
else
{
goto v___jp_23_;
}
}
else
{
uint8_t v___x_35_; 
v___x_35_ = 0;
return v___x_35_;
}
v___jp_23_:
{
size_t v___x_24_; size_t v___x_25_; 
v___x_24_ = ((size_t)1ULL);
v___x_25_ = lean_usize_add(v_i_21_, v___x_24_);
v_i_21_ = v___x_25_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_usesModuleFrom_spec__0___boxed(lean_object* v_modulePrefix_36_, lean_object* v_as_37_, lean_object* v_i_38_, lean_object* v_stop_39_){
_start:
{
size_t v_i_boxed_40_; size_t v_stop_boxed_41_; uint8_t v_res_42_; lean_object* v_r_43_; 
v_i_boxed_40_ = lean_unbox_usize(v_i_38_);
lean_dec(v_i_38_);
v_stop_boxed_41_ = lean_unbox_usize(v_stop_39_);
lean_dec(v_stop_39_);
v_res_42_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_usesModuleFrom_spec__0(v_modulePrefix_36_, v_as_37_, v_i_boxed_40_, v_stop_boxed_41_);
lean_dec_ref(v_as_37_);
lean_dec(v_modulePrefix_36_);
v_r_43_ = lean_box(v_res_42_);
return v_r_43_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_usesModuleFrom(lean_object* v_env_44_, lean_object* v_modulePrefix_45_){
_start:
{
lean_object* v___x_46_; lean_object* v_modules_47_; lean_object* v___x_48_; lean_object* v___x_49_; uint8_t v___x_50_; 
v___x_46_ = l_Lean_Environment_header(v_env_44_);
v_modules_47_ = lean_ctor_get(v___x_46_, 3);
lean_inc_ref(v_modules_47_);
lean_dec_ref(v___x_46_);
v___x_48_ = lean_unsigned_to_nat(0u);
v___x_49_ = lean_array_get_size(v_modules_47_);
v___x_50_ = lean_nat_dec_lt(v___x_48_, v___x_49_);
if (v___x_50_ == 0)
{
lean_dec_ref(v_modules_47_);
return v___x_50_;
}
else
{
if (v___x_50_ == 0)
{
lean_dec_ref(v_modules_47_);
return v___x_50_;
}
else
{
size_t v___x_51_; size_t v___x_52_; uint8_t v___x_53_; 
v___x_51_ = ((size_t)0ULL);
v___x_52_ = lean_usize_of_nat(v___x_49_);
v___x_53_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_usesModuleFrom_spec__0(v_modulePrefix_45_, v_modules_47_, v___x_51_, v___x_52_);
lean_dec_ref(v_modules_47_);
return v___x_53_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_usesModuleFrom___boxed(lean_object* v_env_54_, lean_object* v_modulePrefix_55_){
_start:
{
uint8_t v_res_56_; lean_object* v_r_57_; 
v_res_56_ = l_Lean_IR_usesModuleFrom(v_env_54_, v_modulePrefix_55_);
lean_dec(v_modulePrefix_55_);
lean_dec_ref(v_env_54_);
v_r_57_ = lean_box(v_res_56_);
return v_r_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collect___redArg(lean_object* v_f_59_, lean_object* v_a_60_){
_start:
{
lean_object* v_set_61_; lean_object* v_order_62_; lean_object* v___x_63_; lean_object* v___x_64_; uint8_t v___x_65_; 
v_set_61_ = lean_ctor_get(v_a_60_, 0);
v_order_62_ = lean_ctor_get(v_a_60_, 1);
v___x_63_ = lean_box(0);
v___x_64_ = ((lean_object*)(l_Lean_IR_CollectUsedDecls_collect___redArg___closed__0));
lean_inc(v_set_61_);
lean_inc(v_f_59_);
v___x_65_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v___x_64_, v_f_59_, v_set_61_);
if (v___x_65_ == 0)
{
lean_object* v___x_67_; uint8_t v_isShared_68_; uint8_t v_isSharedCheck_75_; 
lean_inc_ref(v_order_62_);
lean_inc(v_set_61_);
v_isSharedCheck_75_ = !lean_is_exclusive(v_a_60_);
if (v_isSharedCheck_75_ == 0)
{
lean_object* v_unused_76_; lean_object* v_unused_77_; 
v_unused_76_ = lean_ctor_get(v_a_60_, 1);
lean_dec(v_unused_76_);
v_unused_77_ = lean_ctor_get(v_a_60_, 0);
lean_dec(v_unused_77_);
v___x_67_ = v_a_60_;
v_isShared_68_ = v_isSharedCheck_75_;
goto v_resetjp_66_;
}
else
{
lean_dec(v_a_60_);
v___x_67_ = lean_box(0);
v_isShared_68_ = v_isSharedCheck_75_;
goto v_resetjp_66_;
}
v_resetjp_66_:
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_72_; 
lean_inc(v_f_59_);
v___x_69_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___x_64_, v_f_59_, v___x_63_, v_set_61_);
v___x_70_ = lean_array_push(v_order_62_, v_f_59_);
if (v_isShared_68_ == 0)
{
lean_ctor_set(v___x_67_, 1, v___x_70_);
lean_ctor_set(v___x_67_, 0, v___x_69_);
v___x_72_ = v___x_67_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_74_; 
v_reuseFailAlloc_74_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_74_, 0, v___x_69_);
lean_ctor_set(v_reuseFailAlloc_74_, 1, v___x_70_);
v___x_72_ = v_reuseFailAlloc_74_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
lean_object* v___x_73_; 
v___x_73_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_73_, 0, v___x_63_);
lean_ctor_set(v___x_73_, 1, v___x_72_);
return v___x_73_;
}
}
}
else
{
lean_object* v___x_78_; 
lean_dec(v_f_59_);
v___x_78_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_78_, 0, v___x_63_);
lean_ctor_set(v___x_78_, 1, v_a_60_);
return v___x_78_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collect(lean_object* v_f_79_, lean_object* v_a_80_, lean_object* v_a_81_){
_start:
{
lean_object* v_set_82_; lean_object* v_order_83_; lean_object* v___x_84_; lean_object* v___x_85_; uint8_t v___x_86_; 
v_set_82_ = lean_ctor_get(v_a_81_, 0);
v_order_83_ = lean_ctor_get(v_a_81_, 1);
v___x_84_ = lean_box(0);
v___x_85_ = ((lean_object*)(l_Lean_IR_CollectUsedDecls_collect___redArg___closed__0));
lean_inc(v_set_82_);
lean_inc(v_f_79_);
v___x_86_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v___x_85_, v_f_79_, v_set_82_);
if (v___x_86_ == 0)
{
lean_object* v___x_88_; uint8_t v_isShared_89_; uint8_t v_isSharedCheck_96_; 
lean_inc_ref(v_order_83_);
lean_inc(v_set_82_);
v_isSharedCheck_96_ = !lean_is_exclusive(v_a_81_);
if (v_isSharedCheck_96_ == 0)
{
lean_object* v_unused_97_; lean_object* v_unused_98_; 
v_unused_97_ = lean_ctor_get(v_a_81_, 1);
lean_dec(v_unused_97_);
v_unused_98_ = lean_ctor_get(v_a_81_, 0);
lean_dec(v_unused_98_);
v___x_88_ = v_a_81_;
v_isShared_89_ = v_isSharedCheck_96_;
goto v_resetjp_87_;
}
else
{
lean_dec(v_a_81_);
v___x_88_ = lean_box(0);
v_isShared_89_ = v_isSharedCheck_96_;
goto v_resetjp_87_;
}
v_resetjp_87_:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_93_; 
lean_inc(v_f_79_);
v___x_90_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___x_85_, v_f_79_, v___x_84_, v_set_82_);
v___x_91_ = lean_array_push(v_order_83_, v_f_79_);
if (v_isShared_89_ == 0)
{
lean_ctor_set(v___x_88_, 1, v___x_91_);
lean_ctor_set(v___x_88_, 0, v___x_90_);
v___x_93_ = v___x_88_;
goto v_reusejp_92_;
}
else
{
lean_object* v_reuseFailAlloc_95_; 
v_reuseFailAlloc_95_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_95_, 0, v___x_90_);
lean_ctor_set(v_reuseFailAlloc_95_, 1, v___x_91_);
v___x_93_ = v_reuseFailAlloc_95_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
lean_object* v___x_94_; 
v___x_94_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_94_, 0, v___x_84_);
lean_ctor_set(v___x_94_, 1, v___x_93_);
return v___x_94_;
}
}
}
else
{
lean_object* v___x_99_; 
lean_dec(v_f_79_);
v___x_99_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_84_);
lean_ctor_set(v___x_99_, 1, v_a_81_);
return v___x_99_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collect___boxed(lean_object* v_f_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l_Lean_IR_CollectUsedDecls_collect(v_f_100_, v_a_101_, v_a_102_);
lean_dec_ref(v_a_101_);
return v_res_103_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(lean_object* v_k_104_, lean_object* v_v_105_, lean_object* v_t_106_){
_start:
{
if (!lean_is_scalar(v_t_106_))
{
lean_object* v_size_107_; lean_object* v_k_108_; lean_object* v_v_109_; lean_object* v_l_110_; lean_object* v_r_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_391_; 
v_size_107_ = lean_ctor_get(v_t_106_, 0);
v_k_108_ = lean_ctor_get(v_t_106_, 1);
v_v_109_ = lean_ctor_get(v_t_106_, 2);
v_l_110_ = lean_ctor_get(v_t_106_, 3);
v_r_111_ = lean_ctor_get(v_t_106_, 4);
v_isSharedCheck_391_ = !lean_is_exclusive(v_t_106_);
if (v_isSharedCheck_391_ == 0)
{
v___x_113_ = v_t_106_;
v_isShared_114_ = v_isSharedCheck_391_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_r_111_);
lean_inc(v_l_110_);
lean_inc(v_v_109_);
lean_inc(v_k_108_);
lean_inc(v_size_107_);
lean_dec(v_t_106_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_391_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
uint8_t v___x_115_; 
v___x_115_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_104_, v_k_108_);
switch(v___x_115_)
{
case 0:
{
lean_object* v_impl_116_; lean_object* v___x_117_; 
lean_dec(v_size_107_);
v_impl_116_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(v_k_104_, v_v_105_, v_l_110_);
v___x_117_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_111_))
{
lean_object* v_size_118_; lean_object* v_size_119_; lean_object* v_k_120_; lean_object* v_v_121_; lean_object* v_l_122_; lean_object* v_r_123_; lean_object* v___x_124_; lean_object* v___x_125_; uint8_t v___x_126_; 
v_size_118_ = lean_ctor_get(v_r_111_, 0);
v_size_119_ = lean_ctor_get(v_impl_116_, 0);
v_k_120_ = lean_ctor_get(v_impl_116_, 1);
v_v_121_ = lean_ctor_get(v_impl_116_, 2);
v_l_122_ = lean_ctor_get(v_impl_116_, 3);
v_r_123_ = lean_ctor_get(v_impl_116_, 4);
lean_inc(v_r_123_);
v___x_124_ = lean_unsigned_to_nat(3u);
v___x_125_ = lean_nat_mul(v___x_124_, v_size_118_);
v___x_126_ = lean_nat_dec_lt(v___x_125_, v_size_119_);
lean_dec(v___x_125_);
if (v___x_126_ == 0)
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_130_; 
lean_dec(v_r_123_);
v___x_127_ = lean_nat_add(v___x_117_, v_size_119_);
v___x_128_ = lean_nat_add(v___x_127_, v_size_118_);
lean_dec(v___x_127_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 3, v_impl_116_);
lean_ctor_set(v___x_113_, 0, v___x_128_);
v___x_130_ = v___x_113_;
goto v_reusejp_129_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v___x_128_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_131_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_131_, 3, v_impl_116_);
lean_ctor_set(v_reuseFailAlloc_131_, 4, v_r_111_);
v___x_130_ = v_reuseFailAlloc_131_;
goto v_reusejp_129_;
}
v_reusejp_129_:
{
return v___x_130_;
}
}
else
{
lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_197_; 
lean_inc(v_l_122_);
lean_inc(v_v_121_);
lean_inc(v_k_120_);
lean_inc(v_size_119_);
v_isSharedCheck_197_ = !lean_is_exclusive(v_impl_116_);
if (v_isSharedCheck_197_ == 0)
{
lean_object* v_unused_198_; lean_object* v_unused_199_; lean_object* v_unused_200_; lean_object* v_unused_201_; lean_object* v_unused_202_; 
v_unused_198_ = lean_ctor_get(v_impl_116_, 4);
lean_dec(v_unused_198_);
v_unused_199_ = lean_ctor_get(v_impl_116_, 3);
lean_dec(v_unused_199_);
v_unused_200_ = lean_ctor_get(v_impl_116_, 2);
lean_dec(v_unused_200_);
v_unused_201_ = lean_ctor_get(v_impl_116_, 1);
lean_dec(v_unused_201_);
v_unused_202_ = lean_ctor_get(v_impl_116_, 0);
lean_dec(v_unused_202_);
v___x_133_ = v_impl_116_;
v_isShared_134_ = v_isSharedCheck_197_;
goto v_resetjp_132_;
}
else
{
lean_dec(v_impl_116_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_197_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
lean_object* v_size_135_; lean_object* v_size_136_; lean_object* v_k_137_; lean_object* v_v_138_; lean_object* v_l_139_; lean_object* v_r_140_; lean_object* v___x_141_; lean_object* v___x_142_; uint8_t v___x_143_; 
v_size_135_ = lean_ctor_get(v_l_122_, 0);
v_size_136_ = lean_ctor_get(v_r_123_, 0);
v_k_137_ = lean_ctor_get(v_r_123_, 1);
v_v_138_ = lean_ctor_get(v_r_123_, 2);
v_l_139_ = lean_ctor_get(v_r_123_, 3);
v_r_140_ = lean_ctor_get(v_r_123_, 4);
v___x_141_ = lean_unsigned_to_nat(2u);
v___x_142_ = lean_nat_mul(v___x_141_, v_size_135_);
v___x_143_ = lean_nat_dec_lt(v_size_136_, v___x_142_);
lean_dec(v___x_142_);
if (v___x_143_ == 0)
{
lean_object* v___x_145_; uint8_t v_isShared_146_; uint8_t v_isSharedCheck_172_; 
lean_inc(v_r_140_);
lean_inc(v_l_139_);
lean_inc(v_v_138_);
lean_inc(v_k_137_);
v_isSharedCheck_172_ = !lean_is_exclusive(v_r_123_);
if (v_isSharedCheck_172_ == 0)
{
lean_object* v_unused_173_; lean_object* v_unused_174_; lean_object* v_unused_175_; lean_object* v_unused_176_; lean_object* v_unused_177_; 
v_unused_173_ = lean_ctor_get(v_r_123_, 4);
lean_dec(v_unused_173_);
v_unused_174_ = lean_ctor_get(v_r_123_, 3);
lean_dec(v_unused_174_);
v_unused_175_ = lean_ctor_get(v_r_123_, 2);
lean_dec(v_unused_175_);
v_unused_176_ = lean_ctor_get(v_r_123_, 1);
lean_dec(v_unused_176_);
v_unused_177_ = lean_ctor_get(v_r_123_, 0);
lean_dec(v_unused_177_);
v___x_145_ = v_r_123_;
v_isShared_146_ = v_isSharedCheck_172_;
goto v_resetjp_144_;
}
else
{
lean_dec(v_r_123_);
v___x_145_ = lean_box(0);
v_isShared_146_ = v_isSharedCheck_172_;
goto v_resetjp_144_;
}
v_resetjp_144_:
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___y_150_; lean_object* v___y_151_; lean_object* v___y_152_; lean_object* v___x_160_; lean_object* v___y_162_; 
v___x_147_ = lean_nat_add(v___x_117_, v_size_119_);
lean_dec(v_size_119_);
v___x_148_ = lean_nat_add(v___x_147_, v_size_118_);
lean_dec(v___x_147_);
v___x_160_ = lean_nat_add(v___x_117_, v_size_135_);
if (!lean_is_scalar(v_l_139_))
{
lean_object* v_size_170_; 
v_size_170_ = lean_ctor_get(v_l_139_, 0);
lean_inc(v_size_170_);
v___y_162_ = v_size_170_;
goto v___jp_161_;
}
else
{
lean_object* v___x_171_; 
v___x_171_ = lean_unsigned_to_nat(0u);
v___y_162_ = v___x_171_;
goto v___jp_161_;
}
v___jp_149_:
{
lean_object* v___x_153_; lean_object* v___x_155_; 
v___x_153_ = lean_nat_add(v___y_151_, v___y_152_);
lean_dec(v___y_152_);
lean_dec(v___y_151_);
if (v_isShared_146_ == 0)
{
lean_ctor_set(v___x_145_, 4, v_r_111_);
lean_ctor_set(v___x_145_, 3, v_r_140_);
lean_ctor_set(v___x_145_, 2, v_v_109_);
lean_ctor_set(v___x_145_, 1, v_k_108_);
lean_ctor_set(v___x_145_, 0, v___x_153_);
v___x_155_ = v___x_145_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v___x_153_);
lean_ctor_set(v_reuseFailAlloc_159_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_159_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_159_, 3, v_r_140_);
lean_ctor_set(v_reuseFailAlloc_159_, 4, v_r_111_);
v___x_155_ = v_reuseFailAlloc_159_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
lean_object* v___x_157_; 
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 4, v___x_155_);
lean_ctor_set(v___x_133_, 3, v___y_150_);
lean_ctor_set(v___x_133_, 2, v_v_138_);
lean_ctor_set(v___x_133_, 1, v_k_137_);
lean_ctor_set(v___x_133_, 0, v___x_148_);
v___x_157_ = v___x_133_;
goto v_reusejp_156_;
}
else
{
lean_object* v_reuseFailAlloc_158_; 
v_reuseFailAlloc_158_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_158_, 0, v___x_148_);
lean_ctor_set(v_reuseFailAlloc_158_, 1, v_k_137_);
lean_ctor_set(v_reuseFailAlloc_158_, 2, v_v_138_);
lean_ctor_set(v_reuseFailAlloc_158_, 3, v___y_150_);
lean_ctor_set(v_reuseFailAlloc_158_, 4, v___x_155_);
v___x_157_ = v_reuseFailAlloc_158_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
return v___x_157_;
}
}
}
v___jp_161_:
{
lean_object* v___x_163_; lean_object* v___x_165_; 
v___x_163_ = lean_nat_add(v___x_160_, v___y_162_);
lean_dec(v___y_162_);
lean_dec(v___x_160_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v_l_139_);
lean_ctor_set(v___x_113_, 3, v_l_122_);
lean_ctor_set(v___x_113_, 2, v_v_121_);
lean_ctor_set(v___x_113_, 1, v_k_120_);
lean_ctor_set(v___x_113_, 0, v___x_163_);
v___x_165_ = v___x_113_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v___x_163_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v_k_120_);
lean_ctor_set(v_reuseFailAlloc_169_, 2, v_v_121_);
lean_ctor_set(v_reuseFailAlloc_169_, 3, v_l_122_);
lean_ctor_set(v_reuseFailAlloc_169_, 4, v_l_139_);
v___x_165_ = v_reuseFailAlloc_169_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
lean_object* v___x_166_; 
v___x_166_ = lean_nat_add(v___x_117_, v_size_118_);
if (!lean_is_scalar(v_r_140_))
{
lean_object* v_size_167_; 
v_size_167_ = lean_ctor_get(v_r_140_, 0);
lean_inc(v_size_167_);
v___y_150_ = v___x_165_;
v___y_151_ = v___x_166_;
v___y_152_ = v_size_167_;
goto v___jp_149_;
}
else
{
lean_object* v___x_168_; 
v___x_168_ = lean_unsigned_to_nat(0u);
v___y_150_ = v___x_165_;
v___y_151_ = v___x_166_;
v___y_152_ = v___x_168_;
goto v___jp_149_;
}
}
}
}
}
else
{
lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_183_; 
lean_del_object(v___x_113_);
v___x_178_ = lean_nat_add(v___x_117_, v_size_119_);
lean_dec(v_size_119_);
v___x_179_ = lean_nat_add(v___x_178_, v_size_118_);
lean_dec(v___x_178_);
v___x_180_ = lean_nat_add(v___x_117_, v_size_118_);
v___x_181_ = lean_nat_add(v___x_180_, v_size_136_);
lean_dec(v___x_180_);
lean_inc_ref(v_r_111_);
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 4, v_r_111_);
lean_ctor_set(v___x_133_, 3, v_r_123_);
lean_ctor_set(v___x_133_, 2, v_v_109_);
lean_ctor_set(v___x_133_, 1, v_k_108_);
lean_ctor_set(v___x_133_, 0, v___x_181_);
v___x_183_ = v___x_133_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v___x_181_);
lean_ctor_set(v_reuseFailAlloc_196_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_196_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_196_, 3, v_r_123_);
lean_ctor_set(v_reuseFailAlloc_196_, 4, v_r_111_);
v___x_183_ = v_reuseFailAlloc_196_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_190_; 
v_isSharedCheck_190_ = !lean_is_exclusive(v_r_111_);
if (v_isSharedCheck_190_ == 0)
{
lean_object* v_unused_191_; lean_object* v_unused_192_; lean_object* v_unused_193_; lean_object* v_unused_194_; lean_object* v_unused_195_; 
v_unused_191_ = lean_ctor_get(v_r_111_, 4);
lean_dec(v_unused_191_);
v_unused_192_ = lean_ctor_get(v_r_111_, 3);
lean_dec(v_unused_192_);
v_unused_193_ = lean_ctor_get(v_r_111_, 2);
lean_dec(v_unused_193_);
v_unused_194_ = lean_ctor_get(v_r_111_, 1);
lean_dec(v_unused_194_);
v_unused_195_ = lean_ctor_get(v_r_111_, 0);
lean_dec(v_unused_195_);
v___x_185_ = v_r_111_;
v_isShared_186_ = v_isSharedCheck_190_;
goto v_resetjp_184_;
}
else
{
lean_dec(v_r_111_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_190_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v___x_188_; 
if (v_isShared_186_ == 0)
{
lean_ctor_set(v___x_185_, 4, v___x_183_);
lean_ctor_set(v___x_185_, 3, v_l_122_);
lean_ctor_set(v___x_185_, 2, v_v_121_);
lean_ctor_set(v___x_185_, 1, v_k_120_);
lean_ctor_set(v___x_185_, 0, v___x_179_);
v___x_188_ = v___x_185_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v___x_179_);
lean_ctor_set(v_reuseFailAlloc_189_, 1, v_k_120_);
lean_ctor_set(v_reuseFailAlloc_189_, 2, v_v_121_);
lean_ctor_set(v_reuseFailAlloc_189_, 3, v_l_122_);
lean_ctor_set(v_reuseFailAlloc_189_, 4, v___x_183_);
v___x_188_ = v_reuseFailAlloc_189_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
return v___x_188_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_203_; 
v_l_203_ = lean_ctor_get(v_impl_116_, 3);
if (!lean_is_scalar(v_l_203_))
{
lean_object* v_r_204_; lean_object* v_k_205_; lean_object* v_v_206_; lean_object* v___x_208_; uint8_t v_isShared_209_; uint8_t v_isSharedCheck_217_; 
lean_inc_ref(v_l_203_);
v_r_204_ = lean_ctor_get(v_impl_116_, 4);
v_k_205_ = lean_ctor_get(v_impl_116_, 1);
v_v_206_ = lean_ctor_get(v_impl_116_, 2);
v_isSharedCheck_217_ = !lean_is_exclusive(v_impl_116_);
if (v_isSharedCheck_217_ == 0)
{
lean_object* v_unused_218_; lean_object* v_unused_219_; 
v_unused_218_ = lean_ctor_get(v_impl_116_, 3);
lean_dec(v_unused_218_);
v_unused_219_ = lean_ctor_get(v_impl_116_, 0);
lean_dec(v_unused_219_);
v___x_208_ = v_impl_116_;
v_isShared_209_ = v_isSharedCheck_217_;
goto v_resetjp_207_;
}
else
{
lean_inc(v_r_204_);
lean_inc(v_v_206_);
lean_inc(v_k_205_);
lean_dec(v_impl_116_);
v___x_208_ = lean_box(0);
v_isShared_209_ = v_isSharedCheck_217_;
goto v_resetjp_207_;
}
v_resetjp_207_:
{
lean_object* v___x_210_; lean_object* v___x_212_; 
v___x_210_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_204_);
if (v_isShared_209_ == 0)
{
lean_ctor_set(v___x_208_, 3, v_r_204_);
lean_ctor_set(v___x_208_, 2, v_v_109_);
lean_ctor_set(v___x_208_, 1, v_k_108_);
lean_ctor_set(v___x_208_, 0, v___x_117_);
v___x_212_ = v___x_208_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_117_);
lean_ctor_set(v_reuseFailAlloc_216_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_216_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_216_, 3, v_r_204_);
lean_ctor_set(v_reuseFailAlloc_216_, 4, v_r_204_);
v___x_212_ = v_reuseFailAlloc_216_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
lean_object* v___x_214_; 
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v___x_212_);
lean_ctor_set(v___x_113_, 3, v_l_203_);
lean_ctor_set(v___x_113_, 2, v_v_206_);
lean_ctor_set(v___x_113_, 1, v_k_205_);
lean_ctor_set(v___x_113_, 0, v___x_210_);
v___x_214_ = v___x_113_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v___x_210_);
lean_ctor_set(v_reuseFailAlloc_215_, 1, v_k_205_);
lean_ctor_set(v_reuseFailAlloc_215_, 2, v_v_206_);
lean_ctor_set(v_reuseFailAlloc_215_, 3, v_l_203_);
lean_ctor_set(v_reuseFailAlloc_215_, 4, v___x_212_);
v___x_214_ = v_reuseFailAlloc_215_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
return v___x_214_;
}
}
}
}
else
{
lean_object* v_r_220_; 
v_r_220_ = lean_ctor_get(v_impl_116_, 4);
lean_inc(v_r_220_);
if (!lean_is_scalar(v_r_220_))
{
lean_object* v_k_221_; lean_object* v_v_222_; lean_object* v___x_224_; uint8_t v_isShared_225_; uint8_t v_isSharedCheck_245_; 
lean_inc(v_l_203_);
v_k_221_ = lean_ctor_get(v_impl_116_, 1);
v_v_222_ = lean_ctor_get(v_impl_116_, 2);
v_isSharedCheck_245_ = !lean_is_exclusive(v_impl_116_);
if (v_isSharedCheck_245_ == 0)
{
lean_object* v_unused_246_; lean_object* v_unused_247_; lean_object* v_unused_248_; 
v_unused_246_ = lean_ctor_get(v_impl_116_, 4);
lean_dec(v_unused_246_);
v_unused_247_ = lean_ctor_get(v_impl_116_, 3);
lean_dec(v_unused_247_);
v_unused_248_ = lean_ctor_get(v_impl_116_, 0);
lean_dec(v_unused_248_);
v___x_224_ = v_impl_116_;
v_isShared_225_ = v_isSharedCheck_245_;
goto v_resetjp_223_;
}
else
{
lean_inc(v_v_222_);
lean_inc(v_k_221_);
lean_dec(v_impl_116_);
v___x_224_ = lean_box(0);
v_isShared_225_ = v_isSharedCheck_245_;
goto v_resetjp_223_;
}
v_resetjp_223_:
{
lean_object* v_k_226_; lean_object* v_v_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_241_; 
v_k_226_ = lean_ctor_get(v_r_220_, 1);
v_v_227_ = lean_ctor_get(v_r_220_, 2);
v_isSharedCheck_241_ = !lean_is_exclusive(v_r_220_);
if (v_isSharedCheck_241_ == 0)
{
lean_object* v_unused_242_; lean_object* v_unused_243_; lean_object* v_unused_244_; 
v_unused_242_ = lean_ctor_get(v_r_220_, 4);
lean_dec(v_unused_242_);
v_unused_243_ = lean_ctor_get(v_r_220_, 3);
lean_dec(v_unused_243_);
v_unused_244_ = lean_ctor_get(v_r_220_, 0);
lean_dec(v_unused_244_);
v___x_229_ = v_r_220_;
v_isShared_230_ = v_isSharedCheck_241_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_v_227_);
lean_inc(v_k_226_);
lean_dec(v_r_220_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_241_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___x_231_; lean_object* v___x_233_; 
v___x_231_ = lean_unsigned_to_nat(3u);
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 4, v_l_203_);
lean_ctor_set(v___x_229_, 3, v_l_203_);
lean_ctor_set(v___x_229_, 2, v_v_222_);
lean_ctor_set(v___x_229_, 1, v_k_221_);
lean_ctor_set(v___x_229_, 0, v___x_117_);
v___x_233_ = v___x_229_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_117_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v_k_221_);
lean_ctor_set(v_reuseFailAlloc_240_, 2, v_v_222_);
lean_ctor_set(v_reuseFailAlloc_240_, 3, v_l_203_);
lean_ctor_set(v_reuseFailAlloc_240_, 4, v_l_203_);
v___x_233_ = v_reuseFailAlloc_240_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
lean_object* v___x_235_; 
if (v_isShared_225_ == 0)
{
lean_ctor_set(v___x_224_, 4, v_l_203_);
lean_ctor_set(v___x_224_, 2, v_v_109_);
lean_ctor_set(v___x_224_, 1, v_k_108_);
lean_ctor_set(v___x_224_, 0, v___x_117_);
v___x_235_ = v___x_224_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_117_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_239_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_239_, 3, v_l_203_);
lean_ctor_set(v_reuseFailAlloc_239_, 4, v_l_203_);
v___x_235_ = v_reuseFailAlloc_239_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
lean_object* v___x_237_; 
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v___x_235_);
lean_ctor_set(v___x_113_, 3, v___x_233_);
lean_ctor_set(v___x_113_, 2, v_v_227_);
lean_ctor_set(v___x_113_, 1, v_k_226_);
lean_ctor_set(v___x_113_, 0, v___x_231_);
v___x_237_ = v___x_113_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v___x_231_);
lean_ctor_set(v_reuseFailAlloc_238_, 1, v_k_226_);
lean_ctor_set(v_reuseFailAlloc_238_, 2, v_v_227_);
lean_ctor_set(v_reuseFailAlloc_238_, 3, v___x_233_);
lean_ctor_set(v_reuseFailAlloc_238_, 4, v___x_235_);
v___x_237_ = v_reuseFailAlloc_238_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
return v___x_237_;
}
}
}
}
}
}
else
{
lean_object* v___x_249_; lean_object* v___x_251_; 
v___x_249_ = lean_unsigned_to_nat(2u);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v_r_220_);
lean_ctor_set(v___x_113_, 3, v_impl_116_);
lean_ctor_set(v___x_113_, 0, v___x_249_);
v___x_251_ = v___x_113_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v___x_249_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_252_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_252_, 3, v_impl_116_);
lean_ctor_set(v_reuseFailAlloc_252_, 4, v_r_220_);
v___x_251_ = v_reuseFailAlloc_252_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
return v___x_251_;
}
}
}
}
}
case 1:
{
lean_object* v___x_254_; 
lean_dec(v_v_109_);
lean_dec(v_k_108_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 2, v_v_105_);
lean_ctor_set(v___x_113_, 1, v_k_104_);
v___x_254_ = v___x_113_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_size_107_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_255_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_255_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_255_, 4, v_r_111_);
v___x_254_ = v_reuseFailAlloc_255_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
return v___x_254_;
}
}
default: 
{
lean_object* v_impl_256_; lean_object* v___x_257_; 
lean_dec(v_size_107_);
v_impl_256_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(v_k_104_, v_v_105_, v_r_111_);
v___x_257_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_110_))
{
lean_object* v_size_258_; lean_object* v_size_259_; lean_object* v_k_260_; lean_object* v_v_261_; lean_object* v_l_262_; lean_object* v_r_263_; lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v___x_266_; 
v_size_258_ = lean_ctor_get(v_l_110_, 0);
v_size_259_ = lean_ctor_get(v_impl_256_, 0);
v_k_260_ = lean_ctor_get(v_impl_256_, 1);
v_v_261_ = lean_ctor_get(v_impl_256_, 2);
v_l_262_ = lean_ctor_get(v_impl_256_, 3);
lean_inc(v_l_262_);
v_r_263_ = lean_ctor_get(v_impl_256_, 4);
v___x_264_ = lean_unsigned_to_nat(3u);
v___x_265_ = lean_nat_mul(v___x_264_, v_size_258_);
v___x_266_ = lean_nat_dec_lt(v___x_265_, v_size_259_);
lean_dec(v___x_265_);
if (v___x_266_ == 0)
{
lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_270_; 
lean_dec(v_l_262_);
v___x_267_ = lean_nat_add(v___x_257_, v_size_258_);
v___x_268_ = lean_nat_add(v___x_267_, v_size_259_);
lean_dec(v___x_267_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v_impl_256_);
lean_ctor_set(v___x_113_, 0, v___x_268_);
v___x_270_ = v___x_113_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v___x_268_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_271_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_271_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_271_, 4, v_impl_256_);
v___x_270_ = v_reuseFailAlloc_271_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
return v___x_270_;
}
}
else
{
lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_335_; 
lean_inc(v_r_263_);
lean_inc(v_v_261_);
lean_inc(v_k_260_);
lean_inc(v_size_259_);
v_isSharedCheck_335_ = !lean_is_exclusive(v_impl_256_);
if (v_isSharedCheck_335_ == 0)
{
lean_object* v_unused_336_; lean_object* v_unused_337_; lean_object* v_unused_338_; lean_object* v_unused_339_; lean_object* v_unused_340_; 
v_unused_336_ = lean_ctor_get(v_impl_256_, 4);
lean_dec(v_unused_336_);
v_unused_337_ = lean_ctor_get(v_impl_256_, 3);
lean_dec(v_unused_337_);
v_unused_338_ = lean_ctor_get(v_impl_256_, 2);
lean_dec(v_unused_338_);
v_unused_339_ = lean_ctor_get(v_impl_256_, 1);
lean_dec(v_unused_339_);
v_unused_340_ = lean_ctor_get(v_impl_256_, 0);
lean_dec(v_unused_340_);
v___x_273_ = v_impl_256_;
v_isShared_274_ = v_isSharedCheck_335_;
goto v_resetjp_272_;
}
else
{
lean_dec(v_impl_256_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_335_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
lean_object* v_size_275_; lean_object* v_k_276_; lean_object* v_v_277_; lean_object* v_l_278_; lean_object* v_r_279_; lean_object* v_size_280_; lean_object* v___x_281_; lean_object* v___x_282_; uint8_t v___x_283_; 
v_size_275_ = lean_ctor_get(v_l_262_, 0);
v_k_276_ = lean_ctor_get(v_l_262_, 1);
v_v_277_ = lean_ctor_get(v_l_262_, 2);
v_l_278_ = lean_ctor_get(v_l_262_, 3);
v_r_279_ = lean_ctor_get(v_l_262_, 4);
v_size_280_ = lean_ctor_get(v_r_263_, 0);
v___x_281_ = lean_unsigned_to_nat(2u);
v___x_282_ = lean_nat_mul(v___x_281_, v_size_280_);
v___x_283_ = lean_nat_dec_lt(v_size_275_, v___x_282_);
lean_dec(v___x_282_);
if (v___x_283_ == 0)
{
lean_object* v___x_285_; uint8_t v_isShared_286_; uint8_t v_isSharedCheck_311_; 
lean_inc(v_r_279_);
lean_inc(v_l_278_);
lean_inc(v_v_277_);
lean_inc(v_k_276_);
v_isSharedCheck_311_ = !lean_is_exclusive(v_l_262_);
if (v_isSharedCheck_311_ == 0)
{
lean_object* v_unused_312_; lean_object* v_unused_313_; lean_object* v_unused_314_; lean_object* v_unused_315_; lean_object* v_unused_316_; 
v_unused_312_ = lean_ctor_get(v_l_262_, 4);
lean_dec(v_unused_312_);
v_unused_313_ = lean_ctor_get(v_l_262_, 3);
lean_dec(v_unused_313_);
v_unused_314_ = lean_ctor_get(v_l_262_, 2);
lean_dec(v_unused_314_);
v_unused_315_ = lean_ctor_get(v_l_262_, 1);
lean_dec(v_unused_315_);
v_unused_316_ = lean_ctor_get(v_l_262_, 0);
lean_dec(v_unused_316_);
v___x_285_ = v_l_262_;
v_isShared_286_ = v_isSharedCheck_311_;
goto v_resetjp_284_;
}
else
{
lean_dec(v_l_262_);
v___x_285_ = lean_box(0);
v_isShared_286_ = v_isSharedCheck_311_;
goto v_resetjp_284_;
}
v_resetjp_284_:
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___y_290_; lean_object* v___y_291_; lean_object* v___y_292_; lean_object* v___y_301_; 
v___x_287_ = lean_nat_add(v___x_257_, v_size_258_);
v___x_288_ = lean_nat_add(v___x_287_, v_size_259_);
lean_dec(v_size_259_);
if (!lean_is_scalar(v_l_278_))
{
lean_object* v_size_309_; 
v_size_309_ = lean_ctor_get(v_l_278_, 0);
lean_inc(v_size_309_);
v___y_301_ = v_size_309_;
goto v___jp_300_;
}
else
{
lean_object* v___x_310_; 
v___x_310_ = lean_unsigned_to_nat(0u);
v___y_301_ = v___x_310_;
goto v___jp_300_;
}
v___jp_289_:
{
lean_object* v___x_293_; lean_object* v___x_295_; 
v___x_293_ = lean_nat_add(v___y_291_, v___y_292_);
lean_dec(v___y_292_);
lean_dec(v___y_291_);
if (v_isShared_286_ == 0)
{
lean_ctor_set(v___x_285_, 4, v_r_263_);
lean_ctor_set(v___x_285_, 3, v_r_279_);
lean_ctor_set(v___x_285_, 2, v_v_261_);
lean_ctor_set(v___x_285_, 1, v_k_260_);
lean_ctor_set(v___x_285_, 0, v___x_293_);
v___x_295_ = v___x_285_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v___x_293_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v_k_260_);
lean_ctor_set(v_reuseFailAlloc_299_, 2, v_v_261_);
lean_ctor_set(v_reuseFailAlloc_299_, 3, v_r_279_);
lean_ctor_set(v_reuseFailAlloc_299_, 4, v_r_263_);
v___x_295_ = v_reuseFailAlloc_299_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
lean_object* v___x_297_; 
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 4, v___x_295_);
lean_ctor_set(v___x_273_, 3, v___y_290_);
lean_ctor_set(v___x_273_, 2, v_v_277_);
lean_ctor_set(v___x_273_, 1, v_k_276_);
lean_ctor_set(v___x_273_, 0, v___x_288_);
v___x_297_ = v___x_273_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___x_288_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v_k_276_);
lean_ctor_set(v_reuseFailAlloc_298_, 2, v_v_277_);
lean_ctor_set(v_reuseFailAlloc_298_, 3, v___y_290_);
lean_ctor_set(v_reuseFailAlloc_298_, 4, v___x_295_);
v___x_297_ = v_reuseFailAlloc_298_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
return v___x_297_;
}
}
}
v___jp_300_:
{
lean_object* v___x_302_; lean_object* v___x_304_; 
v___x_302_ = lean_nat_add(v___x_287_, v___y_301_);
lean_dec(v___y_301_);
lean_dec(v___x_287_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v_l_278_);
lean_ctor_set(v___x_113_, 0, v___x_302_);
v___x_304_ = v___x_113_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v___x_302_);
lean_ctor_set(v_reuseFailAlloc_308_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_308_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_308_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_308_, 4, v_l_278_);
v___x_304_ = v_reuseFailAlloc_308_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
lean_object* v___x_305_; 
v___x_305_ = lean_nat_add(v___x_257_, v_size_280_);
if (!lean_is_scalar(v_r_279_))
{
lean_object* v_size_306_; 
v_size_306_ = lean_ctor_get(v_r_279_, 0);
lean_inc(v_size_306_);
v___y_290_ = v___x_304_;
v___y_291_ = v___x_305_;
v___y_292_ = v_size_306_;
goto v___jp_289_;
}
else
{
lean_object* v___x_307_; 
v___x_307_ = lean_unsigned_to_nat(0u);
v___y_290_ = v___x_304_;
v___y_291_ = v___x_305_;
v___y_292_ = v___x_307_;
goto v___jp_289_;
}
}
}
}
}
else
{
lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_321_; 
lean_del_object(v___x_113_);
v___x_317_ = lean_nat_add(v___x_257_, v_size_258_);
v___x_318_ = lean_nat_add(v___x_317_, v_size_259_);
lean_dec(v_size_259_);
v___x_319_ = lean_nat_add(v___x_317_, v_size_275_);
lean_dec(v___x_317_);
lean_inc_ref(v_l_110_);
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 4, v_l_262_);
lean_ctor_set(v___x_273_, 3, v_l_110_);
lean_ctor_set(v___x_273_, 2, v_v_109_);
lean_ctor_set(v___x_273_, 1, v_k_108_);
lean_ctor_set(v___x_273_, 0, v___x_319_);
v___x_321_ = v___x_273_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v___x_319_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_334_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_334_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_334_, 4, v_l_262_);
v___x_321_ = v_reuseFailAlloc_334_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_328_; 
v_isSharedCheck_328_ = !lean_is_exclusive(v_l_110_);
if (v_isSharedCheck_328_ == 0)
{
lean_object* v_unused_329_; lean_object* v_unused_330_; lean_object* v_unused_331_; lean_object* v_unused_332_; lean_object* v_unused_333_; 
v_unused_329_ = lean_ctor_get(v_l_110_, 4);
lean_dec(v_unused_329_);
v_unused_330_ = lean_ctor_get(v_l_110_, 3);
lean_dec(v_unused_330_);
v_unused_331_ = lean_ctor_get(v_l_110_, 2);
lean_dec(v_unused_331_);
v_unused_332_ = lean_ctor_get(v_l_110_, 1);
lean_dec(v_unused_332_);
v_unused_333_ = lean_ctor_get(v_l_110_, 0);
lean_dec(v_unused_333_);
v___x_323_ = v_l_110_;
v_isShared_324_ = v_isSharedCheck_328_;
goto v_resetjp_322_;
}
else
{
lean_dec(v_l_110_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_328_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
lean_object* v___x_326_; 
if (v_isShared_324_ == 0)
{
lean_ctor_set(v___x_323_, 4, v_r_263_);
lean_ctor_set(v___x_323_, 3, v___x_321_);
lean_ctor_set(v___x_323_, 2, v_v_261_);
lean_ctor_set(v___x_323_, 1, v_k_260_);
lean_ctor_set(v___x_323_, 0, v___x_318_);
v___x_326_ = v___x_323_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_327_, 1, v_k_260_);
lean_ctor_set(v_reuseFailAlloc_327_, 2, v_v_261_);
lean_ctor_set(v_reuseFailAlloc_327_, 3, v___x_321_);
lean_ctor_set(v_reuseFailAlloc_327_, 4, v_r_263_);
v___x_326_ = v_reuseFailAlloc_327_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
return v___x_326_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_341_; 
v_l_341_ = lean_ctor_get(v_impl_256_, 3);
lean_inc(v_l_341_);
if (!lean_is_scalar(v_l_341_))
{
lean_object* v_r_342_; lean_object* v_k_343_; lean_object* v_v_344_; lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_367_; 
v_r_342_ = lean_ctor_get(v_impl_256_, 4);
v_k_343_ = lean_ctor_get(v_impl_256_, 1);
v_v_344_ = lean_ctor_get(v_impl_256_, 2);
v_isSharedCheck_367_ = !lean_is_exclusive(v_impl_256_);
if (v_isSharedCheck_367_ == 0)
{
lean_object* v_unused_368_; lean_object* v_unused_369_; 
v_unused_368_ = lean_ctor_get(v_impl_256_, 3);
lean_dec(v_unused_368_);
v_unused_369_ = lean_ctor_get(v_impl_256_, 0);
lean_dec(v_unused_369_);
v___x_346_ = v_impl_256_;
v_isShared_347_ = v_isSharedCheck_367_;
goto v_resetjp_345_;
}
else
{
lean_inc(v_r_342_);
lean_inc(v_v_344_);
lean_inc(v_k_343_);
lean_dec(v_impl_256_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_367_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
lean_object* v_k_348_; lean_object* v_v_349_; lean_object* v___x_351_; uint8_t v_isShared_352_; uint8_t v_isSharedCheck_363_; 
v_k_348_ = lean_ctor_get(v_l_341_, 1);
v_v_349_ = lean_ctor_get(v_l_341_, 2);
v_isSharedCheck_363_ = !lean_is_exclusive(v_l_341_);
if (v_isSharedCheck_363_ == 0)
{
lean_object* v_unused_364_; lean_object* v_unused_365_; lean_object* v_unused_366_; 
v_unused_364_ = lean_ctor_get(v_l_341_, 4);
lean_dec(v_unused_364_);
v_unused_365_ = lean_ctor_get(v_l_341_, 3);
lean_dec(v_unused_365_);
v_unused_366_ = lean_ctor_get(v_l_341_, 0);
lean_dec(v_unused_366_);
v___x_351_ = v_l_341_;
v_isShared_352_ = v_isSharedCheck_363_;
goto v_resetjp_350_;
}
else
{
lean_inc(v_v_349_);
lean_inc(v_k_348_);
lean_dec(v_l_341_);
v___x_351_ = lean_box(0);
v_isShared_352_ = v_isSharedCheck_363_;
goto v_resetjp_350_;
}
v_resetjp_350_:
{
lean_object* v___x_353_; lean_object* v___x_355_; 
v___x_353_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_342_, 2);
if (v_isShared_352_ == 0)
{
lean_ctor_set(v___x_351_, 4, v_r_342_);
lean_ctor_set(v___x_351_, 3, v_r_342_);
lean_ctor_set(v___x_351_, 2, v_v_109_);
lean_ctor_set(v___x_351_, 1, v_k_108_);
lean_ctor_set(v___x_351_, 0, v___x_257_);
v___x_355_ = v___x_351_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_362_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_362_, 3, v_r_342_);
lean_ctor_set(v_reuseFailAlloc_362_, 4, v_r_342_);
v___x_355_ = v_reuseFailAlloc_362_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
lean_object* v___x_357_; 
lean_inc(v_r_342_);
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 3, v_r_342_);
lean_ctor_set(v___x_346_, 0, v___x_257_);
v___x_357_ = v___x_346_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_361_, 1, v_k_343_);
lean_ctor_set(v_reuseFailAlloc_361_, 2, v_v_344_);
lean_ctor_set(v_reuseFailAlloc_361_, 3, v_r_342_);
lean_ctor_set(v_reuseFailAlloc_361_, 4, v_r_342_);
v___x_357_ = v_reuseFailAlloc_361_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
lean_object* v___x_359_; 
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v___x_357_);
lean_ctor_set(v___x_113_, 3, v___x_355_);
lean_ctor_set(v___x_113_, 2, v_v_349_);
lean_ctor_set(v___x_113_, 1, v_k_348_);
lean_ctor_set(v___x_113_, 0, v___x_353_);
v___x_359_ = v___x_113_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v___x_353_);
lean_ctor_set(v_reuseFailAlloc_360_, 1, v_k_348_);
lean_ctor_set(v_reuseFailAlloc_360_, 2, v_v_349_);
lean_ctor_set(v_reuseFailAlloc_360_, 3, v___x_355_);
lean_ctor_set(v_reuseFailAlloc_360_, 4, v___x_357_);
v___x_359_ = v_reuseFailAlloc_360_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
return v___x_359_;
}
}
}
}
}
}
else
{
lean_object* v_r_370_; 
v_r_370_ = lean_ctor_get(v_impl_256_, 4);
lean_inc(v_r_370_);
if (!lean_is_scalar(v_r_370_))
{
lean_object* v_k_371_; lean_object* v_v_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_383_; 
v_k_371_ = lean_ctor_get(v_impl_256_, 1);
v_v_372_ = lean_ctor_get(v_impl_256_, 2);
v_isSharedCheck_383_ = !lean_is_exclusive(v_impl_256_);
if (v_isSharedCheck_383_ == 0)
{
lean_object* v_unused_384_; lean_object* v_unused_385_; lean_object* v_unused_386_; 
v_unused_384_ = lean_ctor_get(v_impl_256_, 4);
lean_dec(v_unused_384_);
v_unused_385_ = lean_ctor_get(v_impl_256_, 3);
lean_dec(v_unused_385_);
v_unused_386_ = lean_ctor_get(v_impl_256_, 0);
lean_dec(v_unused_386_);
v___x_374_ = v_impl_256_;
v_isShared_375_ = v_isSharedCheck_383_;
goto v_resetjp_373_;
}
else
{
lean_inc(v_v_372_);
lean_inc(v_k_371_);
lean_dec(v_impl_256_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_383_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
lean_object* v___x_376_; lean_object* v___x_378_; 
v___x_376_ = lean_unsigned_to_nat(3u);
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 4, v_l_341_);
lean_ctor_set(v___x_374_, 2, v_v_109_);
lean_ctor_set(v___x_374_, 1, v_k_108_);
lean_ctor_set(v___x_374_, 0, v___x_257_);
v___x_378_ = v___x_374_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_382_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_382_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_382_, 3, v_l_341_);
lean_ctor_set(v_reuseFailAlloc_382_, 4, v_l_341_);
v___x_378_ = v_reuseFailAlloc_382_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
lean_object* v___x_380_; 
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v_r_370_);
lean_ctor_set(v___x_113_, 3, v___x_378_);
lean_ctor_set(v___x_113_, 2, v_v_372_);
lean_ctor_set(v___x_113_, 1, v_k_371_);
lean_ctor_set(v___x_113_, 0, v___x_376_);
v___x_380_ = v___x_113_;
goto v_reusejp_379_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v___x_376_);
lean_ctor_set(v_reuseFailAlloc_381_, 1, v_k_371_);
lean_ctor_set(v_reuseFailAlloc_381_, 2, v_v_372_);
lean_ctor_set(v_reuseFailAlloc_381_, 3, v___x_378_);
lean_ctor_set(v_reuseFailAlloc_381_, 4, v_r_370_);
v___x_380_ = v_reuseFailAlloc_381_;
goto v_reusejp_379_;
}
v_reusejp_379_:
{
return v___x_380_;
}
}
}
}
else
{
lean_object* v___x_387_; lean_object* v___x_389_; 
v___x_387_ = lean_unsigned_to_nat(2u);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v_impl_256_);
lean_ctor_set(v___x_113_, 3, v_r_370_);
lean_ctor_set(v___x_113_, 0, v___x_387_);
v___x_389_ = v___x_113_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v___x_387_);
lean_ctor_set(v_reuseFailAlloc_390_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_390_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_390_, 3, v_r_370_);
lean_ctor_set(v_reuseFailAlloc_390_, 4, v_impl_256_);
v___x_389_ = v_reuseFailAlloc_390_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
return v___x_389_;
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
lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_392_ = lean_unsigned_to_nat(1u);
v___x_393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_393_, 0, v___x_392_);
lean_ctor_set(v___x_393_, 1, v_k_104_);
lean_ctor_set(v___x_393_, 2, v_v_105_);
lean_ctor_set(v___x_393_, 3, v_t_106_);
lean_ctor_set(v___x_393_, 4, v_t_106_);
return v___x_393_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(lean_object* v_k_394_, lean_object* v_t_395_){
_start:
{
if (!lean_is_scalar(v_t_395_))
{
lean_object* v_k_396_; lean_object* v_l_397_; lean_object* v_r_398_; uint8_t v___x_399_; 
v_k_396_ = lean_ctor_get(v_t_395_, 1);
v_l_397_ = lean_ctor_get(v_t_395_, 3);
v_r_398_ = lean_ctor_get(v_t_395_, 4);
v___x_399_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_394_, v_k_396_);
switch(v___x_399_)
{
case 0:
{
v_t_395_ = v_l_397_;
goto _start;
}
case 1:
{
uint8_t v___x_401_; 
v___x_401_ = 1;
return v___x_401_;
}
default: 
{
v_t_395_ = v_r_398_;
goto _start;
}
}
}
else
{
uint8_t v___x_403_; 
v___x_403_ = 0;
return v___x_403_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg___boxed(lean_object* v_k_404_, lean_object* v_t_405_){
_start:
{
uint8_t v_res_406_; lean_object* v_r_407_; 
v_res_406_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(v_k_404_, v_t_405_);
lean_dec(v_t_405_);
lean_dec(v_k_404_);
v_r_407_ = lean_box(v_res_406_);
return v_r_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectFnBody(lean_object* v_x_408_, lean_object* v_a_409_, lean_object* v_a_410_){
_start:
{
switch(lean_obj_tag(v_x_408_))
{
case 0:
{
lean_object* v_e_411_; lean_object* v_b_412_; lean_object* v_f_414_; lean_object* v___y_415_; lean_object* v___y_416_; 
v_e_411_ = lean_ctor_get(v_x_408_, 2);
lean_inc_ref(v_e_411_);
v_b_412_ = lean_ctor_get(v_x_408_, 3);
lean_inc(v_b_412_);
lean_dec_ref_known(v_x_408_, 4);
switch(lean_ptr_tag(v_e_411_))
{
case 6:
{
lean_object* v_c_434_; 
v_c_434_ = lean_ctor_get(v_e_411_, 0);
lean_inc(v_c_434_);
lean_dec_ref_known(v_e_411_, 3);
v_f_414_ = v_c_434_;
v___y_415_ = v_a_409_;
v___y_416_ = v_a_410_;
goto v___jp_413_;
}
case 7:
{
lean_object* v_c_435_; 
v_c_435_ = lean_ctor_get(v_e_411_, 0);
lean_inc(v_c_435_);
lean_dec_ref_known(v_e_411_, 3);
v_f_414_ = v_c_435_;
v___y_415_ = v_a_409_;
v___y_416_ = v_a_410_;
goto v___jp_413_;
}
default: 
{
lean_dec_ref(v_e_411_);
v_x_408_ = v_b_412_;
goto _start;
}
}
v___jp_413_:
{
lean_object* v_set_417_; lean_object* v_order_418_; uint8_t v___x_419_; 
v_set_417_ = lean_ctor_get(v___y_416_, 0);
v_order_418_ = lean_ctor_get(v___y_416_, 1);
v___x_419_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(v_f_414_, v_set_417_);
if (v___x_419_ == 0)
{
lean_object* v___x_421_; uint8_t v_isShared_422_; uint8_t v_isSharedCheck_430_; 
lean_inc_ref(v_order_418_);
lean_inc(v_set_417_);
v_isSharedCheck_430_ = !lean_is_exclusive(v___y_416_);
if (v_isSharedCheck_430_ == 0)
{
lean_object* v_unused_431_; lean_object* v_unused_432_; 
v_unused_431_ = lean_ctor_get(v___y_416_, 1);
lean_dec(v_unused_431_);
v_unused_432_ = lean_ctor_get(v___y_416_, 0);
lean_dec(v_unused_432_);
v___x_421_ = v___y_416_;
v_isShared_422_ = v_isSharedCheck_430_;
goto v_resetjp_420_;
}
else
{
lean_dec(v___y_416_);
v___x_421_ = lean_box(0);
v_isShared_422_ = v_isSharedCheck_430_;
goto v_resetjp_420_;
}
v_resetjp_420_:
{
lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_427_; 
v___x_423_ = lean_box(0);
lean_inc(v_f_414_);
v___x_424_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(v_f_414_, v___x_423_, v_set_417_);
v___x_425_ = lean_array_push(v_order_418_, v_f_414_);
if (v_isShared_422_ == 0)
{
lean_ctor_set(v___x_421_, 1, v___x_425_);
lean_ctor_set(v___x_421_, 0, v___x_424_);
v___x_427_ = v___x_421_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v___x_424_);
lean_ctor_set(v_reuseFailAlloc_429_, 1, v___x_425_);
v___x_427_ = v_reuseFailAlloc_429_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
v_x_408_ = v_b_412_;
v_a_409_ = v___y_415_;
v_a_410_ = v___x_427_;
goto _start;
}
}
}
else
{
lean_dec(v_f_414_);
v_x_408_ = v_b_412_;
v_a_409_ = v___y_415_;
v_a_410_ = v___y_416_;
goto _start;
}
}
}
case 1:
{
lean_object* v_v_437_; lean_object* v_b_438_; lean_object* v___x_439_; lean_object* v_snd_440_; 
v_v_437_ = lean_ctor_get(v_x_408_, 2);
lean_inc(v_v_437_);
v_b_438_ = lean_ctor_get(v_x_408_, 3);
lean_inc(v_b_438_);
lean_dec_ref_known(v_x_408_, 4);
v___x_439_ = l_Lean_IR_CollectUsedDecls_collectFnBody(v_v_437_, v_a_409_, v_a_410_);
v_snd_440_ = lean_ctor_get(v___x_439_, 1);
lean_inc(v_snd_440_);
lean_dec_ref(v___x_439_);
v_x_408_ = v_b_438_;
v_a_410_ = v_snd_440_;
goto _start;
}
case 9:
{
lean_object* v_cs_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; uint8_t v___x_446_; 
v_cs_442_ = lean_ctor_get(v_x_408_, 3);
lean_inc_ref(v_cs_442_);
lean_dec_ref_known(v_x_408_, 4);
v___x_443_ = lean_unsigned_to_nat(0u);
v___x_444_ = lean_array_get_size(v_cs_442_);
v___x_445_ = lean_box(0);
v___x_446_ = lean_nat_dec_lt(v___x_443_, v___x_444_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; 
lean_dec_ref(v_cs_442_);
v___x_447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_447_, 0, v___x_445_);
lean_ctor_set(v___x_447_, 1, v_a_410_);
return v___x_447_;
}
else
{
size_t v___x_448_; size_t v___x_449_; lean_object* v___x_450_; 
v___x_448_ = ((size_t)0ULL);
v___x_449_ = lean_usize_of_nat(v___x_444_);
v___x_450_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__2(v_cs_442_, v___x_448_, v___x_449_, v___x_445_, v_a_409_, v_a_410_);
lean_dec_ref(v_cs_442_);
return v___x_450_;
}
}
default: 
{
uint8_t v___x_451_; 
v___x_451_ = l_Lean_IR_FnBody_isTerminal(v_x_408_);
if (v___x_451_ == 0)
{
lean_object* v___x_452_; 
v___x_452_ = l_Lean_IR_FnBody_body(v_x_408_);
lean_dec(v_x_408_);
v_x_408_ = v___x_452_;
goto _start;
}
else
{
lean_object* v___x_454_; lean_object* v___x_455_; 
lean_dec(v_x_408_);
v___x_454_ = lean_box(0);
v___x_455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_455_, 0, v___x_454_);
lean_ctor_set(v___x_455_, 1, v_a_410_);
return v___x_455_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__2(lean_object* v_as_456_, size_t v_i_457_, size_t v_stop_458_, lean_object* v_b_459_, lean_object* v___y_460_, lean_object* v___y_461_){
_start:
{
uint8_t v___x_462_; 
v___x_462_ = lean_usize_dec_eq(v_i_457_, v_stop_458_);
if (v___x_462_ == 0)
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v_fst_466_; lean_object* v_snd_467_; size_t v___x_468_; size_t v___x_469_; 
v___x_463_ = lean_array_uget_borrowed(v_as_456_, v_i_457_);
v___x_464_ = l_Lean_IR_Alt_body(v___x_463_);
v___x_465_ = l_Lean_IR_CollectUsedDecls_collectFnBody(v___x_464_, v___y_460_, v___y_461_);
v_fst_466_ = lean_ctor_get(v___x_465_, 0);
lean_inc(v_fst_466_);
v_snd_467_ = lean_ctor_get(v___x_465_, 1);
lean_inc(v_snd_467_);
lean_dec_ref(v___x_465_);
v___x_468_ = ((size_t)1ULL);
v___x_469_ = lean_usize_add(v_i_457_, v___x_468_);
v_i_457_ = v___x_469_;
v_b_459_ = v_fst_466_;
v___y_461_ = v_snd_467_;
goto _start;
}
else
{
lean_object* v___x_471_; 
v___x_471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_471_, 0, v_b_459_);
lean_ctor_set(v___x_471_, 1, v___y_461_);
return v___x_471_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__2___boxed(lean_object* v_as_472_, lean_object* v_i_473_, lean_object* v_stop_474_, lean_object* v_b_475_, lean_object* v___y_476_, lean_object* v___y_477_){
_start:
{
size_t v_i_boxed_478_; size_t v_stop_boxed_479_; lean_object* v_res_480_; 
v_i_boxed_478_ = lean_unbox_usize(v_i_473_);
lean_dec(v_i_473_);
v_stop_boxed_479_ = lean_unbox_usize(v_stop_474_);
lean_dec(v_stop_474_);
v_res_480_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__2(v_as_472_, v_i_boxed_478_, v_stop_boxed_479_, v_b_475_, v___y_476_, v___y_477_);
lean_dec_ref(v___y_476_);
lean_dec_ref(v_as_472_);
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectFnBody___boxed(lean_object* v_x_481_, lean_object* v_a_482_, lean_object* v_a_483_){
_start:
{
lean_object* v_res_484_; 
v_res_484_ = l_Lean_IR_CollectUsedDecls_collectFnBody(v_x_481_, v_a_482_, v_a_483_);
lean_dec_ref(v_a_482_);
return v_res_484_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0(lean_object* v_00_u03b2_485_, lean_object* v_k_486_, lean_object* v_t_487_){
_start:
{
uint8_t v___x_488_; 
v___x_488_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(v_k_486_, v_t_487_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___boxed(lean_object* v_00_u03b2_489_, lean_object* v_k_490_, lean_object* v_t_491_){
_start:
{
uint8_t v_res_492_; lean_object* v_r_493_; 
v_res_492_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0(v_00_u03b2_489_, v_k_490_, v_t_491_);
lean_dec(v_t_491_);
lean_dec(v_k_490_);
v_r_493_ = lean_box(v_res_492_);
return v_r_493_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1(lean_object* v_00_u03b2_494_, lean_object* v_k_495_, lean_object* v_v_496_, lean_object* v_t_497_, lean_object* v_hl_498_){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(v_k_495_, v_v_496_, v_t_497_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectInitDecl(lean_object* v_fn_500_, lean_object* v_a_501_, lean_object* v_a_502_){
_start:
{
lean_object* v___x_503_; 
v___x_503_ = lean_get_init_fn_name_for(v_a_501_, v_fn_500_);
if (lean_obj_tag(v___x_503_) == 1)
{
lean_object* v_val_504_; lean_object* v_set_505_; lean_object* v_order_506_; lean_object* v___x_507_; uint8_t v___x_508_; 
v_val_504_ = lean_ctor_get(v___x_503_, 0);
lean_inc(v_val_504_);
lean_dec_ref_known(v___x_503_, 1);
v_set_505_ = lean_ctor_get(v_a_502_, 0);
v_order_506_ = lean_ctor_get(v_a_502_, 1);
v___x_507_ = lean_box(0);
v___x_508_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(v_val_504_, v_set_505_);
if (v___x_508_ == 0)
{
lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_518_; 
lean_inc_ref(v_order_506_);
lean_inc(v_set_505_);
v_isSharedCheck_518_ = !lean_is_exclusive(v_a_502_);
if (v_isSharedCheck_518_ == 0)
{
lean_object* v_unused_519_; lean_object* v_unused_520_; 
v_unused_519_ = lean_ctor_get(v_a_502_, 1);
lean_dec(v_unused_519_);
v_unused_520_ = lean_ctor_get(v_a_502_, 0);
lean_dec(v_unused_520_);
v___x_510_ = v_a_502_;
v_isShared_511_ = v_isSharedCheck_518_;
goto v_resetjp_509_;
}
else
{
lean_dec(v_a_502_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_518_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_515_; 
lean_inc(v_val_504_);
v___x_512_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(v_val_504_, v___x_507_, v_set_505_);
v___x_513_ = lean_array_push(v_order_506_, v_val_504_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 1, v___x_513_);
lean_ctor_set(v___x_510_, 0, v___x_512_);
v___x_515_ = v___x_510_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_512_);
lean_ctor_set(v_reuseFailAlloc_517_, 1, v___x_513_);
v___x_515_ = v_reuseFailAlloc_517_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
lean_object* v___x_516_; 
v___x_516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_516_, 0, v___x_507_);
lean_ctor_set(v___x_516_, 1, v___x_515_);
return v___x_516_;
}
}
}
else
{
lean_object* v___x_521_; 
lean_dec(v_val_504_);
v___x_521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_521_, 0, v___x_507_);
lean_ctor_set(v___x_521_, 1, v_a_502_);
return v___x_521_;
}
}
else
{
lean_object* v___x_522_; lean_object* v___x_523_; 
lean_dec(v___x_503_);
v___x_522_ = lean_box(0);
v___x_523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_523_, 0, v___x_522_);
lean_ctor_set(v___x_523_, 1, v_a_502_);
return v___x_523_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectInitDecl___boxed(lean_object* v_fn_524_, lean_object* v_a_525_, lean_object* v_a_526_){
_start:
{
lean_object* v_res_527_; 
v_res_527_ = l_Lean_IR_CollectUsedDecls_collectInitDecl(v_fn_524_, v_a_525_, v_a_526_);
lean_dec_ref(v_a_525_);
lean_dec(v_fn_524_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDecl(lean_object* v_x_528_, lean_object* v_a_529_, lean_object* v_a_530_){
_start:
{
if (lean_ptr_tag(v_x_528_) == 0)
{
lean_object* v_f_531_; lean_object* v_body_532_; lean_object* v___x_533_; lean_object* v_snd_534_; lean_object* v___x_535_; 
v_f_531_ = lean_ctor_get(v_x_528_, 0);
lean_inc(v_f_531_);
v_body_532_ = lean_ctor_get(v_x_528_, 3);
lean_inc(v_body_532_);
lean_dec_ref_known(v_x_528_, 5);
v___x_533_ = l_Lean_IR_CollectUsedDecls_collectInitDecl(v_f_531_, v_a_529_, v_a_530_);
lean_dec(v_f_531_);
v_snd_534_ = lean_ctor_get(v___x_533_, 1);
lean_inc(v_snd_534_);
lean_dec_ref(v___x_533_);
v___x_535_ = l_Lean_IR_CollectUsedDecls_collectFnBody(v_body_532_, v_a_529_, v_snd_534_);
return v___x_535_;
}
else
{
lean_object* v_f_536_; lean_object* v___x_537_; 
v_f_536_ = lean_ctor_get(v_x_528_, 0);
lean_inc(v_f_536_);
lean_dec_ref_known(v_x_528_, 4);
v___x_537_ = l_Lean_IR_CollectUsedDecls_collectInitDecl(v_f_536_, v_a_529_, v_a_530_);
lean_dec(v_f_536_);
return v___x_537_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDecl___boxed(lean_object* v_x_538_, lean_object* v_a_539_, lean_object* v_a_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l_Lean_IR_CollectUsedDecls_collectDecl(v_x_538_, v_a_539_, v_a_540_);
lean_dec_ref(v_a_539_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0(lean_object* v_as_542_, lean_object* v___y_543_, lean_object* v___y_544_){
_start:
{
if (!lean_is_scalar(v_as_542_))
{
lean_object* v_head_547_; lean_object* v_tail_548_; lean_object* v___x_549_; lean_object* v_snd_550_; lean_object* v_set_551_; lean_object* v_order_552_; lean_object* v___x_553_; uint8_t v___x_554_; 
v_head_547_ = lean_ctor_get(v_as_542_, 0);
lean_inc_n(v_head_547_, 2);
v_tail_548_ = lean_ctor_get(v_as_542_, 1);
lean_inc(v_tail_548_);
lean_dec_ref_known(v_as_542_, 2);
v___x_549_ = l_Lean_IR_CollectUsedDecls_collectDecl(v_head_547_, v___y_543_, v___y_544_);
v_snd_550_ = lean_ctor_get(v___x_549_, 1);
lean_inc(v_snd_550_);
lean_dec_ref(v___x_549_);
v_set_551_ = lean_ctor_get(v_snd_550_, 0);
v_order_552_ = lean_ctor_get(v_snd_550_, 1);
v___x_553_ = l_Lean_IR_Decl_name(v_head_547_);
lean_dec(v_head_547_);
v___x_554_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(v___x_553_, v_set_551_);
if (v___x_554_ == 0)
{
lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_565_; 
lean_inc_ref(v_order_552_);
lean_inc(v_set_551_);
v_isSharedCheck_565_ = !lean_is_exclusive(v_snd_550_);
if (v_isSharedCheck_565_ == 0)
{
lean_object* v_unused_566_; lean_object* v_unused_567_; 
v_unused_566_ = lean_ctor_get(v_snd_550_, 1);
lean_dec(v_unused_566_);
v_unused_567_ = lean_ctor_get(v_snd_550_, 0);
lean_dec(v_unused_567_);
v___x_556_ = v_snd_550_;
v_isShared_557_ = v_isSharedCheck_565_;
goto v_resetjp_555_;
}
else
{
lean_dec(v_snd_550_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_565_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_562_; 
v___x_558_ = lean_box(0);
lean_inc(v___x_553_);
v___x_559_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(v___x_553_, v___x_558_, v_set_551_);
v___x_560_ = lean_array_push(v_order_552_, v___x_553_);
if (v_isShared_557_ == 0)
{
lean_ctor_set(v___x_556_, 1, v___x_560_);
lean_ctor_set(v___x_556_, 0, v___x_559_);
v___x_562_ = v___x_556_;
goto v_reusejp_561_;
}
else
{
lean_object* v_reuseFailAlloc_564_; 
v_reuseFailAlloc_564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_564_, 0, v___x_559_);
lean_ctor_set(v_reuseFailAlloc_564_, 1, v___x_560_);
v___x_562_ = v_reuseFailAlloc_564_;
goto v_reusejp_561_;
}
v_reusejp_561_:
{
v_as_542_ = v_tail_548_;
v___y_544_ = v___x_562_;
goto _start;
}
}
}
else
{
lean_dec(v___x_553_);
v_as_542_ = v_tail_548_;
v___y_544_ = v_snd_550_;
goto _start;
}
}
else
{
lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_545_ = lean_box(0);
v___x_546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_546_, 0, v___x_545_);
lean_ctor_set(v___x_546_, 1, v___y_544_);
return v___x_546_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0___boxed(lean_object* v_as_569_, lean_object* v___y_570_, lean_object* v___y_571_){
_start:
{
lean_object* v_res_572_; 
v_res_572_ = l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0(v_as_569_, v___y_570_, v___y_571_);
lean_dec_ref(v___y_570_);
return v_res_572_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDeclLoop(lean_object* v_decls_573_, lean_object* v_a_574_, lean_object* v_a_575_){
_start:
{
lean_object* v___x_576_; 
v___x_576_ = l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0(v_decls_573_, v_a_574_, v_a_575_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDeclLoop___boxed(lean_object* v_decls_577_, lean_object* v_a_578_, lean_object* v_a_579_){
_start:
{
lean_object* v_res_580_; 
v_res_580_ = l_Lean_IR_CollectUsedDecls_collectDeclLoop(v_decls_577_, v_a_578_, v_a_579_);
lean_dec_ref(v_a_578_);
return v_res_580_;
}
}
static lean_object* _init_l_Lean_IR_collectUsedDecls___closed__1(void){
_start:
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_583_ = ((lean_object*)(l_Lean_IR_collectUsedDecls___closed__0));
v___x_584_ = l_Lean_NameSet_empty;
v___x_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_585_, 0, v___x_584_);
lean_ctor_set(v___x_585_, 1, v___x_583_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_collectUsedDecls(lean_object* v_env_586_, lean_object* v_decls_587_){
_start:
{
lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v_snd_590_; lean_object* v_order_591_; 
v___x_588_ = lean_obj_once(&l_Lean_IR_collectUsedDecls___closed__1, &l_Lean_IR_collectUsedDecls___closed__1_once, _init_l_Lean_IR_collectUsedDecls___closed__1);
v___x_589_ = l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0(v_decls_587_, v_env_586_, v___x_588_);
v_snd_590_ = lean_ctor_get(v___x_589_, 1);
lean_inc(v_snd_590_);
lean_dec_ref(v___x_589_);
v_order_591_ = lean_ctor_get(v_snd_590_, 1);
lean_inc_ref(v_order_591_);
lean_dec(v_snd_590_);
return v_order_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_collectUsedDecls___boxed(lean_object* v_env_592_, lean_object* v_decls_593_){
_start:
{
lean_object* v_res_594_; 
v_res_594_ = l_Lean_IR_collectUsedDecls(v_env_592_, v_decls_593_);
lean_dec_ref(v_env_592_);
return v_res_594_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectVar(lean_object* v_x_597_, lean_object* v_t_598_, lean_object* v_x_599_){
_start:
{
lean_object* v_fst_600_; lean_object* v_snd_601_; lean_object* v___x_603_; uint8_t v_isShared_604_; uint8_t v_isSharedCheck_611_; 
v_fst_600_ = lean_ctor_get(v_x_599_, 0);
v_snd_601_ = lean_ctor_get(v_x_599_, 1);
v_isSharedCheck_611_ = !lean_is_exclusive(v_x_599_);
if (v_isSharedCheck_611_ == 0)
{
v___x_603_ = v_x_599_;
v_isShared_604_ = v_isSharedCheck_611_;
goto v_resetjp_602_;
}
else
{
lean_inc(v_snd_601_);
lean_inc(v_fst_600_);
lean_dec(v_x_599_);
v___x_603_ = lean_box(0);
v_isShared_604_ = v_isSharedCheck_611_;
goto v_resetjp_602_;
}
v_resetjp_602_:
{
lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_609_; 
v___x_605_ = ((lean_object*)(l_Lean_IR_CollectMaps_collectVar___closed__0));
v___x_606_ = ((lean_object*)(l_Lean_IR_CollectMaps_collectVar___closed__1));
v___x_607_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_605_, v___x_606_, v_fst_600_, v_x_597_, v_t_598_);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 0, v___x_607_);
v___x_609_ = v___x_603_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_607_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_snd_601_);
v___x_609_ = v_reuseFailAlloc_610_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
return v___x_609_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_612_, lean_object* v_x_613_){
_start:
{
if (!lean_is_scalar(v_x_613_))
{
lean_object* v_key_614_; lean_object* v_value_615_; lean_object* v_tail_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_639_; 
v_key_614_ = lean_ctor_get(v_x_613_, 0);
v_value_615_ = lean_ctor_get(v_x_613_, 1);
v_tail_616_ = lean_ctor_get(v_x_613_, 2);
v_isSharedCheck_639_ = !lean_is_exclusive(v_x_613_);
if (v_isSharedCheck_639_ == 0)
{
v___x_618_ = v_x_613_;
v_isShared_619_ = v_isSharedCheck_639_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_tail_616_);
lean_inc(v_value_615_);
lean_inc(v_key_614_);
lean_dec(v_x_613_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_639_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v___x_620_; uint64_t v___x_621_; uint64_t v___x_622_; uint64_t v___x_623_; uint64_t v_fold_624_; uint64_t v___x_625_; uint64_t v___x_626_; uint64_t v___x_627_; size_t v___x_628_; size_t v___x_629_; size_t v___x_630_; size_t v___x_631_; size_t v___x_632_; lean_object* v___x_633_; lean_object* v___x_635_; 
v___x_620_ = lean_array_get_size(v_x_612_);
v___x_621_ = l_Lean_IR_instHashableVarId_hash(v_key_614_);
v___x_622_ = 32ULL;
v___x_623_ = lean_uint64_shift_right(v___x_621_, v___x_622_);
v_fold_624_ = lean_uint64_xor(v___x_621_, v___x_623_);
v___x_625_ = 16ULL;
v___x_626_ = lean_uint64_shift_right(v_fold_624_, v___x_625_);
v___x_627_ = lean_uint64_xor(v_fold_624_, v___x_626_);
v___x_628_ = lean_uint64_to_usize(v___x_627_);
v___x_629_ = lean_usize_of_nat(v___x_620_);
v___x_630_ = ((size_t)1ULL);
v___x_631_ = lean_usize_sub(v___x_629_, v___x_630_);
v___x_632_ = lean_usize_land(v___x_628_, v___x_631_);
v___x_633_ = lean_array_uget_borrowed(v_x_612_, v___x_632_);
lean_inc(v___x_633_);
if (v_isShared_619_ == 0)
{
lean_ctor_set(v___x_618_, 2, v___x_633_);
v___x_635_ = v___x_618_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v_key_614_);
lean_ctor_set(v_reuseFailAlloc_638_, 1, v_value_615_);
lean_ctor_set(v_reuseFailAlloc_638_, 2, v___x_633_);
v___x_635_ = v_reuseFailAlloc_638_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
lean_object* v___x_636_; 
v___x_636_ = lean_array_uset(v_x_612_, v___x_632_, v___x_635_);
v_x_612_ = v___x_636_;
v_x_613_ = v_tail_616_;
goto _start;
}
}
}
else
{
return v_x_612_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2___redArg(lean_object* v_i_640_, lean_object* v_source_641_, lean_object* v_target_642_){
_start:
{
lean_object* v___x_643_; uint8_t v___x_644_; 
v___x_643_ = lean_array_get_size(v_source_641_);
v___x_644_ = lean_nat_dec_lt(v_i_640_, v___x_643_);
if (v___x_644_ == 0)
{
lean_dec_ref(v_source_641_);
lean_dec(v_i_640_);
return v_target_642_;
}
else
{
lean_object* v_xs_645_; lean_object* v_es_646_; lean_object* v___x_647_; lean_object* v_source_648_; lean_object* v_target_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v_xs_645_ = lean_ensure_exclusive_array(v_source_641_);
v_es_646_ = lean_array_fget_borrowed(v_xs_645_, v_i_640_);
v___x_647_ = lean_box(0);
v_source_648_ = lean_array_fset_exclusive_no_dec(v_xs_645_, v_i_640_, v___x_647_);
v_target_649_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4___redArg(v_target_642_, v_es_646_);
v___x_650_ = lean_unsigned_to_nat(1u);
v___x_651_ = lean_nat_add(v_i_640_, v___x_650_);
lean_dec(v_i_640_);
v_i_640_ = v___x_651_;
v_source_641_ = v_source_648_;
v_target_642_ = v_target_649_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1___redArg(lean_object* v_data_653_){
_start:
{
lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v_nbuckets_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_654_ = lean_array_get_size(v_data_653_);
v___x_655_ = lean_unsigned_to_nat(2u);
v_nbuckets_656_ = lean_nat_mul(v___x_654_, v___x_655_);
v___x_657_ = lean_unsigned_to_nat(0u);
v___x_658_ = lean_box(0);
v___x_659_ = lean_mk_array(v_nbuckets_656_, v___x_658_);
v___x_660_ = lean_array_propagate_mark(v_data_653_, v___x_659_);
v___x_661_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2___redArg(v___x_657_, v_data_653_, v___x_660_);
return v___x_661_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg(lean_object* v_a_662_, lean_object* v_x_663_){
_start:
{
if (!lean_is_scalar(v_x_663_))
{
lean_object* v_key_665_; lean_object* v_tail_666_; uint8_t v___x_667_; 
v_key_665_ = lean_ctor_get(v_x_663_, 0);
v_tail_666_ = lean_ctor_get(v_x_663_, 2);
v___x_667_ = l_Lean_IR_instBEqVarId_beq(v_key_665_, v_a_662_);
if (v___x_667_ == 0)
{
v_x_663_ = v_tail_666_;
goto _start;
}
else
{
return v___x_667_;
}
}
else
{
uint8_t v___x_664_; 
v___x_664_ = 0;
return v___x_664_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg___boxed(lean_object* v_a_669_, lean_object* v_x_670_){
_start:
{
uint8_t v_res_671_; lean_object* v_r_672_; 
v_res_671_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg(v_a_669_, v_x_670_);
lean_dec(v_x_670_);
lean_dec(v_a_669_);
v_r_672_ = lean_box(v_res_671_);
return v_r_672_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2___redArg(lean_object* v_a_673_, lean_object* v_b_674_, lean_object* v_x_675_){
_start:
{
if (!lean_is_scalar(v_x_675_))
{
lean_object* v_key_676_; lean_object* v_value_677_; lean_object* v_tail_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_690_; 
v_key_676_ = lean_ctor_get(v_x_675_, 0);
v_value_677_ = lean_ctor_get(v_x_675_, 1);
v_tail_678_ = lean_ctor_get(v_x_675_, 2);
v_isSharedCheck_690_ = !lean_is_exclusive(v_x_675_);
if (v_isSharedCheck_690_ == 0)
{
v___x_680_ = v_x_675_;
v_isShared_681_ = v_isSharedCheck_690_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_tail_678_);
lean_inc(v_value_677_);
lean_inc(v_key_676_);
lean_dec(v_x_675_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_690_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
uint8_t v___x_682_; 
v___x_682_ = l_Lean_IR_instBEqVarId_beq(v_key_676_, v_a_673_);
if (v___x_682_ == 0)
{
lean_object* v___x_683_; lean_object* v___x_685_; 
v___x_683_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2___redArg(v_a_673_, v_b_674_, v_tail_678_);
if (v_isShared_681_ == 0)
{
lean_ctor_set(v___x_680_, 2, v___x_683_);
v___x_685_ = v___x_680_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_686_; 
v_reuseFailAlloc_686_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_686_, 0, v_key_676_);
lean_ctor_set(v_reuseFailAlloc_686_, 1, v_value_677_);
lean_ctor_set(v_reuseFailAlloc_686_, 2, v___x_683_);
v___x_685_ = v_reuseFailAlloc_686_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
return v___x_685_;
}
}
else
{
lean_object* v___x_688_; 
lean_dec(v_value_677_);
lean_dec(v_key_676_);
if (v_isShared_681_ == 0)
{
lean_ctor_set(v___x_680_, 1, v_b_674_);
lean_ctor_set(v___x_680_, 0, v_a_673_);
v___x_688_ = v___x_680_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_a_673_);
lean_ctor_set(v_reuseFailAlloc_689_, 1, v_b_674_);
lean_ctor_set(v_reuseFailAlloc_689_, 2, v_tail_678_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
return v___x_688_;
}
}
}
}
else
{
lean_dec(v_b_674_);
lean_dec(v_a_673_);
return v_x_675_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0___redArg(lean_object* v_m_691_, lean_object* v_a_692_, lean_object* v_b_693_){
_start:
{
lean_object* v_size_694_; lean_object* v_buckets_695_; lean_object* v___x_697_; uint8_t v_isShared_698_; uint8_t v_isSharedCheck_738_; 
v_size_694_ = lean_ctor_get(v_m_691_, 0);
v_buckets_695_ = lean_ctor_get(v_m_691_, 1);
v_isSharedCheck_738_ = !lean_is_exclusive(v_m_691_);
if (v_isSharedCheck_738_ == 0)
{
v___x_697_ = v_m_691_;
v_isShared_698_ = v_isSharedCheck_738_;
goto v_resetjp_696_;
}
else
{
lean_inc(v_buckets_695_);
lean_inc(v_size_694_);
lean_dec(v_m_691_);
v___x_697_ = lean_box(0);
v_isShared_698_ = v_isSharedCheck_738_;
goto v_resetjp_696_;
}
v_resetjp_696_:
{
lean_object* v___x_699_; uint64_t v___x_700_; uint64_t v___x_701_; uint64_t v___x_702_; uint64_t v_fold_703_; uint64_t v___x_704_; uint64_t v___x_705_; uint64_t v___x_706_; size_t v___x_707_; size_t v___x_708_; size_t v___x_709_; size_t v___x_710_; size_t v___x_711_; lean_object* v_bkt_712_; uint8_t v___x_713_; 
v___x_699_ = lean_array_get_size(v_buckets_695_);
v___x_700_ = l_Lean_IR_instHashableVarId_hash(v_a_692_);
v___x_701_ = 32ULL;
v___x_702_ = lean_uint64_shift_right(v___x_700_, v___x_701_);
v_fold_703_ = lean_uint64_xor(v___x_700_, v___x_702_);
v___x_704_ = 16ULL;
v___x_705_ = lean_uint64_shift_right(v_fold_703_, v___x_704_);
v___x_706_ = lean_uint64_xor(v_fold_703_, v___x_705_);
v___x_707_ = lean_uint64_to_usize(v___x_706_);
v___x_708_ = lean_usize_of_nat(v___x_699_);
v___x_709_ = ((size_t)1ULL);
v___x_710_ = lean_usize_sub(v___x_708_, v___x_709_);
v___x_711_ = lean_usize_land(v___x_707_, v___x_710_);
v_bkt_712_ = lean_array_uget_borrowed(v_buckets_695_, v___x_711_);
v___x_713_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg(v_a_692_, v_bkt_712_);
if (v___x_713_ == 0)
{
lean_object* v___x_714_; lean_object* v_size_x27_715_; lean_object* v___x_716_; lean_object* v_buckets_x27_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; uint8_t v___x_723_; 
v___x_714_ = lean_unsigned_to_nat(1u);
v_size_x27_715_ = lean_nat_add(v_size_694_, v___x_714_);
lean_dec(v_size_694_);
lean_inc(v_bkt_712_);
v___x_716_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_716_, 0, v_a_692_);
lean_ctor_set(v___x_716_, 1, v_b_693_);
lean_ctor_set(v___x_716_, 2, v_bkt_712_);
v_buckets_x27_717_ = lean_array_uset(v_buckets_695_, v___x_711_, v___x_716_);
v___x_718_ = lean_unsigned_to_nat(4u);
v___x_719_ = lean_nat_mul(v_size_x27_715_, v___x_718_);
v___x_720_ = lean_unsigned_to_nat(3u);
v___x_721_ = lean_nat_div(v___x_719_, v___x_720_);
lean_dec(v___x_719_);
v___x_722_ = lean_array_get_size(v_buckets_x27_717_);
v___x_723_ = lean_nat_dec_le(v___x_721_, v___x_722_);
lean_dec(v___x_721_);
if (v___x_723_ == 0)
{
lean_object* v_val_724_; lean_object* v___x_726_; 
v_val_724_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1___redArg(v_buckets_x27_717_);
if (v_isShared_698_ == 0)
{
lean_ctor_set(v___x_697_, 1, v_val_724_);
lean_ctor_set(v___x_697_, 0, v_size_x27_715_);
v___x_726_ = v___x_697_;
goto v_reusejp_725_;
}
else
{
lean_object* v_reuseFailAlloc_727_; 
v_reuseFailAlloc_727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_727_, 0, v_size_x27_715_);
lean_ctor_set(v_reuseFailAlloc_727_, 1, v_val_724_);
v___x_726_ = v_reuseFailAlloc_727_;
goto v_reusejp_725_;
}
v_reusejp_725_:
{
return v___x_726_;
}
}
else
{
lean_object* v___x_729_; 
if (v_isShared_698_ == 0)
{
lean_ctor_set(v___x_697_, 1, v_buckets_x27_717_);
lean_ctor_set(v___x_697_, 0, v_size_x27_715_);
v___x_729_ = v___x_697_;
goto v_reusejp_728_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v_size_x27_715_);
lean_ctor_set(v_reuseFailAlloc_730_, 1, v_buckets_x27_717_);
v___x_729_ = v_reuseFailAlloc_730_;
goto v_reusejp_728_;
}
v_reusejp_728_:
{
return v___x_729_;
}
}
}
else
{
lean_object* v___x_731_; lean_object* v_buckets_x27_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_736_; 
lean_inc(v_bkt_712_);
v___x_731_ = lean_box(0);
v_buckets_x27_732_ = lean_array_uset(v_buckets_695_, v___x_711_, v___x_731_);
v___x_733_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2___redArg(v_a_692_, v_b_693_, v_bkt_712_);
v___x_734_ = lean_array_uset(v_buckets_x27_732_, v___x_711_, v___x_733_);
if (v_isShared_698_ == 0)
{
lean_ctor_set(v___x_697_, 1, v___x_734_);
v___x_736_ = v___x_697_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v_size_694_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v___x_734_);
v___x_736_ = v_reuseFailAlloc_737_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
return v___x_736_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1(lean_object* v_as_739_, size_t v_i_740_, size_t v_stop_741_, lean_object* v_b_742_){
_start:
{
uint8_t v___x_743_; 
v___x_743_ = lean_usize_dec_eq(v_i_740_, v_stop_741_);
if (v___x_743_ == 0)
{
lean_object* v_fst_744_; lean_object* v_snd_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_759_; 
v_fst_744_ = lean_ctor_get(v_b_742_, 0);
v_snd_745_ = lean_ctor_get(v_b_742_, 1);
v_isSharedCheck_759_ = !lean_is_exclusive(v_b_742_);
if (v_isSharedCheck_759_ == 0)
{
v___x_747_ = v_b_742_;
v_isShared_748_ = v_isSharedCheck_759_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_snd_745_);
lean_inc(v_fst_744_);
lean_dec(v_b_742_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_759_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v___x_749_; lean_object* v_x_750_; lean_object* v_ty_751_; lean_object* v___x_752_; lean_object* v___x_754_; 
v___x_749_ = lean_array_uget_borrowed(v_as_739_, v_i_740_);
v_x_750_ = lean_ctor_get(v___x_749_, 0);
v_ty_751_ = lean_ctor_get(v___x_749_, 1);
lean_inc(v_ty_751_);
lean_inc(v_x_750_);
v___x_752_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0___redArg(v_fst_744_, v_x_750_, v_ty_751_);
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 0, v___x_752_);
v___x_754_ = v___x_747_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v___x_752_);
lean_ctor_set(v_reuseFailAlloc_758_, 1, v_snd_745_);
v___x_754_ = v_reuseFailAlloc_758_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
size_t v___x_755_; size_t v___x_756_; 
v___x_755_ = ((size_t)1ULL);
v___x_756_ = lean_usize_add(v_i_740_, v___x_755_);
v_i_740_ = v___x_756_;
v_b_742_ = v___x_754_;
goto _start;
}
}
}
else
{
return v_b_742_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1___boxed(lean_object* v_as_760_, lean_object* v_i_761_, lean_object* v_stop_762_, lean_object* v_b_763_){
_start:
{
size_t v_i_boxed_764_; size_t v_stop_boxed_765_; lean_object* v_res_766_; 
v_i_boxed_764_ = lean_unbox_usize(v_i_761_);
lean_dec(v_i_761_);
v_stop_boxed_765_ = lean_unbox_usize(v_stop_762_);
lean_dec(v_stop_762_);
v_res_766_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1(v_as_760_, v_i_boxed_764_, v_stop_boxed_765_, v_b_763_);
lean_dec_ref(v_as_760_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectParams(lean_object* v_ps_767_, lean_object* v_s_768_){
_start:
{
lean_object* v___x_769_; lean_object* v___x_770_; uint8_t v___x_771_; 
v___x_769_ = lean_unsigned_to_nat(0u);
v___x_770_ = lean_array_get_size(v_ps_767_);
v___x_771_ = lean_nat_dec_lt(v___x_769_, v___x_770_);
if (v___x_771_ == 0)
{
return v_s_768_;
}
else
{
size_t v___x_772_; size_t v___x_773_; lean_object* v___x_774_; 
v___x_772_ = ((size_t)0ULL);
v___x_773_ = lean_usize_of_nat(v___x_770_);
v___x_774_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1(v_ps_767_, v___x_772_, v___x_773_, v_s_768_);
return v___x_774_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectParams___boxed(lean_object* v_ps_775_, lean_object* v_s_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = l_Lean_IR_CollectMaps_collectParams(v_ps_775_, v_s_776_);
lean_dec_ref(v_ps_775_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0(lean_object* v_00_u03b2_778_, lean_object* v_m_779_, lean_object* v_a_780_, lean_object* v_b_781_){
_start:
{
lean_object* v___x_782_; 
v___x_782_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0___redArg(v_m_779_, v_a_780_, v_b_781_);
return v___x_782_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0(lean_object* v_00_u03b2_783_, lean_object* v_a_784_, lean_object* v_x_785_){
_start:
{
uint8_t v___x_786_; 
v___x_786_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg(v_a_784_, v_x_785_);
return v___x_786_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___boxed(lean_object* v_00_u03b2_787_, lean_object* v_a_788_, lean_object* v_x_789_){
_start:
{
uint8_t v_res_790_; lean_object* v_r_791_; 
v_res_790_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0(v_00_u03b2_787_, v_a_788_, v_x_789_);
lean_dec(v_x_789_);
lean_dec(v_a_788_);
v_r_791_ = lean_box(v_res_790_);
return v_r_791_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1(lean_object* v_00_u03b2_792_, lean_object* v_data_793_){
_start:
{
lean_object* v___x_794_; 
v___x_794_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1___redArg(v_data_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2(lean_object* v_00_u03b2_795_, lean_object* v_a_796_, lean_object* v_b_797_, lean_object* v_x_798_){
_start:
{
lean_object* v___x_799_; 
v___x_799_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2___redArg(v_a_796_, v_b_797_, v_x_798_);
return v___x_799_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_800_, lean_object* v_i_801_, lean_object* v_source_802_, lean_object* v_target_803_){
_start:
{
lean_object* v___x_804_; 
v___x_804_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2___redArg(v_i_801_, v_source_802_, v_target_803_);
return v___x_804_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_805_, lean_object* v_x_806_, lean_object* v_x_807_){
_start:
{
lean_object* v___x_808_; 
v___x_808_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4___redArg(v_x_806_, v_x_807_);
return v___x_808_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectJP(lean_object* v_j_811_, lean_object* v_xs_812_, lean_object* v_x_813_){
_start:
{
lean_object* v_fst_814_; lean_object* v_snd_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_825_; 
v_fst_814_ = lean_ctor_get(v_x_813_, 0);
v_snd_815_ = lean_ctor_get(v_x_813_, 1);
v_isSharedCheck_825_ = !lean_is_exclusive(v_x_813_);
if (v_isSharedCheck_825_ == 0)
{
v___x_817_ = v_x_813_;
v_isShared_818_ = v_isSharedCheck_825_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_snd_815_);
lean_inc(v_fst_814_);
lean_dec(v_x_813_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_825_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_823_; 
v___x_819_ = ((lean_object*)(l_Lean_IR_CollectMaps_collectJP___closed__0));
v___x_820_ = ((lean_object*)(l_Lean_IR_CollectMaps_collectJP___closed__1));
v___x_821_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_819_, v___x_820_, v_snd_815_, v_j_811_, v_xs_812_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_821_);
v___x_823_ = v___x_817_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_824_; 
v_reuseFailAlloc_824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_824_, 0, v_fst_814_);
lean_ctor_set(v_reuseFailAlloc_824_, 1, v___x_821_);
v___x_823_ = v_reuseFailAlloc_824_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
return v___x_823_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg(lean_object* v_a_826_, lean_object* v_x_827_){
_start:
{
if (!lean_is_scalar(v_x_827_))
{
lean_object* v_key_829_; lean_object* v_tail_830_; uint8_t v___x_831_; 
v_key_829_ = lean_ctor_get(v_x_827_, 0);
v_tail_830_ = lean_ctor_get(v_x_827_, 2);
v___x_831_ = l_Lean_IR_instBEqJoinPointId_beq(v_key_829_, v_a_826_);
if (v___x_831_ == 0)
{
v_x_827_ = v_tail_830_;
goto _start;
}
else
{
return v___x_831_;
}
}
else
{
uint8_t v___x_828_; 
v___x_828_ = 0;
return v___x_828_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg___boxed(lean_object* v_a_833_, lean_object* v_x_834_){
_start:
{
uint8_t v_res_835_; lean_object* v_r_836_; 
v_res_835_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg(v_a_833_, v_x_834_);
lean_dec(v_x_834_);
lean_dec(v_a_833_);
v_r_836_ = lean_box(v_res_835_);
return v_r_836_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_837_, lean_object* v_x_838_){
_start:
{
if (!lean_is_scalar(v_x_838_))
{
lean_object* v_key_839_; lean_object* v_value_840_; lean_object* v_tail_841_; lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_864_; 
v_key_839_ = lean_ctor_get(v_x_838_, 0);
v_value_840_ = lean_ctor_get(v_x_838_, 1);
v_tail_841_ = lean_ctor_get(v_x_838_, 2);
v_isSharedCheck_864_ = !lean_is_exclusive(v_x_838_);
if (v_isSharedCheck_864_ == 0)
{
v___x_843_ = v_x_838_;
v_isShared_844_ = v_isSharedCheck_864_;
goto v_resetjp_842_;
}
else
{
lean_inc(v_tail_841_);
lean_inc(v_value_840_);
lean_inc(v_key_839_);
lean_dec(v_x_838_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_864_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v___x_845_; uint64_t v___x_846_; uint64_t v___x_847_; uint64_t v___x_848_; uint64_t v_fold_849_; uint64_t v___x_850_; uint64_t v___x_851_; uint64_t v___x_852_; size_t v___x_853_; size_t v___x_854_; size_t v___x_855_; size_t v___x_856_; size_t v___x_857_; lean_object* v___x_858_; lean_object* v___x_860_; 
v___x_845_ = lean_array_get_size(v_x_837_);
v___x_846_ = l_Lean_IR_instHashableJoinPointId_hash(v_key_839_);
v___x_847_ = 32ULL;
v___x_848_ = lean_uint64_shift_right(v___x_846_, v___x_847_);
v_fold_849_ = lean_uint64_xor(v___x_846_, v___x_848_);
v___x_850_ = 16ULL;
v___x_851_ = lean_uint64_shift_right(v_fold_849_, v___x_850_);
v___x_852_ = lean_uint64_xor(v_fold_849_, v___x_851_);
v___x_853_ = lean_uint64_to_usize(v___x_852_);
v___x_854_ = lean_usize_of_nat(v___x_845_);
v___x_855_ = ((size_t)1ULL);
v___x_856_ = lean_usize_sub(v___x_854_, v___x_855_);
v___x_857_ = lean_usize_land(v___x_853_, v___x_856_);
v___x_858_ = lean_array_uget_borrowed(v_x_837_, v___x_857_);
lean_inc(v___x_858_);
if (v_isShared_844_ == 0)
{
lean_ctor_set(v___x_843_, 2, v___x_858_);
v___x_860_ = v___x_843_;
goto v_reusejp_859_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_key_839_);
lean_ctor_set(v_reuseFailAlloc_863_, 1, v_value_840_);
lean_ctor_set(v_reuseFailAlloc_863_, 2, v___x_858_);
v___x_860_ = v_reuseFailAlloc_863_;
goto v_reusejp_859_;
}
v_reusejp_859_:
{
lean_object* v___x_861_; 
v___x_861_ = lean_array_uset(v_x_837_, v___x_857_, v___x_860_);
v_x_837_ = v___x_861_;
v_x_838_ = v_tail_841_;
goto _start;
}
}
}
else
{
return v_x_837_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2___redArg(lean_object* v_i_865_, lean_object* v_source_866_, lean_object* v_target_867_){
_start:
{
lean_object* v___x_868_; uint8_t v___x_869_; 
v___x_868_ = lean_array_get_size(v_source_866_);
v___x_869_ = lean_nat_dec_lt(v_i_865_, v___x_868_);
if (v___x_869_ == 0)
{
lean_dec_ref(v_source_866_);
lean_dec(v_i_865_);
return v_target_867_;
}
else
{
lean_object* v_xs_870_; lean_object* v_es_871_; lean_object* v___x_872_; lean_object* v_source_873_; lean_object* v_target_874_; lean_object* v___x_875_; lean_object* v___x_876_; 
v_xs_870_ = lean_ensure_exclusive_array(v_source_866_);
v_es_871_ = lean_array_fget_borrowed(v_xs_870_, v_i_865_);
v___x_872_ = lean_box(0);
v_source_873_ = lean_array_fset_exclusive_no_dec(v_xs_870_, v_i_865_, v___x_872_);
v_target_874_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4___redArg(v_target_867_, v_es_871_);
v___x_875_ = lean_unsigned_to_nat(1u);
v___x_876_ = lean_nat_add(v_i_865_, v___x_875_);
lean_dec(v_i_865_);
v_i_865_ = v___x_876_;
v_source_866_ = v_source_873_;
v_target_867_ = v_target_874_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1___redArg(lean_object* v_data_878_){
_start:
{
lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v_nbuckets_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_879_ = lean_array_get_size(v_data_878_);
v___x_880_ = lean_unsigned_to_nat(2u);
v_nbuckets_881_ = lean_nat_mul(v___x_879_, v___x_880_);
v___x_882_ = lean_unsigned_to_nat(0u);
v___x_883_ = lean_box(0);
v___x_884_ = lean_mk_array(v_nbuckets_881_, v___x_883_);
v___x_885_ = lean_array_propagate_mark(v_data_878_, v___x_884_);
v___x_886_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2___redArg(v___x_882_, v_data_878_, v___x_885_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2___redArg(lean_object* v_a_887_, lean_object* v_b_888_, lean_object* v_x_889_){
_start:
{
if (!lean_is_scalar(v_x_889_))
{
lean_object* v_key_890_; lean_object* v_value_891_; lean_object* v_tail_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_904_; 
v_key_890_ = lean_ctor_get(v_x_889_, 0);
v_value_891_ = lean_ctor_get(v_x_889_, 1);
v_tail_892_ = lean_ctor_get(v_x_889_, 2);
v_isSharedCheck_904_ = !lean_is_exclusive(v_x_889_);
if (v_isSharedCheck_904_ == 0)
{
v___x_894_ = v_x_889_;
v_isShared_895_ = v_isSharedCheck_904_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_tail_892_);
lean_inc(v_value_891_);
lean_inc(v_key_890_);
lean_dec(v_x_889_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_904_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
uint8_t v___x_896_; 
v___x_896_ = l_Lean_IR_instBEqJoinPointId_beq(v_key_890_, v_a_887_);
if (v___x_896_ == 0)
{
lean_object* v___x_897_; lean_object* v___x_899_; 
v___x_897_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2___redArg(v_a_887_, v_b_888_, v_tail_892_);
if (v_isShared_895_ == 0)
{
lean_ctor_set(v___x_894_, 2, v___x_897_);
v___x_899_ = v___x_894_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v_key_890_);
lean_ctor_set(v_reuseFailAlloc_900_, 1, v_value_891_);
lean_ctor_set(v_reuseFailAlloc_900_, 2, v___x_897_);
v___x_899_ = v_reuseFailAlloc_900_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
return v___x_899_;
}
}
else
{
lean_object* v___x_902_; 
lean_dec(v_value_891_);
lean_dec(v_key_890_);
if (v_isShared_895_ == 0)
{
lean_ctor_set(v___x_894_, 1, v_b_888_);
lean_ctor_set(v___x_894_, 0, v_a_887_);
v___x_902_ = v___x_894_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v_a_887_);
lean_ctor_set(v_reuseFailAlloc_903_, 1, v_b_888_);
lean_ctor_set(v_reuseFailAlloc_903_, 2, v_tail_892_);
v___x_902_ = v_reuseFailAlloc_903_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
return v___x_902_;
}
}
}
}
else
{
lean_dec(v_b_888_);
lean_dec(v_a_887_);
return v_x_889_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0___redArg(lean_object* v_m_905_, lean_object* v_a_906_, lean_object* v_b_907_){
_start:
{
lean_object* v_size_908_; lean_object* v_buckets_909_; lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_952_; 
v_size_908_ = lean_ctor_get(v_m_905_, 0);
v_buckets_909_ = lean_ctor_get(v_m_905_, 1);
v_isSharedCheck_952_ = !lean_is_exclusive(v_m_905_);
if (v_isSharedCheck_952_ == 0)
{
v___x_911_ = v_m_905_;
v_isShared_912_ = v_isSharedCheck_952_;
goto v_resetjp_910_;
}
else
{
lean_inc(v_buckets_909_);
lean_inc(v_size_908_);
lean_dec(v_m_905_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_952_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
lean_object* v___x_913_; uint64_t v___x_914_; uint64_t v___x_915_; uint64_t v___x_916_; uint64_t v_fold_917_; uint64_t v___x_918_; uint64_t v___x_919_; uint64_t v___x_920_; size_t v___x_921_; size_t v___x_922_; size_t v___x_923_; size_t v___x_924_; size_t v___x_925_; lean_object* v_bkt_926_; uint8_t v___x_927_; 
v___x_913_ = lean_array_get_size(v_buckets_909_);
v___x_914_ = l_Lean_IR_instHashableJoinPointId_hash(v_a_906_);
v___x_915_ = 32ULL;
v___x_916_ = lean_uint64_shift_right(v___x_914_, v___x_915_);
v_fold_917_ = lean_uint64_xor(v___x_914_, v___x_916_);
v___x_918_ = 16ULL;
v___x_919_ = lean_uint64_shift_right(v_fold_917_, v___x_918_);
v___x_920_ = lean_uint64_xor(v_fold_917_, v___x_919_);
v___x_921_ = lean_uint64_to_usize(v___x_920_);
v___x_922_ = lean_usize_of_nat(v___x_913_);
v___x_923_ = ((size_t)1ULL);
v___x_924_ = lean_usize_sub(v___x_922_, v___x_923_);
v___x_925_ = lean_usize_land(v___x_921_, v___x_924_);
v_bkt_926_ = lean_array_uget_borrowed(v_buckets_909_, v___x_925_);
v___x_927_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg(v_a_906_, v_bkt_926_);
if (v___x_927_ == 0)
{
lean_object* v___x_928_; lean_object* v_size_x27_929_; lean_object* v___x_930_; lean_object* v_buckets_x27_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; uint8_t v___x_937_; 
v___x_928_ = lean_unsigned_to_nat(1u);
v_size_x27_929_ = lean_nat_add(v_size_908_, v___x_928_);
lean_dec(v_size_908_);
lean_inc(v_bkt_926_);
v___x_930_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_930_, 0, v_a_906_);
lean_ctor_set(v___x_930_, 1, v_b_907_);
lean_ctor_set(v___x_930_, 2, v_bkt_926_);
v_buckets_x27_931_ = lean_array_uset(v_buckets_909_, v___x_925_, v___x_930_);
v___x_932_ = lean_unsigned_to_nat(4u);
v___x_933_ = lean_nat_mul(v_size_x27_929_, v___x_932_);
v___x_934_ = lean_unsigned_to_nat(3u);
v___x_935_ = lean_nat_div(v___x_933_, v___x_934_);
lean_dec(v___x_933_);
v___x_936_ = lean_array_get_size(v_buckets_x27_931_);
v___x_937_ = lean_nat_dec_le(v___x_935_, v___x_936_);
lean_dec(v___x_935_);
if (v___x_937_ == 0)
{
lean_object* v_val_938_; lean_object* v___x_940_; 
v_val_938_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1___redArg(v_buckets_x27_931_);
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 1, v_val_938_);
lean_ctor_set(v___x_911_, 0, v_size_x27_929_);
v___x_940_ = v___x_911_;
goto v_reusejp_939_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v_size_x27_929_);
lean_ctor_set(v_reuseFailAlloc_941_, 1, v_val_938_);
v___x_940_ = v_reuseFailAlloc_941_;
goto v_reusejp_939_;
}
v_reusejp_939_:
{
return v___x_940_;
}
}
else
{
lean_object* v___x_943_; 
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 1, v_buckets_x27_931_);
lean_ctor_set(v___x_911_, 0, v_size_x27_929_);
v___x_943_ = v___x_911_;
goto v_reusejp_942_;
}
else
{
lean_object* v_reuseFailAlloc_944_; 
v_reuseFailAlloc_944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_944_, 0, v_size_x27_929_);
lean_ctor_set(v_reuseFailAlloc_944_, 1, v_buckets_x27_931_);
v___x_943_ = v_reuseFailAlloc_944_;
goto v_reusejp_942_;
}
v_reusejp_942_:
{
return v___x_943_;
}
}
}
else
{
lean_object* v___x_945_; lean_object* v_buckets_x27_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_950_; 
lean_inc(v_bkt_926_);
v___x_945_ = lean_box(0);
v_buckets_x27_946_ = lean_array_uset(v_buckets_909_, v___x_925_, v___x_945_);
v___x_947_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2___redArg(v_a_906_, v_b_907_, v_bkt_926_);
v___x_948_ = lean_array_uset(v_buckets_x27_946_, v___x_925_, v___x_947_);
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 1, v___x_948_);
v___x_950_ = v___x_911_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_951_; 
v_reuseFailAlloc_951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_951_, 0, v_size_908_);
lean_ctor_set(v_reuseFailAlloc_951_, 1, v___x_948_);
v___x_950_ = v_reuseFailAlloc_951_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
return v___x_950_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectFnBody(lean_object* v_x_953_, lean_object* v_a_954_){
_start:
{
switch(lean_obj_tag(v_x_953_))
{
case 0:
{
lean_object* v_x_955_; lean_object* v_ty_956_; lean_object* v_b_957_; lean_object* v___x_958_; lean_object* v_fst_959_; lean_object* v_snd_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_968_; 
v_x_955_ = lean_ctor_get(v_x_953_, 0);
lean_inc(v_x_955_);
v_ty_956_ = lean_ctor_get(v_x_953_, 1);
lean_inc(v_ty_956_);
v_b_957_ = lean_ctor_get(v_x_953_, 3);
lean_inc(v_b_957_);
lean_dec_ref_known(v_x_953_, 4);
v___x_958_ = l_Lean_IR_CollectMaps_collectFnBody(v_b_957_, v_a_954_);
v_fst_959_ = lean_ctor_get(v___x_958_, 0);
v_snd_960_ = lean_ctor_get(v___x_958_, 1);
v_isSharedCheck_968_ = !lean_is_exclusive(v___x_958_);
if (v_isSharedCheck_968_ == 0)
{
v___x_962_ = v___x_958_;
v_isShared_963_ = v_isSharedCheck_968_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_snd_960_);
lean_inc(v_fst_959_);
lean_dec(v___x_958_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_968_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_964_; lean_object* v___x_966_; 
v___x_964_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0___redArg(v_fst_959_, v_x_955_, v_ty_956_);
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 0, v___x_964_);
v___x_966_ = v___x_962_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v___x_964_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v_snd_960_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
return v___x_966_;
}
}
}
case 1:
{
lean_object* v_j_969_; lean_object* v_xs_970_; lean_object* v_v_971_; lean_object* v_b_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v_fst_976_; lean_object* v_snd_977_; lean_object* v___x_979_; uint8_t v_isShared_980_; uint8_t v_isSharedCheck_985_; 
v_j_969_ = lean_ctor_get(v_x_953_, 0);
lean_inc(v_j_969_);
v_xs_970_ = lean_ctor_get(v_x_953_, 1);
lean_inc_ref(v_xs_970_);
v_v_971_ = lean_ctor_get(v_x_953_, 2);
lean_inc(v_v_971_);
v_b_972_ = lean_ctor_get(v_x_953_, 3);
lean_inc(v_b_972_);
lean_dec_ref_known(v_x_953_, 4);
v___x_973_ = l_Lean_IR_CollectMaps_collectFnBody(v_b_972_, v_a_954_);
v___x_974_ = l_Lean_IR_CollectMaps_collectFnBody(v_v_971_, v___x_973_);
v___x_975_ = l_Lean_IR_CollectMaps_collectParams(v_xs_970_, v___x_974_);
v_fst_976_ = lean_ctor_get(v___x_975_, 0);
v_snd_977_ = lean_ctor_get(v___x_975_, 1);
v_isSharedCheck_985_ = !lean_is_exclusive(v___x_975_);
if (v_isSharedCheck_985_ == 0)
{
v___x_979_ = v___x_975_;
v_isShared_980_ = v_isSharedCheck_985_;
goto v_resetjp_978_;
}
else
{
lean_inc(v_snd_977_);
lean_inc(v_fst_976_);
lean_dec(v___x_975_);
v___x_979_ = lean_box(0);
v_isShared_980_ = v_isSharedCheck_985_;
goto v_resetjp_978_;
}
v_resetjp_978_:
{
lean_object* v___x_981_; lean_object* v___x_983_; 
v___x_981_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0___redArg(v_snd_977_, v_j_969_, v_xs_970_);
if (v_isShared_980_ == 0)
{
lean_ctor_set(v___x_979_, 1, v___x_981_);
v___x_983_ = v___x_979_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v_fst_976_);
lean_ctor_set(v_reuseFailAlloc_984_, 1, v___x_981_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
}
case 9:
{
lean_object* v_cs_986_; lean_object* v___x_987_; lean_object* v___x_988_; uint8_t v___x_989_; 
v_cs_986_ = lean_ctor_get(v_x_953_, 3);
lean_inc_ref(v_cs_986_);
lean_dec_ref_known(v_x_953_, 4);
v___x_987_ = lean_unsigned_to_nat(0u);
v___x_988_ = lean_array_get_size(v_cs_986_);
v___x_989_ = lean_nat_dec_lt(v___x_987_, v___x_988_);
if (v___x_989_ == 0)
{
lean_dec_ref(v_cs_986_);
return v_a_954_;
}
else
{
size_t v___x_990_; size_t v___x_991_; lean_object* v___x_992_; 
v___x_990_ = ((size_t)0ULL);
v___x_991_ = lean_usize_of_nat(v___x_988_);
v___x_992_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1(v_cs_986_, v___x_990_, v___x_991_, v_a_954_);
lean_dec_ref(v_cs_986_);
return v___x_992_;
}
}
default: 
{
uint8_t v___x_993_; 
v___x_993_ = l_Lean_IR_FnBody_isTerminal(v_x_953_);
if (v___x_993_ == 0)
{
lean_object* v___x_994_; 
v___x_994_ = l_Lean_IR_FnBody_body(v_x_953_);
lean_dec(v_x_953_);
v_x_953_ = v___x_994_;
goto _start;
}
else
{
lean_dec(v_x_953_);
return v_a_954_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1(lean_object* v_as_996_, size_t v_i_997_, size_t v_stop_998_, lean_object* v_b_999_){
_start:
{
uint8_t v___x_1000_; 
v___x_1000_ = lean_usize_dec_eq(v_i_997_, v_stop_998_);
if (v___x_1000_ == 0)
{
lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; size_t v___x_1004_; size_t v___x_1005_; 
v___x_1001_ = lean_array_uget_borrowed(v_as_996_, v_i_997_);
v___x_1002_ = l_Lean_IR_Alt_body(v___x_1001_);
v___x_1003_ = l_Lean_IR_CollectMaps_collectFnBody(v___x_1002_, v_b_999_);
v___x_1004_ = ((size_t)1ULL);
v___x_1005_ = lean_usize_add(v_i_997_, v___x_1004_);
v_i_997_ = v___x_1005_;
v_b_999_ = v___x_1003_;
goto _start;
}
else
{
return v_b_999_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1___boxed(lean_object* v_as_1007_, lean_object* v_i_1008_, lean_object* v_stop_1009_, lean_object* v_b_1010_){
_start:
{
size_t v_i_boxed_1011_; size_t v_stop_boxed_1012_; lean_object* v_res_1013_; 
v_i_boxed_1011_ = lean_unbox_usize(v_i_1008_);
lean_dec(v_i_1008_);
v_stop_boxed_1012_ = lean_unbox_usize(v_stop_1009_);
lean_dec(v_stop_1009_);
v_res_1013_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1(v_as_1007_, v_i_boxed_1011_, v_stop_boxed_1012_, v_b_1010_);
lean_dec_ref(v_as_1007_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0(lean_object* v_00_u03b2_1014_, lean_object* v_m_1015_, lean_object* v_a_1016_, lean_object* v_b_1017_){
_start:
{
lean_object* v___x_1018_; 
v___x_1018_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0___redArg(v_m_1015_, v_a_1016_, v_b_1017_);
return v___x_1018_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0(lean_object* v_00_u03b2_1019_, lean_object* v_a_1020_, lean_object* v_x_1021_){
_start:
{
uint8_t v___x_1022_; 
v___x_1022_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg(v_a_1020_, v_x_1021_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1023_, lean_object* v_a_1024_, lean_object* v_x_1025_){
_start:
{
uint8_t v_res_1026_; lean_object* v_r_1027_; 
v_res_1026_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0(v_00_u03b2_1023_, v_a_1024_, v_x_1025_);
lean_dec(v_x_1025_);
lean_dec(v_a_1024_);
v_r_1027_ = lean_box(v_res_1026_);
return v_r_1027_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1(lean_object* v_00_u03b2_1028_, lean_object* v_data_1029_){
_start:
{
lean_object* v___x_1030_; 
v___x_1030_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1___redArg(v_data_1029_);
return v___x_1030_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2(lean_object* v_00_u03b2_1031_, lean_object* v_a_1032_, lean_object* v_b_1033_, lean_object* v_x_1034_){
_start:
{
lean_object* v___x_1035_; 
v___x_1035_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2___redArg(v_a_1032_, v_b_1033_, v_x_1034_);
return v___x_1035_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1036_, lean_object* v_i_1037_, lean_object* v_source_1038_, lean_object* v_target_1039_){
_start:
{
lean_object* v___x_1040_; 
v___x_1040_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2___redArg(v_i_1037_, v_source_1038_, v_target_1039_);
return v___x_1040_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1041_, lean_object* v_x_1042_, lean_object* v_x_1043_){
_start:
{
lean_object* v___x_1044_; 
v___x_1044_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4___redArg(v_x_1042_, v_x_1043_);
return v___x_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectDecl(lean_object* v_x_1045_, lean_object* v_a_1046_){
_start:
{
if (lean_ptr_tag(v_x_1045_) == 0)
{
lean_object* v_xs_1047_; lean_object* v_body_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; 
v_xs_1047_ = lean_ctor_get(v_x_1045_, 1);
lean_inc_ref(v_xs_1047_);
v_body_1048_ = lean_ctor_get(v_x_1045_, 3);
lean_inc(v_body_1048_);
lean_dec_ref_known(v_x_1045_, 5);
v___x_1049_ = l_Lean_IR_CollectMaps_collectFnBody(v_body_1048_, v_a_1046_);
v___x_1050_ = l_Lean_IR_CollectMaps_collectParams(v_xs_1047_, v___x_1049_);
lean_dec_ref(v_xs_1047_);
return v___x_1050_;
}
else
{
lean_dec_ref(v_x_1045_);
return v_a_1046_;
}
}
}
static lean_object* _init_l_Lean_IR_mkVarJPMaps___closed__0(void){
_start:
{
lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; 
v___x_1051_ = lean_box(0);
v___x_1052_ = lean_unsigned_to_nat(16u);
v___x_1053_ = lean_mk_array(v___x_1052_, v___x_1051_);
return v___x_1053_;
}
}
static lean_object* _init_l_Lean_IR_mkVarJPMaps___closed__1(void){
_start:
{
lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___x_1054_ = lean_obj_once(&l_Lean_IR_mkVarJPMaps___closed__0, &l_Lean_IR_mkVarJPMaps___closed__0_once, _init_l_Lean_IR_mkVarJPMaps___closed__0);
v___x_1055_ = lean_unsigned_to_nat(0u);
v___x_1056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1056_, 0, v___x_1055_);
lean_ctor_set(v___x_1056_, 1, v___x_1054_);
return v___x_1056_;
}
}
static lean_object* _init_l_Lean_IR_mkVarJPMaps___closed__2(void){
_start:
{
lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1057_ = lean_obj_once(&l_Lean_IR_mkVarJPMaps___closed__1, &l_Lean_IR_mkVarJPMaps___closed__1_once, _init_l_Lean_IR_mkVarJPMaps___closed__1);
v___x_1058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1057_);
lean_ctor_set(v___x_1058_, 1, v___x_1057_);
return v___x_1058_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkVarJPMaps(lean_object* v_d_1059_){
_start:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1060_ = lean_obj_once(&l_Lean_IR_mkVarJPMaps___closed__2, &l_Lean_IR_mkVarJPMaps___closed__2_once, _init_l_Lean_IR_mkVarJPMaps___closed__2);
v___x_1061_ = l_Lean_IR_CollectMaps_collectDecl(v_d_1059_, v___x_1060_);
return v___x_1061_;
}
}
lean_object* runtime_initialize_Lean_Compiler_InitAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_IR_EmitUtil(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_IR_EmitUtil(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_InitAttr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_IR_EmitUtil(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_IR_EmitUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_IR_EmitUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_IR_EmitUtil(builtin);
}
#ifdef __cplusplus
}
#endif
