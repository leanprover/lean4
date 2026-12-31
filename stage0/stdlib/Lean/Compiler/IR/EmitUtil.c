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
lean_object* v_size_107_; lean_object* v_k_108_; lean_object* v_v_109_; lean_object* v_l_110_; lean_object* v_r_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_373_; 
v_size_107_ = lean_ctor_get(v_t_106_, 0);
v_k_108_ = lean_ctor_get(v_t_106_, 1);
v_v_109_ = lean_ctor_get(v_t_106_, 2);
v_l_110_ = lean_ctor_get(v_t_106_, 3);
v_r_111_ = lean_ctor_get(v_t_106_, 4);
v_isSharedCheck_373_ = !lean_is_exclusive(v_t_106_);
if (v_isSharedCheck_373_ == 0)
{
v___x_113_ = v_t_106_;
v_isShared_114_ = v_isSharedCheck_373_;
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
v_isShared_114_ = v_isSharedCheck_373_;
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
lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_188_; 
lean_inc(v_l_122_);
lean_inc(v_v_121_);
lean_inc(v_k_120_);
lean_inc(v_size_119_);
v_isSharedCheck_188_ = !lean_is_exclusive(v_impl_116_);
if (v_isSharedCheck_188_ == 0)
{
lean_object* v_unused_189_; lean_object* v_unused_190_; lean_object* v_unused_191_; lean_object* v_unused_192_; lean_object* v_unused_193_; 
v_unused_189_ = lean_ctor_get(v_impl_116_, 4);
lean_dec(v_unused_189_);
v_unused_190_ = lean_ctor_get(v_impl_116_, 3);
lean_dec(v_unused_190_);
v_unused_191_ = lean_ctor_get(v_impl_116_, 2);
lean_dec(v_unused_191_);
v_unused_192_ = lean_ctor_get(v_impl_116_, 1);
lean_dec(v_unused_192_);
v_unused_193_ = lean_ctor_get(v_impl_116_, 0);
lean_dec(v_unused_193_);
v___x_133_ = v_impl_116_;
v_isShared_134_ = v_isSharedCheck_188_;
goto v_resetjp_132_;
}
else
{
lean_dec(v_impl_116_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_188_;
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
v___x_178_ = lean_nat_add(v___x_117_, v_size_119_);
lean_dec(v_size_119_);
v___x_179_ = lean_nat_add(v___x_178_, v_size_118_);
lean_dec(v___x_178_);
v___x_180_ = lean_nat_add(v___x_117_, v_size_118_);
v___x_181_ = lean_nat_add(v___x_180_, v_size_136_);
lean_dec(v___x_180_);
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
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v___x_181_);
lean_ctor_set(v_reuseFailAlloc_187_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_187_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_187_, 3, v_r_123_);
lean_ctor_set(v_reuseFailAlloc_187_, 4, v_r_111_);
v___x_183_ = v_reuseFailAlloc_187_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
lean_object* v___x_185_; 
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v___x_183_);
lean_ctor_set(v___x_113_, 3, v_l_122_);
lean_ctor_set(v___x_113_, 2, v_v_121_);
lean_ctor_set(v___x_113_, 1, v_k_120_);
lean_ctor_set(v___x_113_, 0, v___x_179_);
v___x_185_ = v___x_113_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v___x_179_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v_k_120_);
lean_ctor_set(v_reuseFailAlloc_186_, 2, v_v_121_);
lean_ctor_set(v_reuseFailAlloc_186_, 3, v_l_122_);
lean_ctor_set(v_reuseFailAlloc_186_, 4, v___x_183_);
v___x_185_ = v_reuseFailAlloc_186_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
return v___x_185_;
}
}
}
}
}
}
else
{
lean_object* v_l_194_; 
v_l_194_ = lean_ctor_get(v_impl_116_, 3);
if (!lean_is_scalar(v_l_194_))
{
lean_object* v_r_195_; lean_object* v_k_196_; lean_object* v_v_197_; lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_208_; 
lean_inc_ref(v_l_194_);
v_r_195_ = lean_ctor_get(v_impl_116_, 4);
v_k_196_ = lean_ctor_get(v_impl_116_, 1);
v_v_197_ = lean_ctor_get(v_impl_116_, 2);
v_isSharedCheck_208_ = !lean_is_exclusive(v_impl_116_);
if (v_isSharedCheck_208_ == 0)
{
lean_object* v_unused_209_; lean_object* v_unused_210_; 
v_unused_209_ = lean_ctor_get(v_impl_116_, 3);
lean_dec(v_unused_209_);
v_unused_210_ = lean_ctor_get(v_impl_116_, 0);
lean_dec(v_unused_210_);
v___x_199_ = v_impl_116_;
v_isShared_200_ = v_isSharedCheck_208_;
goto v_resetjp_198_;
}
else
{
lean_inc(v_r_195_);
lean_inc(v_v_197_);
lean_inc(v_k_196_);
lean_dec(v_impl_116_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_208_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
lean_object* v___x_201_; lean_object* v___x_203_; 
v___x_201_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_195_);
if (v_isShared_200_ == 0)
{
lean_ctor_set(v___x_199_, 3, v_r_195_);
lean_ctor_set(v___x_199_, 2, v_v_109_);
lean_ctor_set(v___x_199_, 1, v_k_108_);
lean_ctor_set(v___x_199_, 0, v___x_117_);
v___x_203_ = v___x_199_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v___x_117_);
lean_ctor_set(v_reuseFailAlloc_207_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_207_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_207_, 3, v_r_195_);
lean_ctor_set(v_reuseFailAlloc_207_, 4, v_r_195_);
v___x_203_ = v_reuseFailAlloc_207_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
lean_object* v___x_205_; 
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v___x_203_);
lean_ctor_set(v___x_113_, 3, v_l_194_);
lean_ctor_set(v___x_113_, 2, v_v_197_);
lean_ctor_set(v___x_113_, 1, v_k_196_);
lean_ctor_set(v___x_113_, 0, v___x_201_);
v___x_205_ = v___x_113_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v_k_196_);
lean_ctor_set(v_reuseFailAlloc_206_, 2, v_v_197_);
lean_ctor_set(v_reuseFailAlloc_206_, 3, v_l_194_);
lean_ctor_set(v_reuseFailAlloc_206_, 4, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
return v___x_205_;
}
}
}
}
else
{
lean_object* v_r_211_; 
v_r_211_ = lean_ctor_get(v_impl_116_, 4);
lean_inc(v_r_211_);
if (!lean_is_scalar(v_r_211_))
{
lean_object* v_k_212_; lean_object* v_v_213_; lean_object* v___x_215_; uint8_t v_isShared_216_; uint8_t v_isSharedCheck_236_; 
lean_inc(v_l_194_);
v_k_212_ = lean_ctor_get(v_impl_116_, 1);
v_v_213_ = lean_ctor_get(v_impl_116_, 2);
v_isSharedCheck_236_ = !lean_is_exclusive(v_impl_116_);
if (v_isSharedCheck_236_ == 0)
{
lean_object* v_unused_237_; lean_object* v_unused_238_; lean_object* v_unused_239_; 
v_unused_237_ = lean_ctor_get(v_impl_116_, 4);
lean_dec(v_unused_237_);
v_unused_238_ = lean_ctor_get(v_impl_116_, 3);
lean_dec(v_unused_238_);
v_unused_239_ = lean_ctor_get(v_impl_116_, 0);
lean_dec(v_unused_239_);
v___x_215_ = v_impl_116_;
v_isShared_216_ = v_isSharedCheck_236_;
goto v_resetjp_214_;
}
else
{
lean_inc(v_v_213_);
lean_inc(v_k_212_);
lean_dec(v_impl_116_);
v___x_215_ = lean_box(0);
v_isShared_216_ = v_isSharedCheck_236_;
goto v_resetjp_214_;
}
v_resetjp_214_:
{
lean_object* v_k_217_; lean_object* v_v_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_232_; 
v_k_217_ = lean_ctor_get(v_r_211_, 1);
v_v_218_ = lean_ctor_get(v_r_211_, 2);
v_isSharedCheck_232_ = !lean_is_exclusive(v_r_211_);
if (v_isSharedCheck_232_ == 0)
{
lean_object* v_unused_233_; lean_object* v_unused_234_; lean_object* v_unused_235_; 
v_unused_233_ = lean_ctor_get(v_r_211_, 4);
lean_dec(v_unused_233_);
v_unused_234_ = lean_ctor_get(v_r_211_, 3);
lean_dec(v_unused_234_);
v_unused_235_ = lean_ctor_get(v_r_211_, 0);
lean_dec(v_unused_235_);
v___x_220_ = v_r_211_;
v_isShared_221_ = v_isSharedCheck_232_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_v_218_);
lean_inc(v_k_217_);
lean_dec(v_r_211_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_232_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v___x_222_; lean_object* v___x_224_; 
v___x_222_ = lean_unsigned_to_nat(3u);
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 4, v_l_194_);
lean_ctor_set(v___x_220_, 3, v_l_194_);
lean_ctor_set(v___x_220_, 2, v_v_213_);
lean_ctor_set(v___x_220_, 1, v_k_212_);
lean_ctor_set(v___x_220_, 0, v___x_117_);
v___x_224_ = v___x_220_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_231_; 
v_reuseFailAlloc_231_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_231_, 0, v___x_117_);
lean_ctor_set(v_reuseFailAlloc_231_, 1, v_k_212_);
lean_ctor_set(v_reuseFailAlloc_231_, 2, v_v_213_);
lean_ctor_set(v_reuseFailAlloc_231_, 3, v_l_194_);
lean_ctor_set(v_reuseFailAlloc_231_, 4, v_l_194_);
v___x_224_ = v_reuseFailAlloc_231_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
lean_object* v___x_226_; 
if (v_isShared_216_ == 0)
{
lean_ctor_set(v___x_215_, 4, v_l_194_);
lean_ctor_set(v___x_215_, 2, v_v_109_);
lean_ctor_set(v___x_215_, 1, v_k_108_);
lean_ctor_set(v___x_215_, 0, v___x_117_);
v___x_226_ = v___x_215_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v___x_117_);
lean_ctor_set(v_reuseFailAlloc_230_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_230_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_230_, 3, v_l_194_);
lean_ctor_set(v_reuseFailAlloc_230_, 4, v_l_194_);
v___x_226_ = v_reuseFailAlloc_230_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
lean_object* v___x_228_; 
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v___x_226_);
lean_ctor_set(v___x_113_, 3, v___x_224_);
lean_ctor_set(v___x_113_, 2, v_v_218_);
lean_ctor_set(v___x_113_, 1, v_k_217_);
lean_ctor_set(v___x_113_, 0, v___x_222_);
v___x_228_ = v___x_113_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v___x_222_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v_k_217_);
lean_ctor_set(v_reuseFailAlloc_229_, 2, v_v_218_);
lean_ctor_set(v_reuseFailAlloc_229_, 3, v___x_224_);
lean_ctor_set(v_reuseFailAlloc_229_, 4, v___x_226_);
v___x_228_ = v_reuseFailAlloc_229_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
return v___x_228_;
}
}
}
}
}
}
else
{
lean_object* v___x_240_; lean_object* v___x_242_; 
v___x_240_ = lean_unsigned_to_nat(2u);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v_r_211_);
lean_ctor_set(v___x_113_, 3, v_impl_116_);
lean_ctor_set(v___x_113_, 0, v___x_240_);
v___x_242_ = v___x_113_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v___x_240_);
lean_ctor_set(v_reuseFailAlloc_243_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_243_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_243_, 3, v_impl_116_);
lean_ctor_set(v_reuseFailAlloc_243_, 4, v_r_211_);
v___x_242_ = v_reuseFailAlloc_243_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
return v___x_242_;
}
}
}
}
}
case 1:
{
lean_object* v___x_245_; 
lean_dec(v_v_109_);
lean_dec(v_k_108_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 2, v_v_105_);
lean_ctor_set(v___x_113_, 1, v_k_104_);
v___x_245_ = v___x_113_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v_size_107_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_246_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_246_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_246_, 4, v_r_111_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
return v___x_245_;
}
}
case 2:
{
lean_object* v_impl_247_; lean_object* v___x_248_; 
lean_dec(v_size_107_);
v_impl_247_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(v_k_104_, v_v_105_, v_r_111_);
v___x_248_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_110_))
{
lean_object* v_size_249_; lean_object* v_size_250_; lean_object* v_k_251_; lean_object* v_v_252_; lean_object* v_l_253_; lean_object* v_r_254_; lean_object* v___x_255_; lean_object* v___x_256_; uint8_t v___x_257_; 
v_size_249_ = lean_ctor_get(v_l_110_, 0);
v_size_250_ = lean_ctor_get(v_impl_247_, 0);
v_k_251_ = lean_ctor_get(v_impl_247_, 1);
v_v_252_ = lean_ctor_get(v_impl_247_, 2);
v_l_253_ = lean_ctor_get(v_impl_247_, 3);
lean_inc(v_l_253_);
v_r_254_ = lean_ctor_get(v_impl_247_, 4);
v___x_255_ = lean_unsigned_to_nat(3u);
v___x_256_ = lean_nat_mul(v___x_255_, v_size_249_);
v___x_257_ = lean_nat_dec_lt(v___x_256_, v_size_250_);
lean_dec(v___x_256_);
if (v___x_257_ == 0)
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_261_; 
lean_dec(v_l_253_);
v___x_258_ = lean_nat_add(v___x_248_, v_size_249_);
v___x_259_ = lean_nat_add(v___x_258_, v_size_250_);
lean_dec(v___x_258_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v_impl_247_);
lean_ctor_set(v___x_113_, 0, v___x_259_);
v___x_261_ = v___x_113_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v___x_259_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_262_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_262_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_262_, 4, v_impl_247_);
v___x_261_ = v_reuseFailAlloc_262_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
return v___x_261_;
}
}
else
{
lean_object* v___x_264_; uint8_t v_isShared_265_; uint8_t v_isSharedCheck_317_; 
lean_inc(v_r_254_);
lean_inc(v_v_252_);
lean_inc(v_k_251_);
lean_inc(v_size_250_);
v_isSharedCheck_317_ = !lean_is_exclusive(v_impl_247_);
if (v_isSharedCheck_317_ == 0)
{
lean_object* v_unused_318_; lean_object* v_unused_319_; lean_object* v_unused_320_; lean_object* v_unused_321_; lean_object* v_unused_322_; 
v_unused_318_ = lean_ctor_get(v_impl_247_, 4);
lean_dec(v_unused_318_);
v_unused_319_ = lean_ctor_get(v_impl_247_, 3);
lean_dec(v_unused_319_);
v_unused_320_ = lean_ctor_get(v_impl_247_, 2);
lean_dec(v_unused_320_);
v_unused_321_ = lean_ctor_get(v_impl_247_, 1);
lean_dec(v_unused_321_);
v_unused_322_ = lean_ctor_get(v_impl_247_, 0);
lean_dec(v_unused_322_);
v___x_264_ = v_impl_247_;
v_isShared_265_ = v_isSharedCheck_317_;
goto v_resetjp_263_;
}
else
{
lean_dec(v_impl_247_);
v___x_264_ = lean_box(0);
v_isShared_265_ = v_isSharedCheck_317_;
goto v_resetjp_263_;
}
v_resetjp_263_:
{
lean_object* v_size_266_; lean_object* v_k_267_; lean_object* v_v_268_; lean_object* v_l_269_; lean_object* v_r_270_; lean_object* v_size_271_; lean_object* v___x_272_; lean_object* v___x_273_; uint8_t v___x_274_; 
v_size_266_ = lean_ctor_get(v_l_253_, 0);
v_k_267_ = lean_ctor_get(v_l_253_, 1);
v_v_268_ = lean_ctor_get(v_l_253_, 2);
v_l_269_ = lean_ctor_get(v_l_253_, 3);
v_r_270_ = lean_ctor_get(v_l_253_, 4);
v_size_271_ = lean_ctor_get(v_r_254_, 0);
v___x_272_ = lean_unsigned_to_nat(2u);
v___x_273_ = lean_nat_mul(v___x_272_, v_size_271_);
v___x_274_ = lean_nat_dec_lt(v_size_266_, v___x_273_);
lean_dec(v___x_273_);
if (v___x_274_ == 0)
{
lean_object* v___x_276_; uint8_t v_isShared_277_; uint8_t v_isSharedCheck_302_; 
lean_inc(v_r_270_);
lean_inc(v_l_269_);
lean_inc(v_v_268_);
lean_inc(v_k_267_);
v_isSharedCheck_302_ = !lean_is_exclusive(v_l_253_);
if (v_isSharedCheck_302_ == 0)
{
lean_object* v_unused_303_; lean_object* v_unused_304_; lean_object* v_unused_305_; lean_object* v_unused_306_; lean_object* v_unused_307_; 
v_unused_303_ = lean_ctor_get(v_l_253_, 4);
lean_dec(v_unused_303_);
v_unused_304_ = lean_ctor_get(v_l_253_, 3);
lean_dec(v_unused_304_);
v_unused_305_ = lean_ctor_get(v_l_253_, 2);
lean_dec(v_unused_305_);
v_unused_306_ = lean_ctor_get(v_l_253_, 1);
lean_dec(v_unused_306_);
v_unused_307_ = lean_ctor_get(v_l_253_, 0);
lean_dec(v_unused_307_);
v___x_276_ = v_l_253_;
v_isShared_277_ = v_isSharedCheck_302_;
goto v_resetjp_275_;
}
else
{
lean_dec(v_l_253_);
v___x_276_ = lean_box(0);
v_isShared_277_ = v_isSharedCheck_302_;
goto v_resetjp_275_;
}
v_resetjp_275_:
{
lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___y_281_; lean_object* v___y_282_; lean_object* v___y_283_; lean_object* v___y_292_; 
v___x_278_ = lean_nat_add(v___x_248_, v_size_249_);
v___x_279_ = lean_nat_add(v___x_278_, v_size_250_);
lean_dec(v_size_250_);
if (!lean_is_scalar(v_l_269_))
{
lean_object* v_size_300_; 
v_size_300_ = lean_ctor_get(v_l_269_, 0);
lean_inc(v_size_300_);
v___y_292_ = v_size_300_;
goto v___jp_291_;
}
else
{
lean_object* v___x_301_; 
v___x_301_ = lean_unsigned_to_nat(0u);
v___y_292_ = v___x_301_;
goto v___jp_291_;
}
v___jp_280_:
{
lean_object* v___x_284_; lean_object* v___x_286_; 
v___x_284_ = lean_nat_add(v___y_282_, v___y_283_);
lean_dec(v___y_283_);
lean_dec(v___y_282_);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 4, v_r_254_);
lean_ctor_set(v___x_276_, 3, v_r_270_);
lean_ctor_set(v___x_276_, 2, v_v_252_);
lean_ctor_set(v___x_276_, 1, v_k_251_);
lean_ctor_set(v___x_276_, 0, v___x_284_);
v___x_286_ = v___x_276_;
goto v_reusejp_285_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v___x_284_);
lean_ctor_set(v_reuseFailAlloc_290_, 1, v_k_251_);
lean_ctor_set(v_reuseFailAlloc_290_, 2, v_v_252_);
lean_ctor_set(v_reuseFailAlloc_290_, 3, v_r_270_);
lean_ctor_set(v_reuseFailAlloc_290_, 4, v_r_254_);
v___x_286_ = v_reuseFailAlloc_290_;
goto v_reusejp_285_;
}
v_reusejp_285_:
{
lean_object* v___x_288_; 
if (v_isShared_265_ == 0)
{
lean_ctor_set(v___x_264_, 4, v___x_286_);
lean_ctor_set(v___x_264_, 3, v___y_281_);
lean_ctor_set(v___x_264_, 2, v_v_268_);
lean_ctor_set(v___x_264_, 1, v_k_267_);
lean_ctor_set(v___x_264_, 0, v___x_279_);
v___x_288_ = v___x_264_;
goto v_reusejp_287_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v___x_279_);
lean_ctor_set(v_reuseFailAlloc_289_, 1, v_k_267_);
lean_ctor_set(v_reuseFailAlloc_289_, 2, v_v_268_);
lean_ctor_set(v_reuseFailAlloc_289_, 3, v___y_281_);
lean_ctor_set(v_reuseFailAlloc_289_, 4, v___x_286_);
v___x_288_ = v_reuseFailAlloc_289_;
goto v_reusejp_287_;
}
v_reusejp_287_:
{
return v___x_288_;
}
}
}
v___jp_291_:
{
lean_object* v___x_293_; lean_object* v___x_295_; 
v___x_293_ = lean_nat_add(v___x_278_, v___y_292_);
lean_dec(v___y_292_);
lean_dec(v___x_278_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v_l_269_);
lean_ctor_set(v___x_113_, 0, v___x_293_);
v___x_295_ = v___x_113_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v___x_293_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_299_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_299_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_299_, 4, v_l_269_);
v___x_295_ = v_reuseFailAlloc_299_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
lean_object* v___x_296_; 
v___x_296_ = lean_nat_add(v___x_248_, v_size_271_);
if (!lean_is_scalar(v_r_270_))
{
lean_object* v_size_297_; 
v_size_297_ = lean_ctor_get(v_r_270_, 0);
lean_inc(v_size_297_);
v___y_281_ = v___x_295_;
v___y_282_ = v___x_296_;
v___y_283_ = v_size_297_;
goto v___jp_280_;
}
else
{
lean_object* v___x_298_; 
v___x_298_ = lean_unsigned_to_nat(0u);
v___y_281_ = v___x_295_;
v___y_282_ = v___x_296_;
v___y_283_ = v___x_298_;
goto v___jp_280_;
}
}
}
}
}
else
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_312_; 
v___x_308_ = lean_nat_add(v___x_248_, v_size_249_);
v___x_309_ = lean_nat_add(v___x_308_, v_size_250_);
lean_dec(v_size_250_);
v___x_310_ = lean_nat_add(v___x_308_, v_size_266_);
lean_dec(v___x_308_);
if (v_isShared_265_ == 0)
{
lean_ctor_set(v___x_264_, 4, v_l_253_);
lean_ctor_set(v___x_264_, 3, v_l_110_);
lean_ctor_set(v___x_264_, 2, v_v_109_);
lean_ctor_set(v___x_264_, 1, v_k_108_);
lean_ctor_set(v___x_264_, 0, v___x_310_);
v___x_312_ = v___x_264_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v___x_310_);
lean_ctor_set(v_reuseFailAlloc_316_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_316_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_316_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_316_, 4, v_l_253_);
v___x_312_ = v_reuseFailAlloc_316_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
lean_object* v___x_314_; 
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v_r_254_);
lean_ctor_set(v___x_113_, 3, v___x_312_);
lean_ctor_set(v___x_113_, 2, v_v_252_);
lean_ctor_set(v___x_113_, 1, v_k_251_);
lean_ctor_set(v___x_113_, 0, v___x_309_);
v___x_314_ = v___x_113_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v___x_309_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v_k_251_);
lean_ctor_set(v_reuseFailAlloc_315_, 2, v_v_252_);
lean_ctor_set(v_reuseFailAlloc_315_, 3, v___x_312_);
lean_ctor_set(v_reuseFailAlloc_315_, 4, v_r_254_);
v___x_314_ = v_reuseFailAlloc_315_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
return v___x_314_;
}
}
}
}
}
}
else
{
lean_object* v_l_323_; 
v_l_323_ = lean_ctor_get(v_impl_247_, 3);
lean_inc(v_l_323_);
if (!lean_is_scalar(v_l_323_))
{
lean_object* v_r_324_; lean_object* v_k_325_; lean_object* v_v_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_349_; 
v_r_324_ = lean_ctor_get(v_impl_247_, 4);
v_k_325_ = lean_ctor_get(v_impl_247_, 1);
v_v_326_ = lean_ctor_get(v_impl_247_, 2);
v_isSharedCheck_349_ = !lean_is_exclusive(v_impl_247_);
if (v_isSharedCheck_349_ == 0)
{
lean_object* v_unused_350_; lean_object* v_unused_351_; 
v_unused_350_ = lean_ctor_get(v_impl_247_, 3);
lean_dec(v_unused_350_);
v_unused_351_ = lean_ctor_get(v_impl_247_, 0);
lean_dec(v_unused_351_);
v___x_328_ = v_impl_247_;
v_isShared_329_ = v_isSharedCheck_349_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_r_324_);
lean_inc(v_v_326_);
lean_inc(v_k_325_);
lean_dec(v_impl_247_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_349_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
lean_object* v_k_330_; lean_object* v_v_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_345_; 
v_k_330_ = lean_ctor_get(v_l_323_, 1);
v_v_331_ = lean_ctor_get(v_l_323_, 2);
v_isSharedCheck_345_ = !lean_is_exclusive(v_l_323_);
if (v_isSharedCheck_345_ == 0)
{
lean_object* v_unused_346_; lean_object* v_unused_347_; lean_object* v_unused_348_; 
v_unused_346_ = lean_ctor_get(v_l_323_, 4);
lean_dec(v_unused_346_);
v_unused_347_ = lean_ctor_get(v_l_323_, 3);
lean_dec(v_unused_347_);
v_unused_348_ = lean_ctor_get(v_l_323_, 0);
lean_dec(v_unused_348_);
v___x_333_ = v_l_323_;
v_isShared_334_ = v_isSharedCheck_345_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_v_331_);
lean_inc(v_k_330_);
lean_dec(v_l_323_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_345_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_335_; lean_object* v___x_337_; 
v___x_335_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_324_, 2);
if (v_isShared_334_ == 0)
{
lean_ctor_set(v___x_333_, 4, v_r_324_);
lean_ctor_set(v___x_333_, 3, v_r_324_);
lean_ctor_set(v___x_333_, 2, v_v_109_);
lean_ctor_set(v___x_333_, 1, v_k_108_);
lean_ctor_set(v___x_333_, 0, v___x_248_);
v___x_337_ = v___x_333_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_344_; 
v_reuseFailAlloc_344_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_344_, 0, v___x_248_);
lean_ctor_set(v_reuseFailAlloc_344_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_344_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_344_, 3, v_r_324_);
lean_ctor_set(v_reuseFailAlloc_344_, 4, v_r_324_);
v___x_337_ = v_reuseFailAlloc_344_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
lean_object* v___x_339_; 
lean_inc(v_r_324_);
if (v_isShared_329_ == 0)
{
lean_ctor_set(v___x_328_, 3, v_r_324_);
lean_ctor_set(v___x_328_, 0, v___x_248_);
v___x_339_ = v___x_328_;
goto v_reusejp_338_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v___x_248_);
lean_ctor_set(v_reuseFailAlloc_343_, 1, v_k_325_);
lean_ctor_set(v_reuseFailAlloc_343_, 2, v_v_326_);
lean_ctor_set(v_reuseFailAlloc_343_, 3, v_r_324_);
lean_ctor_set(v_reuseFailAlloc_343_, 4, v_r_324_);
v___x_339_ = v_reuseFailAlloc_343_;
goto v_reusejp_338_;
}
v_reusejp_338_:
{
lean_object* v___x_341_; 
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v___x_339_);
lean_ctor_set(v___x_113_, 3, v___x_337_);
lean_ctor_set(v___x_113_, 2, v_v_331_);
lean_ctor_set(v___x_113_, 1, v_k_330_);
lean_ctor_set(v___x_113_, 0, v___x_335_);
v___x_341_ = v___x_113_;
goto v_reusejp_340_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v___x_335_);
lean_ctor_set(v_reuseFailAlloc_342_, 1, v_k_330_);
lean_ctor_set(v_reuseFailAlloc_342_, 2, v_v_331_);
lean_ctor_set(v_reuseFailAlloc_342_, 3, v___x_337_);
lean_ctor_set(v_reuseFailAlloc_342_, 4, v___x_339_);
v___x_341_ = v_reuseFailAlloc_342_;
goto v_reusejp_340_;
}
v_reusejp_340_:
{
return v___x_341_;
}
}
}
}
}
}
else
{
lean_object* v_r_352_; 
v_r_352_ = lean_ctor_get(v_impl_247_, 4);
lean_inc(v_r_352_);
if (!lean_is_scalar(v_r_352_))
{
lean_object* v_k_353_; lean_object* v_v_354_; lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_365_; 
v_k_353_ = lean_ctor_get(v_impl_247_, 1);
v_v_354_ = lean_ctor_get(v_impl_247_, 2);
v_isSharedCheck_365_ = !lean_is_exclusive(v_impl_247_);
if (v_isSharedCheck_365_ == 0)
{
lean_object* v_unused_366_; lean_object* v_unused_367_; lean_object* v_unused_368_; 
v_unused_366_ = lean_ctor_get(v_impl_247_, 4);
lean_dec(v_unused_366_);
v_unused_367_ = lean_ctor_get(v_impl_247_, 3);
lean_dec(v_unused_367_);
v_unused_368_ = lean_ctor_get(v_impl_247_, 0);
lean_dec(v_unused_368_);
v___x_356_ = v_impl_247_;
v_isShared_357_ = v_isSharedCheck_365_;
goto v_resetjp_355_;
}
else
{
lean_inc(v_v_354_);
lean_inc(v_k_353_);
lean_dec(v_impl_247_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_365_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
lean_object* v___x_358_; lean_object* v___x_360_; 
v___x_358_ = lean_unsigned_to_nat(3u);
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 4, v_l_323_);
lean_ctor_set(v___x_356_, 2, v_v_109_);
lean_ctor_set(v___x_356_, 1, v_k_108_);
lean_ctor_set(v___x_356_, 0, v___x_248_);
v___x_360_ = v___x_356_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v___x_248_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_364_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_364_, 3, v_l_323_);
lean_ctor_set(v_reuseFailAlloc_364_, 4, v_l_323_);
v___x_360_ = v_reuseFailAlloc_364_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
lean_object* v___x_362_; 
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v_r_352_);
lean_ctor_set(v___x_113_, 3, v___x_360_);
lean_ctor_set(v___x_113_, 2, v_v_354_);
lean_ctor_set(v___x_113_, 1, v_k_353_);
lean_ctor_set(v___x_113_, 0, v___x_358_);
v___x_362_ = v___x_113_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___x_358_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v_k_353_);
lean_ctor_set(v_reuseFailAlloc_363_, 2, v_v_354_);
lean_ctor_set(v_reuseFailAlloc_363_, 3, v___x_360_);
lean_ctor_set(v_reuseFailAlloc_363_, 4, v_r_352_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
return v___x_362_;
}
}
}
}
else
{
lean_object* v___x_369_; lean_object* v___x_371_; 
v___x_369_ = lean_unsigned_to_nat(2u);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v_impl_247_);
lean_ctor_set(v___x_113_, 3, v_r_352_);
lean_ctor_set(v___x_113_, 0, v___x_369_);
v___x_371_ = v___x_113_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v___x_369_);
lean_ctor_set(v_reuseFailAlloc_372_, 1, v_k_108_);
lean_ctor_set(v_reuseFailAlloc_372_, 2, v_v_109_);
lean_ctor_set(v_reuseFailAlloc_372_, 3, v_r_352_);
lean_ctor_set(v_reuseFailAlloc_372_, 4, v_impl_247_);
v___x_371_ = v_reuseFailAlloc_372_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
return v___x_371_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_374_ = lean_unsigned_to_nat(1u);
v___x_375_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_375_, 0, v___x_374_);
lean_ctor_set(v___x_375_, 1, v_k_104_);
lean_ctor_set(v___x_375_, 2, v_v_105_);
lean_ctor_set(v___x_375_, 3, v_t_106_);
lean_ctor_set(v___x_375_, 4, v_t_106_);
return v___x_375_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(lean_object* v_k_376_, lean_object* v_t_377_){
_start:
{
if (!lean_is_scalar(v_t_377_))
{
lean_object* v_k_378_; lean_object* v_l_379_; lean_object* v_r_380_; uint8_t v___x_381_; 
v_k_378_ = lean_ctor_get(v_t_377_, 1);
v_l_379_ = lean_ctor_get(v_t_377_, 3);
v_r_380_ = lean_ctor_get(v_t_377_, 4);
v___x_381_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_376_, v_k_378_);
switch(v___x_381_)
{
case 0:
{
v_t_377_ = v_l_379_;
goto _start;
}
case 1:
{
uint8_t v___x_383_; 
v___x_383_ = 1;
return v___x_383_;
}
case 2:
{
v_t_377_ = v_r_380_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_385_; 
v___x_385_ = 0;
return v___x_385_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg___boxed(lean_object* v_k_386_, lean_object* v_t_387_){
_start:
{
uint8_t v_res_388_; lean_object* v_r_389_; 
v_res_388_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(v_k_386_, v_t_387_);
lean_dec(v_t_387_);
lean_dec(v_k_386_);
v_r_389_ = lean_box(v_res_388_);
return v_r_389_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectFnBody(lean_object* v_x_390_, lean_object* v_a_391_, lean_object* v_a_392_){
_start:
{
switch(lean_obj_tag(v_x_390_))
{
case 0:
{
lean_object* v_e_393_; lean_object* v_b_394_; lean_object* v_f_396_; lean_object* v___y_397_; lean_object* v___y_398_; 
v_e_393_ = lean_ctor_get(v_x_390_, 2);
lean_inc_ref(v_e_393_);
v_b_394_ = lean_ctor_get(v_x_390_, 3);
lean_inc(v_b_394_);
lean_dec_ref_known(v_x_390_, 4);
switch(lean_ptr_tag(v_e_393_))
{
case 6:
{
lean_object* v_c_416_; 
v_c_416_ = lean_ctor_get(v_e_393_, 0);
lean_inc(v_c_416_);
lean_dec_ref_known(v_e_393_, 3);
v_f_396_ = v_c_416_;
v___y_397_ = v_a_391_;
v___y_398_ = v_a_392_;
goto v___jp_395_;
}
case 7:
{
lean_object* v_c_417_; 
v_c_417_ = lean_ctor_get(v_e_393_, 0);
lean_inc(v_c_417_);
lean_dec_ref_known(v_e_393_, 3);
v_f_396_ = v_c_417_;
v___y_397_ = v_a_391_;
v___y_398_ = v_a_392_;
goto v___jp_395_;
}
default: 
{
lean_dec_ref(v_e_393_);
v_x_390_ = v_b_394_;
goto _start;
}
}
v___jp_395_:
{
lean_object* v_set_399_; lean_object* v_order_400_; uint8_t v___x_401_; 
v_set_399_ = lean_ctor_get(v___y_398_, 0);
v_order_400_ = lean_ctor_get(v___y_398_, 1);
v___x_401_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(v_f_396_, v_set_399_);
if (v___x_401_ == 0)
{
lean_object* v___x_403_; uint8_t v_isShared_404_; uint8_t v_isSharedCheck_412_; 
lean_inc_ref(v_order_400_);
lean_inc(v_set_399_);
v_isSharedCheck_412_ = !lean_is_exclusive(v___y_398_);
if (v_isSharedCheck_412_ == 0)
{
lean_object* v_unused_413_; lean_object* v_unused_414_; 
v_unused_413_ = lean_ctor_get(v___y_398_, 1);
lean_dec(v_unused_413_);
v_unused_414_ = lean_ctor_get(v___y_398_, 0);
lean_dec(v_unused_414_);
v___x_403_ = v___y_398_;
v_isShared_404_ = v_isSharedCheck_412_;
goto v_resetjp_402_;
}
else
{
lean_dec(v___y_398_);
v___x_403_ = lean_box(0);
v_isShared_404_ = v_isSharedCheck_412_;
goto v_resetjp_402_;
}
v_resetjp_402_:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_409_; 
v___x_405_ = lean_box(0);
lean_inc(v_f_396_);
v___x_406_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(v_f_396_, v___x_405_, v_set_399_);
v___x_407_ = lean_array_push(v_order_400_, v_f_396_);
if (v_isShared_404_ == 0)
{
lean_ctor_set(v___x_403_, 1, v___x_407_);
lean_ctor_set(v___x_403_, 0, v___x_406_);
v___x_409_ = v___x_403_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v___x_406_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v___x_407_);
v___x_409_ = v_reuseFailAlloc_411_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
v_x_390_ = v_b_394_;
v_a_391_ = v___y_397_;
v_a_392_ = v___x_409_;
goto _start;
}
}
}
else
{
lean_dec(v_f_396_);
v_x_390_ = v_b_394_;
v_a_391_ = v___y_397_;
v_a_392_ = v___y_398_;
goto _start;
}
}
}
case 1:
{
lean_object* v_v_419_; lean_object* v_b_420_; lean_object* v___x_421_; lean_object* v_snd_422_; 
v_v_419_ = lean_ctor_get(v_x_390_, 2);
lean_inc(v_v_419_);
v_b_420_ = lean_ctor_get(v_x_390_, 3);
lean_inc(v_b_420_);
lean_dec_ref_known(v_x_390_, 4);
v___x_421_ = l_Lean_IR_CollectUsedDecls_collectFnBody(v_v_419_, v_a_391_, v_a_392_);
v_snd_422_ = lean_ctor_get(v___x_421_, 1);
lean_inc(v_snd_422_);
lean_dec_ref(v___x_421_);
v_x_390_ = v_b_420_;
v_a_392_ = v_snd_422_;
goto _start;
}
case 9:
{
lean_object* v_cs_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; uint8_t v___x_428_; 
v_cs_424_ = lean_ctor_get(v_x_390_, 3);
lean_inc_ref(v_cs_424_);
lean_dec_ref_known(v_x_390_, 4);
v___x_425_ = lean_unsigned_to_nat(0u);
v___x_426_ = lean_array_get_size(v_cs_424_);
v___x_427_ = lean_box(0);
v___x_428_ = lean_nat_dec_lt(v___x_425_, v___x_426_);
if (v___x_428_ == 0)
{
lean_object* v___x_429_; 
lean_dec_ref(v_cs_424_);
v___x_429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_429_, 0, v___x_427_);
lean_ctor_set(v___x_429_, 1, v_a_392_);
return v___x_429_;
}
else
{
size_t v___x_430_; size_t v___x_431_; lean_object* v___x_432_; 
v___x_430_ = ((size_t)0ULL);
v___x_431_ = lean_usize_of_nat(v___x_426_);
v___x_432_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__2(v_cs_424_, v___x_430_, v___x_431_, v___x_427_, v_a_391_, v_a_392_);
lean_dec_ref(v_cs_424_);
return v___x_432_;
}
}
default: 
{
uint8_t v___x_433_; 
v___x_433_ = l_Lean_IR_FnBody_isTerminal(v_x_390_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; 
v___x_434_ = l_Lean_IR_FnBody_body(v_x_390_);
lean_dec(v_x_390_);
v_x_390_ = v___x_434_;
goto _start;
}
else
{
lean_object* v___x_436_; lean_object* v___x_437_; 
lean_dec(v_x_390_);
v___x_436_ = lean_box(0);
v___x_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_437_, 0, v___x_436_);
lean_ctor_set(v___x_437_, 1, v_a_392_);
return v___x_437_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__2(lean_object* v_as_438_, size_t v_i_439_, size_t v_stop_440_, lean_object* v_b_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
uint8_t v___x_444_; 
v___x_444_ = lean_usize_dec_eq(v_i_439_, v_stop_440_);
if (v___x_444_ == 0)
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v_fst_448_; lean_object* v_snd_449_; size_t v___x_450_; size_t v___x_451_; 
v___x_445_ = lean_array_uget_borrowed(v_as_438_, v_i_439_);
v___x_446_ = l_Lean_IR_Alt_body(v___x_445_);
v___x_447_ = l_Lean_IR_CollectUsedDecls_collectFnBody(v___x_446_, v___y_442_, v___y_443_);
v_fst_448_ = lean_ctor_get(v___x_447_, 0);
lean_inc(v_fst_448_);
v_snd_449_ = lean_ctor_get(v___x_447_, 1);
lean_inc(v_snd_449_);
lean_dec_ref(v___x_447_);
v___x_450_ = ((size_t)1ULL);
v___x_451_ = lean_usize_add(v_i_439_, v___x_450_);
v_i_439_ = v___x_451_;
v_b_441_ = v_fst_448_;
v___y_443_ = v_snd_449_;
goto _start;
}
else
{
lean_object* v___x_453_; 
v___x_453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_453_, 0, v_b_441_);
lean_ctor_set(v___x_453_, 1, v___y_443_);
return v___x_453_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__2___boxed(lean_object* v_as_454_, lean_object* v_i_455_, lean_object* v_stop_456_, lean_object* v_b_457_, lean_object* v___y_458_, lean_object* v___y_459_){
_start:
{
size_t v_i_boxed_460_; size_t v_stop_boxed_461_; lean_object* v_res_462_; 
v_i_boxed_460_ = lean_unbox_usize(v_i_455_);
lean_dec(v_i_455_);
v_stop_boxed_461_ = lean_unbox_usize(v_stop_456_);
lean_dec(v_stop_456_);
v_res_462_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__2(v_as_454_, v_i_boxed_460_, v_stop_boxed_461_, v_b_457_, v___y_458_, v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec_ref(v_as_454_);
return v_res_462_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectFnBody___boxed(lean_object* v_x_463_, lean_object* v_a_464_, lean_object* v_a_465_){
_start:
{
lean_object* v_res_466_; 
v_res_466_ = l_Lean_IR_CollectUsedDecls_collectFnBody(v_x_463_, v_a_464_, v_a_465_);
lean_dec_ref(v_a_464_);
return v_res_466_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0(lean_object* v_00_u03b2_467_, lean_object* v_k_468_, lean_object* v_t_469_){
_start:
{
uint8_t v___x_470_; 
v___x_470_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(v_k_468_, v_t_469_);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___boxed(lean_object* v_00_u03b2_471_, lean_object* v_k_472_, lean_object* v_t_473_){
_start:
{
uint8_t v_res_474_; lean_object* v_r_475_; 
v_res_474_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0(v_00_u03b2_471_, v_k_472_, v_t_473_);
lean_dec(v_t_473_);
lean_dec(v_k_472_);
v_r_475_ = lean_box(v_res_474_);
return v_r_475_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1(lean_object* v_00_u03b2_476_, lean_object* v_k_477_, lean_object* v_v_478_, lean_object* v_t_479_, lean_object* v_hl_480_){
_start:
{
lean_object* v___x_481_; 
v___x_481_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(v_k_477_, v_v_478_, v_t_479_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectInitDecl(lean_object* v_fn_482_, lean_object* v_a_483_, lean_object* v_a_484_){
_start:
{
lean_object* v___x_485_; 
v___x_485_ = lean_get_init_fn_name_for(v_a_483_, v_fn_482_);
if (lean_obj_tag(v___x_485_) == 1)
{
lean_object* v_val_486_; lean_object* v_set_487_; lean_object* v_order_488_; lean_object* v___x_489_; uint8_t v___x_490_; 
v_val_486_ = lean_ctor_get(v___x_485_, 0);
lean_inc(v_val_486_);
lean_dec_ref_known(v___x_485_, 1);
v_set_487_ = lean_ctor_get(v_a_484_, 0);
v_order_488_ = lean_ctor_get(v_a_484_, 1);
v___x_489_ = lean_box(0);
v___x_490_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(v_val_486_, v_set_487_);
if (v___x_490_ == 0)
{
lean_object* v___x_492_; uint8_t v_isShared_493_; uint8_t v_isSharedCheck_500_; 
lean_inc_ref(v_order_488_);
lean_inc(v_set_487_);
v_isSharedCheck_500_ = !lean_is_exclusive(v_a_484_);
if (v_isSharedCheck_500_ == 0)
{
lean_object* v_unused_501_; lean_object* v_unused_502_; 
v_unused_501_ = lean_ctor_get(v_a_484_, 1);
lean_dec(v_unused_501_);
v_unused_502_ = lean_ctor_get(v_a_484_, 0);
lean_dec(v_unused_502_);
v___x_492_ = v_a_484_;
v_isShared_493_ = v_isSharedCheck_500_;
goto v_resetjp_491_;
}
else
{
lean_dec(v_a_484_);
v___x_492_ = lean_box(0);
v_isShared_493_ = v_isSharedCheck_500_;
goto v_resetjp_491_;
}
v_resetjp_491_:
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_497_; 
lean_inc(v_val_486_);
v___x_494_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(v_val_486_, v___x_489_, v_set_487_);
v___x_495_ = lean_array_push(v_order_488_, v_val_486_);
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 1, v___x_495_);
lean_ctor_set(v___x_492_, 0, v___x_494_);
v___x_497_ = v___x_492_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v___x_494_);
lean_ctor_set(v_reuseFailAlloc_499_, 1, v___x_495_);
v___x_497_ = v_reuseFailAlloc_499_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
lean_object* v___x_498_; 
v___x_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_498_, 0, v___x_489_);
lean_ctor_set(v___x_498_, 1, v___x_497_);
return v___x_498_;
}
}
}
else
{
lean_object* v___x_503_; 
lean_dec(v_val_486_);
v___x_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_489_);
lean_ctor_set(v___x_503_, 1, v_a_484_);
return v___x_503_;
}
}
else
{
lean_object* v___x_504_; lean_object* v___x_505_; 
lean_dec(v___x_485_);
v___x_504_ = lean_box(0);
v___x_505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_505_, 0, v___x_504_);
lean_ctor_set(v___x_505_, 1, v_a_484_);
return v___x_505_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectInitDecl___boxed(lean_object* v_fn_506_, lean_object* v_a_507_, lean_object* v_a_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l_Lean_IR_CollectUsedDecls_collectInitDecl(v_fn_506_, v_a_507_, v_a_508_);
lean_dec_ref(v_a_507_);
lean_dec(v_fn_506_);
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDecl(lean_object* v_x_510_, lean_object* v_a_511_, lean_object* v_a_512_){
_start:
{
if (lean_ptr_tag(v_x_510_) == 0)
{
lean_object* v_f_513_; lean_object* v_body_514_; lean_object* v___x_515_; lean_object* v_snd_516_; lean_object* v___x_517_; 
v_f_513_ = lean_ctor_get(v_x_510_, 0);
lean_inc(v_f_513_);
v_body_514_ = lean_ctor_get(v_x_510_, 3);
lean_inc(v_body_514_);
lean_dec_ref_known(v_x_510_, 5);
v___x_515_ = l_Lean_IR_CollectUsedDecls_collectInitDecl(v_f_513_, v_a_511_, v_a_512_);
lean_dec(v_f_513_);
v_snd_516_ = lean_ctor_get(v___x_515_, 1);
lean_inc(v_snd_516_);
lean_dec_ref(v___x_515_);
v___x_517_ = l_Lean_IR_CollectUsedDecls_collectFnBody(v_body_514_, v_a_511_, v_snd_516_);
return v___x_517_;
}
else
{
lean_object* v_f_518_; lean_object* v___x_519_; 
v_f_518_ = lean_ctor_get(v_x_510_, 0);
lean_inc(v_f_518_);
lean_dec_ref_known(v_x_510_, 4);
v___x_519_ = l_Lean_IR_CollectUsedDecls_collectInitDecl(v_f_518_, v_a_511_, v_a_512_);
lean_dec(v_f_518_);
return v___x_519_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDecl___boxed(lean_object* v_x_520_, lean_object* v_a_521_, lean_object* v_a_522_){
_start:
{
lean_object* v_res_523_; 
v_res_523_ = l_Lean_IR_CollectUsedDecls_collectDecl(v_x_520_, v_a_521_, v_a_522_);
lean_dec_ref(v_a_521_);
return v_res_523_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0(lean_object* v_as_524_, lean_object* v___y_525_, lean_object* v___y_526_){
_start:
{
if (!lean_is_scalar(v_as_524_))
{
lean_object* v_head_529_; lean_object* v_tail_530_; lean_object* v___x_531_; lean_object* v_snd_532_; lean_object* v___y_534_; lean_object* v_f_552_; 
v_head_529_ = lean_ctor_get(v_as_524_, 0);
lean_inc_n(v_head_529_, 2);
v_tail_530_ = lean_ctor_get(v_as_524_, 1);
lean_inc(v_tail_530_);
lean_dec_ref_known(v_as_524_, 2);
v___x_531_ = l_Lean_IR_CollectUsedDecls_collectDecl(v_head_529_, v___y_525_, v___y_526_);
v_snd_532_ = lean_ctor_get(v___x_531_, 1);
lean_inc(v_snd_532_);
lean_dec_ref(v___x_531_);
v_f_552_ = lean_ctor_get(v_head_529_, 0);
lean_inc(v_f_552_);
lean_dec(v_head_529_);
v___y_534_ = v_f_552_;
goto v___jp_533_;
v___jp_533_:
{
lean_object* v_set_535_; lean_object* v_order_536_; uint8_t v___x_537_; 
v_set_535_ = lean_ctor_get(v_snd_532_, 0);
v_order_536_ = lean_ctor_get(v_snd_532_, 1);
v___x_537_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(v___y_534_, v_set_535_);
if (v___x_537_ == 0)
{
lean_object* v___x_539_; uint8_t v_isShared_540_; uint8_t v_isSharedCheck_548_; 
lean_inc_ref(v_order_536_);
lean_inc(v_set_535_);
v_isSharedCheck_548_ = !lean_is_exclusive(v_snd_532_);
if (v_isSharedCheck_548_ == 0)
{
lean_object* v_unused_549_; lean_object* v_unused_550_; 
v_unused_549_ = lean_ctor_get(v_snd_532_, 1);
lean_dec(v_unused_549_);
v_unused_550_ = lean_ctor_get(v_snd_532_, 0);
lean_dec(v_unused_550_);
v___x_539_ = v_snd_532_;
v_isShared_540_ = v_isSharedCheck_548_;
goto v_resetjp_538_;
}
else
{
lean_dec(v_snd_532_);
v___x_539_ = lean_box(0);
v_isShared_540_ = v_isSharedCheck_548_;
goto v_resetjp_538_;
}
v_resetjp_538_:
{
lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_545_; 
v___x_541_ = lean_box(0);
lean_inc(v___y_534_);
v___x_542_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(v___y_534_, v___x_541_, v_set_535_);
v___x_543_ = lean_array_push(v_order_536_, v___y_534_);
if (v_isShared_540_ == 0)
{
lean_ctor_set(v___x_539_, 1, v___x_543_);
lean_ctor_set(v___x_539_, 0, v___x_542_);
v___x_545_ = v___x_539_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v___x_542_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v___x_543_);
v___x_545_ = v_reuseFailAlloc_547_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
v_as_524_ = v_tail_530_;
v___y_526_ = v___x_545_;
goto _start;
}
}
}
else
{
lean_dec(v___y_534_);
v_as_524_ = v_tail_530_;
v___y_526_ = v_snd_532_;
goto _start;
}
}
}
else
{
lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_527_ = lean_box(0);
v___x_528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_528_, 0, v___x_527_);
lean_ctor_set(v___x_528_, 1, v___y_526_);
return v___x_528_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0___boxed(lean_object* v_as_553_, lean_object* v___y_554_, lean_object* v___y_555_){
_start:
{
lean_object* v_res_556_; 
v_res_556_ = l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0(v_as_553_, v___y_554_, v___y_555_);
lean_dec_ref(v___y_554_);
return v_res_556_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDeclLoop(lean_object* v_decls_557_, lean_object* v_a_558_, lean_object* v_a_559_){
_start:
{
lean_object* v___x_560_; 
v___x_560_ = l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0(v_decls_557_, v_a_558_, v_a_559_);
return v___x_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDeclLoop___boxed(lean_object* v_decls_561_, lean_object* v_a_562_, lean_object* v_a_563_){
_start:
{
lean_object* v_res_564_; 
v_res_564_ = l_Lean_IR_CollectUsedDecls_collectDeclLoop(v_decls_561_, v_a_562_, v_a_563_);
lean_dec_ref(v_a_562_);
return v_res_564_;
}
}
static lean_object* _init_l_Lean_IR_collectUsedDecls___closed__1(void){
_start:
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_567_ = ((lean_object*)(l_Lean_IR_collectUsedDecls___closed__0));
v___x_568_ = l_Lean_NameSet_empty;
v___x_569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_569_, 0, v___x_568_);
lean_ctor_set(v___x_569_, 1, v___x_567_);
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_collectUsedDecls(lean_object* v_env_570_, lean_object* v_decls_571_){
_start:
{
lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v_snd_574_; lean_object* v_order_575_; 
v___x_572_ = lean_obj_once(&l_Lean_IR_collectUsedDecls___closed__1, &l_Lean_IR_collectUsedDecls___closed__1_once, _init_l_Lean_IR_collectUsedDecls___closed__1);
v___x_573_ = l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0(v_decls_571_, v_env_570_, v___x_572_);
v_snd_574_ = lean_ctor_get(v___x_573_, 1);
lean_inc(v_snd_574_);
lean_dec_ref(v___x_573_);
v_order_575_ = lean_ctor_get(v_snd_574_, 1);
lean_inc_ref(v_order_575_);
lean_dec(v_snd_574_);
return v_order_575_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_collectUsedDecls___boxed(lean_object* v_env_576_, lean_object* v_decls_577_){
_start:
{
lean_object* v_res_578_; 
v_res_578_ = l_Lean_IR_collectUsedDecls(v_env_576_, v_decls_577_);
lean_dec_ref(v_env_576_);
return v_res_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectVar(lean_object* v_x_581_, lean_object* v_t_582_, lean_object* v_x_583_){
_start:
{
lean_object* v_fst_584_; lean_object* v_snd_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_595_; 
v_fst_584_ = lean_ctor_get(v_x_583_, 0);
v_snd_585_ = lean_ctor_get(v_x_583_, 1);
v_isSharedCheck_595_ = !lean_is_exclusive(v_x_583_);
if (v_isSharedCheck_595_ == 0)
{
v___x_587_ = v_x_583_;
v_isShared_588_ = v_isSharedCheck_595_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_snd_585_);
lean_inc(v_fst_584_);
lean_dec(v_x_583_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_595_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_593_; 
v___x_589_ = ((lean_object*)(l_Lean_IR_CollectMaps_collectVar___closed__0));
v___x_590_ = ((lean_object*)(l_Lean_IR_CollectMaps_collectVar___closed__1));
v___x_591_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_589_, v___x_590_, v_fst_584_, v_x_581_, v_t_582_);
if (v_isShared_588_ == 0)
{
lean_ctor_set(v___x_587_, 0, v___x_591_);
v___x_593_ = v___x_587_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v___x_591_);
lean_ctor_set(v_reuseFailAlloc_594_, 1, v_snd_585_);
v___x_593_ = v_reuseFailAlloc_594_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
return v___x_593_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_596_, lean_object* v_x_597_){
_start:
{
if (!lean_is_scalar(v_x_597_))
{
lean_object* v_key_598_; lean_object* v_value_599_; lean_object* v_tail_600_; lean_object* v___x_602_; uint8_t v_isShared_603_; uint8_t v_isSharedCheck_623_; 
v_key_598_ = lean_ctor_get(v_x_597_, 0);
v_value_599_ = lean_ctor_get(v_x_597_, 1);
v_tail_600_ = lean_ctor_get(v_x_597_, 2);
v_isSharedCheck_623_ = !lean_is_exclusive(v_x_597_);
if (v_isSharedCheck_623_ == 0)
{
v___x_602_ = v_x_597_;
v_isShared_603_ = v_isSharedCheck_623_;
goto v_resetjp_601_;
}
else
{
lean_inc(v_tail_600_);
lean_inc(v_value_599_);
lean_inc(v_key_598_);
lean_dec(v_x_597_);
v___x_602_ = lean_box(0);
v_isShared_603_ = v_isSharedCheck_623_;
goto v_resetjp_601_;
}
v_resetjp_601_:
{
lean_object* v___x_604_; uint64_t v___x_605_; uint64_t v___x_606_; uint64_t v___x_607_; uint64_t v_fold_608_; uint64_t v___x_609_; uint64_t v___x_610_; uint64_t v___x_611_; size_t v___x_612_; size_t v___x_613_; size_t v___x_614_; size_t v___x_615_; size_t v___x_616_; lean_object* v___x_617_; lean_object* v___x_619_; 
v___x_604_ = lean_array_get_size(v_x_596_);
v___x_605_ = l_Lean_IR_instHashableVarId_hash(v_key_598_);
v___x_606_ = 32ULL;
v___x_607_ = lean_uint64_shift_right(v___x_605_, v___x_606_);
v_fold_608_ = lean_uint64_xor(v___x_605_, v___x_607_);
v___x_609_ = 16ULL;
v___x_610_ = lean_uint64_shift_right(v_fold_608_, v___x_609_);
v___x_611_ = lean_uint64_xor(v_fold_608_, v___x_610_);
v___x_612_ = lean_uint64_to_usize(v___x_611_);
v___x_613_ = lean_usize_of_nat(v___x_604_);
v___x_614_ = ((size_t)1ULL);
v___x_615_ = lean_usize_sub(v___x_613_, v___x_614_);
v___x_616_ = lean_usize_land(v___x_612_, v___x_615_);
v___x_617_ = lean_array_uget_borrowed(v_x_596_, v___x_616_);
lean_inc(v___x_617_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 2, v___x_617_);
v___x_619_ = v___x_602_;
goto v_reusejp_618_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_key_598_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v_value_599_);
lean_ctor_set(v_reuseFailAlloc_622_, 2, v___x_617_);
v___x_619_ = v_reuseFailAlloc_622_;
goto v_reusejp_618_;
}
v_reusejp_618_:
{
lean_object* v___x_620_; 
v___x_620_ = lean_array_uset(v_x_596_, v___x_616_, v___x_619_);
v_x_596_ = v___x_620_;
v_x_597_ = v_tail_600_;
goto _start;
}
}
}
else
{
return v_x_596_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2___redArg(lean_object* v_i_624_, lean_object* v_source_625_, lean_object* v_target_626_){
_start:
{
lean_object* v___x_627_; uint8_t v___x_628_; 
v___x_627_ = lean_array_get_size(v_source_625_);
v___x_628_ = lean_nat_dec_lt(v_i_624_, v___x_627_);
if (v___x_628_ == 0)
{
lean_dec_ref(v_source_625_);
lean_dec(v_i_624_);
return v_target_626_;
}
else
{
lean_object* v_xs_629_; lean_object* v_es_630_; lean_object* v___x_631_; lean_object* v_source_632_; lean_object* v_target_633_; lean_object* v___x_634_; lean_object* v___x_635_; 
v_xs_629_ = lean_ensure_exclusive_array(v_source_625_);
v_es_630_ = lean_array_fget_borrowed(v_xs_629_, v_i_624_);
v___x_631_ = lean_box(0);
v_source_632_ = lean_array_fset_exclusive_no_dec(v_xs_629_, v_i_624_, v___x_631_);
v_target_633_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4___redArg(v_target_626_, v_es_630_);
v___x_634_ = lean_unsigned_to_nat(1u);
v___x_635_ = lean_nat_add(v_i_624_, v___x_634_);
lean_dec(v_i_624_);
v_i_624_ = v___x_635_;
v_source_625_ = v_source_632_;
v_target_626_ = v_target_633_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1___redArg(lean_object* v_data_637_){
_start:
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v_nbuckets_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; 
v___x_638_ = lean_array_get_size(v_data_637_);
v___x_639_ = lean_unsigned_to_nat(2u);
v_nbuckets_640_ = lean_nat_mul(v___x_638_, v___x_639_);
v___x_641_ = lean_unsigned_to_nat(0u);
v___x_642_ = lean_box(0);
v___x_643_ = lean_mk_array(v_nbuckets_640_, v___x_642_);
v___x_644_ = lean_array_propagate_mark(v_data_637_, v___x_643_);
v___x_645_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2___redArg(v___x_641_, v_data_637_, v___x_644_);
return v___x_645_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg(lean_object* v_a_646_, lean_object* v_x_647_){
_start:
{
if (!lean_is_scalar(v_x_647_))
{
lean_object* v_key_649_; lean_object* v_tail_650_; uint8_t v___x_651_; 
v_key_649_ = lean_ctor_get(v_x_647_, 0);
v_tail_650_ = lean_ctor_get(v_x_647_, 2);
v___x_651_ = l_Lean_IR_instBEqVarId_beq(v_key_649_, v_a_646_);
if (v___x_651_ == 0)
{
v_x_647_ = v_tail_650_;
goto _start;
}
else
{
return v___x_651_;
}
}
else
{
uint8_t v___x_648_; 
v___x_648_ = 0;
return v___x_648_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg___boxed(lean_object* v_a_653_, lean_object* v_x_654_){
_start:
{
uint8_t v_res_655_; lean_object* v_r_656_; 
v_res_655_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg(v_a_653_, v_x_654_);
lean_dec(v_x_654_);
lean_dec(v_a_653_);
v_r_656_ = lean_box(v_res_655_);
return v_r_656_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2___redArg(lean_object* v_a_657_, lean_object* v_b_658_, lean_object* v_x_659_){
_start:
{
if (!lean_is_scalar(v_x_659_))
{
lean_object* v_key_660_; lean_object* v_value_661_; lean_object* v_tail_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_674_; 
v_key_660_ = lean_ctor_get(v_x_659_, 0);
v_value_661_ = lean_ctor_get(v_x_659_, 1);
v_tail_662_ = lean_ctor_get(v_x_659_, 2);
v_isSharedCheck_674_ = !lean_is_exclusive(v_x_659_);
if (v_isSharedCheck_674_ == 0)
{
v___x_664_ = v_x_659_;
v_isShared_665_ = v_isSharedCheck_674_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_tail_662_);
lean_inc(v_value_661_);
lean_inc(v_key_660_);
lean_dec(v_x_659_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_674_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
uint8_t v___x_666_; 
v___x_666_ = l_Lean_IR_instBEqVarId_beq(v_key_660_, v_a_657_);
if (v___x_666_ == 0)
{
lean_object* v___x_667_; lean_object* v___x_669_; 
v___x_667_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2___redArg(v_a_657_, v_b_658_, v_tail_662_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 2, v___x_667_);
v___x_669_ = v___x_664_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v_key_660_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v_value_661_);
lean_ctor_set(v_reuseFailAlloc_670_, 2, v___x_667_);
v___x_669_ = v_reuseFailAlloc_670_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
return v___x_669_;
}
}
else
{
lean_object* v___x_672_; 
lean_dec(v_value_661_);
lean_dec(v_key_660_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 1, v_b_658_);
lean_ctor_set(v___x_664_, 0, v_a_657_);
v___x_672_ = v___x_664_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_a_657_);
lean_ctor_set(v_reuseFailAlloc_673_, 1, v_b_658_);
lean_ctor_set(v_reuseFailAlloc_673_, 2, v_tail_662_);
v___x_672_ = v_reuseFailAlloc_673_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
return v___x_672_;
}
}
}
}
else
{
lean_dec(v_b_658_);
lean_dec(v_a_657_);
return v_x_659_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0___redArg(lean_object* v_m_675_, lean_object* v_a_676_, lean_object* v_b_677_){
_start:
{
lean_object* v_size_678_; lean_object* v_buckets_679_; lean_object* v___x_681_; uint8_t v_isShared_682_; uint8_t v_isSharedCheck_722_; 
v_size_678_ = lean_ctor_get(v_m_675_, 0);
v_buckets_679_ = lean_ctor_get(v_m_675_, 1);
v_isSharedCheck_722_ = !lean_is_exclusive(v_m_675_);
if (v_isSharedCheck_722_ == 0)
{
v___x_681_ = v_m_675_;
v_isShared_682_ = v_isSharedCheck_722_;
goto v_resetjp_680_;
}
else
{
lean_inc(v_buckets_679_);
lean_inc(v_size_678_);
lean_dec(v_m_675_);
v___x_681_ = lean_box(0);
v_isShared_682_ = v_isSharedCheck_722_;
goto v_resetjp_680_;
}
v_resetjp_680_:
{
lean_object* v___x_683_; uint64_t v___x_684_; uint64_t v___x_685_; uint64_t v___x_686_; uint64_t v_fold_687_; uint64_t v___x_688_; uint64_t v___x_689_; uint64_t v___x_690_; size_t v___x_691_; size_t v___x_692_; size_t v___x_693_; size_t v___x_694_; size_t v___x_695_; lean_object* v_bkt_696_; uint8_t v___x_697_; 
v___x_683_ = lean_array_get_size(v_buckets_679_);
v___x_684_ = l_Lean_IR_instHashableVarId_hash(v_a_676_);
v___x_685_ = 32ULL;
v___x_686_ = lean_uint64_shift_right(v___x_684_, v___x_685_);
v_fold_687_ = lean_uint64_xor(v___x_684_, v___x_686_);
v___x_688_ = 16ULL;
v___x_689_ = lean_uint64_shift_right(v_fold_687_, v___x_688_);
v___x_690_ = lean_uint64_xor(v_fold_687_, v___x_689_);
v___x_691_ = lean_uint64_to_usize(v___x_690_);
v___x_692_ = lean_usize_of_nat(v___x_683_);
v___x_693_ = ((size_t)1ULL);
v___x_694_ = lean_usize_sub(v___x_692_, v___x_693_);
v___x_695_ = lean_usize_land(v___x_691_, v___x_694_);
v_bkt_696_ = lean_array_uget_borrowed(v_buckets_679_, v___x_695_);
v___x_697_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg(v_a_676_, v_bkt_696_);
if (v___x_697_ == 0)
{
lean_object* v___x_698_; lean_object* v_size_x27_699_; lean_object* v___x_700_; lean_object* v_buckets_x27_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; uint8_t v___x_707_; 
v___x_698_ = lean_unsigned_to_nat(1u);
v_size_x27_699_ = lean_nat_add(v_size_678_, v___x_698_);
lean_dec(v_size_678_);
lean_inc(v_bkt_696_);
v___x_700_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_700_, 0, v_a_676_);
lean_ctor_set(v___x_700_, 1, v_b_677_);
lean_ctor_set(v___x_700_, 2, v_bkt_696_);
v_buckets_x27_701_ = lean_array_uset(v_buckets_679_, v___x_695_, v___x_700_);
v___x_702_ = lean_unsigned_to_nat(4u);
v___x_703_ = lean_nat_mul(v_size_x27_699_, v___x_702_);
v___x_704_ = lean_unsigned_to_nat(3u);
v___x_705_ = lean_nat_div(v___x_703_, v___x_704_);
lean_dec(v___x_703_);
v___x_706_ = lean_array_get_size(v_buckets_x27_701_);
v___x_707_ = lean_nat_dec_le(v___x_705_, v___x_706_);
lean_dec(v___x_705_);
if (v___x_707_ == 0)
{
lean_object* v_val_708_; lean_object* v___x_710_; 
v_val_708_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1___redArg(v_buckets_x27_701_);
if (v_isShared_682_ == 0)
{
lean_ctor_set(v___x_681_, 1, v_val_708_);
lean_ctor_set(v___x_681_, 0, v_size_x27_699_);
v___x_710_ = v___x_681_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v_size_x27_699_);
lean_ctor_set(v_reuseFailAlloc_711_, 1, v_val_708_);
v___x_710_ = v_reuseFailAlloc_711_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
return v___x_710_;
}
}
else
{
lean_object* v___x_713_; 
if (v_isShared_682_ == 0)
{
lean_ctor_set(v___x_681_, 1, v_buckets_x27_701_);
lean_ctor_set(v___x_681_, 0, v_size_x27_699_);
v___x_713_ = v___x_681_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v_size_x27_699_);
lean_ctor_set(v_reuseFailAlloc_714_, 1, v_buckets_x27_701_);
v___x_713_ = v_reuseFailAlloc_714_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
return v___x_713_;
}
}
}
else
{
lean_object* v___x_715_; lean_object* v_buckets_x27_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_720_; 
lean_inc(v_bkt_696_);
v___x_715_ = lean_box(0);
v_buckets_x27_716_ = lean_array_uset(v_buckets_679_, v___x_695_, v___x_715_);
v___x_717_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2___redArg(v_a_676_, v_b_677_, v_bkt_696_);
v___x_718_ = lean_array_uset(v_buckets_x27_716_, v___x_695_, v___x_717_);
if (v_isShared_682_ == 0)
{
lean_ctor_set(v___x_681_, 1, v___x_718_);
v___x_720_ = v___x_681_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v_size_678_);
lean_ctor_set(v_reuseFailAlloc_721_, 1, v___x_718_);
v___x_720_ = v_reuseFailAlloc_721_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
return v___x_720_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1(lean_object* v_as_723_, size_t v_i_724_, size_t v_stop_725_, lean_object* v_b_726_){
_start:
{
uint8_t v___x_727_; 
v___x_727_ = lean_usize_dec_eq(v_i_724_, v_stop_725_);
if (v___x_727_ == 0)
{
lean_object* v_fst_728_; lean_object* v_snd_729_; lean_object* v___x_731_; uint8_t v_isShared_732_; uint8_t v_isSharedCheck_743_; 
v_fst_728_ = lean_ctor_get(v_b_726_, 0);
v_snd_729_ = lean_ctor_get(v_b_726_, 1);
v_isSharedCheck_743_ = !lean_is_exclusive(v_b_726_);
if (v_isSharedCheck_743_ == 0)
{
v___x_731_ = v_b_726_;
v_isShared_732_ = v_isSharedCheck_743_;
goto v_resetjp_730_;
}
else
{
lean_inc(v_snd_729_);
lean_inc(v_fst_728_);
lean_dec(v_b_726_);
v___x_731_ = lean_box(0);
v_isShared_732_ = v_isSharedCheck_743_;
goto v_resetjp_730_;
}
v_resetjp_730_:
{
lean_object* v___x_733_; lean_object* v_x_734_; lean_object* v_ty_735_; lean_object* v___x_736_; lean_object* v___x_738_; 
v___x_733_ = lean_array_uget_borrowed(v_as_723_, v_i_724_);
v_x_734_ = lean_ctor_get(v___x_733_, 0);
v_ty_735_ = lean_ctor_get(v___x_733_, 1);
lean_inc(v_ty_735_);
lean_inc(v_x_734_);
v___x_736_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0___redArg(v_fst_728_, v_x_734_, v_ty_735_);
if (v_isShared_732_ == 0)
{
lean_ctor_set(v___x_731_, 0, v___x_736_);
v___x_738_ = v___x_731_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v___x_736_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v_snd_729_);
v___x_738_ = v_reuseFailAlloc_742_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
size_t v___x_739_; size_t v___x_740_; 
v___x_739_ = ((size_t)1ULL);
v___x_740_ = lean_usize_add(v_i_724_, v___x_739_);
v_i_724_ = v___x_740_;
v_b_726_ = v___x_738_;
goto _start;
}
}
}
else
{
return v_b_726_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1___boxed(lean_object* v_as_744_, lean_object* v_i_745_, lean_object* v_stop_746_, lean_object* v_b_747_){
_start:
{
size_t v_i_boxed_748_; size_t v_stop_boxed_749_; lean_object* v_res_750_; 
v_i_boxed_748_ = lean_unbox_usize(v_i_745_);
lean_dec(v_i_745_);
v_stop_boxed_749_ = lean_unbox_usize(v_stop_746_);
lean_dec(v_stop_746_);
v_res_750_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1(v_as_744_, v_i_boxed_748_, v_stop_boxed_749_, v_b_747_);
lean_dec_ref(v_as_744_);
return v_res_750_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectParams(lean_object* v_ps_751_, lean_object* v_s_752_){
_start:
{
lean_object* v___x_753_; lean_object* v___x_754_; uint8_t v___x_755_; 
v___x_753_ = lean_unsigned_to_nat(0u);
v___x_754_ = lean_array_get_size(v_ps_751_);
v___x_755_ = lean_nat_dec_lt(v___x_753_, v___x_754_);
if (v___x_755_ == 0)
{
return v_s_752_;
}
else
{
size_t v___x_756_; size_t v___x_757_; lean_object* v___x_758_; 
v___x_756_ = ((size_t)0ULL);
v___x_757_ = lean_usize_of_nat(v___x_754_);
v___x_758_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1(v_ps_751_, v___x_756_, v___x_757_, v_s_752_);
return v___x_758_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectParams___boxed(lean_object* v_ps_759_, lean_object* v_s_760_){
_start:
{
lean_object* v_res_761_; 
v_res_761_ = l_Lean_IR_CollectMaps_collectParams(v_ps_759_, v_s_760_);
lean_dec_ref(v_ps_759_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0(lean_object* v_00_u03b2_762_, lean_object* v_m_763_, lean_object* v_a_764_, lean_object* v_b_765_){
_start:
{
lean_object* v___x_766_; 
v___x_766_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0___redArg(v_m_763_, v_a_764_, v_b_765_);
return v___x_766_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0(lean_object* v_00_u03b2_767_, lean_object* v_a_768_, lean_object* v_x_769_){
_start:
{
uint8_t v___x_770_; 
v___x_770_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg(v_a_768_, v_x_769_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___boxed(lean_object* v_00_u03b2_771_, lean_object* v_a_772_, lean_object* v_x_773_){
_start:
{
uint8_t v_res_774_; lean_object* v_r_775_; 
v_res_774_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0(v_00_u03b2_771_, v_a_772_, v_x_773_);
lean_dec(v_x_773_);
lean_dec(v_a_772_);
v_r_775_ = lean_box(v_res_774_);
return v_r_775_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1(lean_object* v_00_u03b2_776_, lean_object* v_data_777_){
_start:
{
lean_object* v___x_778_; 
v___x_778_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1___redArg(v_data_777_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2(lean_object* v_00_u03b2_779_, lean_object* v_a_780_, lean_object* v_b_781_, lean_object* v_x_782_){
_start:
{
lean_object* v___x_783_; 
v___x_783_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2___redArg(v_a_780_, v_b_781_, v_x_782_);
return v___x_783_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_784_, lean_object* v_i_785_, lean_object* v_source_786_, lean_object* v_target_787_){
_start:
{
lean_object* v___x_788_; 
v___x_788_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2___redArg(v_i_785_, v_source_786_, v_target_787_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_789_, lean_object* v_x_790_, lean_object* v_x_791_){
_start:
{
lean_object* v___x_792_; 
v___x_792_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4___redArg(v_x_790_, v_x_791_);
return v___x_792_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectJP(lean_object* v_j_795_, lean_object* v_xs_796_, lean_object* v_x_797_){
_start:
{
lean_object* v_fst_798_; lean_object* v_snd_799_; lean_object* v___x_801_; uint8_t v_isShared_802_; uint8_t v_isSharedCheck_809_; 
v_fst_798_ = lean_ctor_get(v_x_797_, 0);
v_snd_799_ = lean_ctor_get(v_x_797_, 1);
v_isSharedCheck_809_ = !lean_is_exclusive(v_x_797_);
if (v_isSharedCheck_809_ == 0)
{
v___x_801_ = v_x_797_;
v_isShared_802_ = v_isSharedCheck_809_;
goto v_resetjp_800_;
}
else
{
lean_inc(v_snd_799_);
lean_inc(v_fst_798_);
lean_dec(v_x_797_);
v___x_801_ = lean_box(0);
v_isShared_802_ = v_isSharedCheck_809_;
goto v_resetjp_800_;
}
v_resetjp_800_:
{
lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_807_; 
v___x_803_ = ((lean_object*)(l_Lean_IR_CollectMaps_collectJP___closed__0));
v___x_804_ = ((lean_object*)(l_Lean_IR_CollectMaps_collectJP___closed__1));
v___x_805_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_803_, v___x_804_, v_snd_799_, v_j_795_, v_xs_796_);
if (v_isShared_802_ == 0)
{
lean_ctor_set(v___x_801_, 1, v___x_805_);
v___x_807_ = v___x_801_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v_fst_798_);
lean_ctor_set(v_reuseFailAlloc_808_, 1, v___x_805_);
v___x_807_ = v_reuseFailAlloc_808_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
return v___x_807_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg(lean_object* v_a_810_, lean_object* v_x_811_){
_start:
{
if (!lean_is_scalar(v_x_811_))
{
lean_object* v_key_813_; lean_object* v_tail_814_; uint8_t v___x_815_; 
v_key_813_ = lean_ctor_get(v_x_811_, 0);
v_tail_814_ = lean_ctor_get(v_x_811_, 2);
v___x_815_ = l_Lean_IR_instBEqJoinPointId_beq(v_key_813_, v_a_810_);
if (v___x_815_ == 0)
{
v_x_811_ = v_tail_814_;
goto _start;
}
else
{
return v___x_815_;
}
}
else
{
uint8_t v___x_812_; 
v___x_812_ = 0;
return v___x_812_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg___boxed(lean_object* v_a_817_, lean_object* v_x_818_){
_start:
{
uint8_t v_res_819_; lean_object* v_r_820_; 
v_res_819_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg(v_a_817_, v_x_818_);
lean_dec(v_x_818_);
lean_dec(v_a_817_);
v_r_820_ = lean_box(v_res_819_);
return v_r_820_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_821_, lean_object* v_x_822_){
_start:
{
if (!lean_is_scalar(v_x_822_))
{
lean_object* v_key_823_; lean_object* v_value_824_; lean_object* v_tail_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_848_; 
v_key_823_ = lean_ctor_get(v_x_822_, 0);
v_value_824_ = lean_ctor_get(v_x_822_, 1);
v_tail_825_ = lean_ctor_get(v_x_822_, 2);
v_isSharedCheck_848_ = !lean_is_exclusive(v_x_822_);
if (v_isSharedCheck_848_ == 0)
{
v___x_827_ = v_x_822_;
v_isShared_828_ = v_isSharedCheck_848_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_tail_825_);
lean_inc(v_value_824_);
lean_inc(v_key_823_);
lean_dec(v_x_822_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_848_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
lean_object* v___x_829_; uint64_t v___x_830_; uint64_t v___x_831_; uint64_t v___x_832_; uint64_t v_fold_833_; uint64_t v___x_834_; uint64_t v___x_835_; uint64_t v___x_836_; size_t v___x_837_; size_t v___x_838_; size_t v___x_839_; size_t v___x_840_; size_t v___x_841_; lean_object* v___x_842_; lean_object* v___x_844_; 
v___x_829_ = lean_array_get_size(v_x_821_);
v___x_830_ = l_Lean_IR_instHashableJoinPointId_hash(v_key_823_);
v___x_831_ = 32ULL;
v___x_832_ = lean_uint64_shift_right(v___x_830_, v___x_831_);
v_fold_833_ = lean_uint64_xor(v___x_830_, v___x_832_);
v___x_834_ = 16ULL;
v___x_835_ = lean_uint64_shift_right(v_fold_833_, v___x_834_);
v___x_836_ = lean_uint64_xor(v_fold_833_, v___x_835_);
v___x_837_ = lean_uint64_to_usize(v___x_836_);
v___x_838_ = lean_usize_of_nat(v___x_829_);
v___x_839_ = ((size_t)1ULL);
v___x_840_ = lean_usize_sub(v___x_838_, v___x_839_);
v___x_841_ = lean_usize_land(v___x_837_, v___x_840_);
v___x_842_ = lean_array_uget_borrowed(v_x_821_, v___x_841_);
lean_inc(v___x_842_);
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 2, v___x_842_);
v___x_844_ = v___x_827_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v_key_823_);
lean_ctor_set(v_reuseFailAlloc_847_, 1, v_value_824_);
lean_ctor_set(v_reuseFailAlloc_847_, 2, v___x_842_);
v___x_844_ = v_reuseFailAlloc_847_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
lean_object* v___x_845_; 
v___x_845_ = lean_array_uset(v_x_821_, v___x_841_, v___x_844_);
v_x_821_ = v___x_845_;
v_x_822_ = v_tail_825_;
goto _start;
}
}
}
else
{
return v_x_821_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2___redArg(lean_object* v_i_849_, lean_object* v_source_850_, lean_object* v_target_851_){
_start:
{
lean_object* v___x_852_; uint8_t v___x_853_; 
v___x_852_ = lean_array_get_size(v_source_850_);
v___x_853_ = lean_nat_dec_lt(v_i_849_, v___x_852_);
if (v___x_853_ == 0)
{
lean_dec_ref(v_source_850_);
lean_dec(v_i_849_);
return v_target_851_;
}
else
{
lean_object* v_xs_854_; lean_object* v_es_855_; lean_object* v___x_856_; lean_object* v_source_857_; lean_object* v_target_858_; lean_object* v___x_859_; lean_object* v___x_860_; 
v_xs_854_ = lean_ensure_exclusive_array(v_source_850_);
v_es_855_ = lean_array_fget_borrowed(v_xs_854_, v_i_849_);
v___x_856_ = lean_box(0);
v_source_857_ = lean_array_fset_exclusive_no_dec(v_xs_854_, v_i_849_, v___x_856_);
v_target_858_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4___redArg(v_target_851_, v_es_855_);
v___x_859_ = lean_unsigned_to_nat(1u);
v___x_860_ = lean_nat_add(v_i_849_, v___x_859_);
lean_dec(v_i_849_);
v_i_849_ = v___x_860_;
v_source_850_ = v_source_857_;
v_target_851_ = v_target_858_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1___redArg(lean_object* v_data_862_){
_start:
{
lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v_nbuckets_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_863_ = lean_array_get_size(v_data_862_);
v___x_864_ = lean_unsigned_to_nat(2u);
v_nbuckets_865_ = lean_nat_mul(v___x_863_, v___x_864_);
v___x_866_ = lean_unsigned_to_nat(0u);
v___x_867_ = lean_box(0);
v___x_868_ = lean_mk_array(v_nbuckets_865_, v___x_867_);
v___x_869_ = lean_array_propagate_mark(v_data_862_, v___x_868_);
v___x_870_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2___redArg(v___x_866_, v_data_862_, v___x_869_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2___redArg(lean_object* v_a_871_, lean_object* v_b_872_, lean_object* v_x_873_){
_start:
{
if (!lean_is_scalar(v_x_873_))
{
lean_object* v_key_874_; lean_object* v_value_875_; lean_object* v_tail_876_; lean_object* v___x_878_; uint8_t v_isShared_879_; uint8_t v_isSharedCheck_888_; 
v_key_874_ = lean_ctor_get(v_x_873_, 0);
v_value_875_ = lean_ctor_get(v_x_873_, 1);
v_tail_876_ = lean_ctor_get(v_x_873_, 2);
v_isSharedCheck_888_ = !lean_is_exclusive(v_x_873_);
if (v_isSharedCheck_888_ == 0)
{
v___x_878_ = v_x_873_;
v_isShared_879_ = v_isSharedCheck_888_;
goto v_resetjp_877_;
}
else
{
lean_inc(v_tail_876_);
lean_inc(v_value_875_);
lean_inc(v_key_874_);
lean_dec(v_x_873_);
v___x_878_ = lean_box(0);
v_isShared_879_ = v_isSharedCheck_888_;
goto v_resetjp_877_;
}
v_resetjp_877_:
{
uint8_t v___x_880_; 
v___x_880_ = l_Lean_IR_instBEqJoinPointId_beq(v_key_874_, v_a_871_);
if (v___x_880_ == 0)
{
lean_object* v___x_881_; lean_object* v___x_883_; 
v___x_881_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2___redArg(v_a_871_, v_b_872_, v_tail_876_);
if (v_isShared_879_ == 0)
{
lean_ctor_set(v___x_878_, 2, v___x_881_);
v___x_883_ = v___x_878_;
goto v_reusejp_882_;
}
else
{
lean_object* v_reuseFailAlloc_884_; 
v_reuseFailAlloc_884_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_884_, 0, v_key_874_);
lean_ctor_set(v_reuseFailAlloc_884_, 1, v_value_875_);
lean_ctor_set(v_reuseFailAlloc_884_, 2, v___x_881_);
v___x_883_ = v_reuseFailAlloc_884_;
goto v_reusejp_882_;
}
v_reusejp_882_:
{
return v___x_883_;
}
}
else
{
lean_object* v___x_886_; 
lean_dec(v_value_875_);
lean_dec(v_key_874_);
if (v_isShared_879_ == 0)
{
lean_ctor_set(v___x_878_, 1, v_b_872_);
lean_ctor_set(v___x_878_, 0, v_a_871_);
v___x_886_ = v___x_878_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_a_871_);
lean_ctor_set(v_reuseFailAlloc_887_, 1, v_b_872_);
lean_ctor_set(v_reuseFailAlloc_887_, 2, v_tail_876_);
v___x_886_ = v_reuseFailAlloc_887_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
return v___x_886_;
}
}
}
}
else
{
lean_dec(v_b_872_);
lean_dec(v_a_871_);
return v_x_873_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0___redArg(lean_object* v_m_889_, lean_object* v_a_890_, lean_object* v_b_891_){
_start:
{
lean_object* v_size_892_; lean_object* v_buckets_893_; lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_936_; 
v_size_892_ = lean_ctor_get(v_m_889_, 0);
v_buckets_893_ = lean_ctor_get(v_m_889_, 1);
v_isSharedCheck_936_ = !lean_is_exclusive(v_m_889_);
if (v_isSharedCheck_936_ == 0)
{
v___x_895_ = v_m_889_;
v_isShared_896_ = v_isSharedCheck_936_;
goto v_resetjp_894_;
}
else
{
lean_inc(v_buckets_893_);
lean_inc(v_size_892_);
lean_dec(v_m_889_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_936_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
lean_object* v___x_897_; uint64_t v___x_898_; uint64_t v___x_899_; uint64_t v___x_900_; uint64_t v_fold_901_; uint64_t v___x_902_; uint64_t v___x_903_; uint64_t v___x_904_; size_t v___x_905_; size_t v___x_906_; size_t v___x_907_; size_t v___x_908_; size_t v___x_909_; lean_object* v_bkt_910_; uint8_t v___x_911_; 
v___x_897_ = lean_array_get_size(v_buckets_893_);
v___x_898_ = l_Lean_IR_instHashableJoinPointId_hash(v_a_890_);
v___x_899_ = 32ULL;
v___x_900_ = lean_uint64_shift_right(v___x_898_, v___x_899_);
v_fold_901_ = lean_uint64_xor(v___x_898_, v___x_900_);
v___x_902_ = 16ULL;
v___x_903_ = lean_uint64_shift_right(v_fold_901_, v___x_902_);
v___x_904_ = lean_uint64_xor(v_fold_901_, v___x_903_);
v___x_905_ = lean_uint64_to_usize(v___x_904_);
v___x_906_ = lean_usize_of_nat(v___x_897_);
v___x_907_ = ((size_t)1ULL);
v___x_908_ = lean_usize_sub(v___x_906_, v___x_907_);
v___x_909_ = lean_usize_land(v___x_905_, v___x_908_);
v_bkt_910_ = lean_array_uget_borrowed(v_buckets_893_, v___x_909_);
v___x_911_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg(v_a_890_, v_bkt_910_);
if (v___x_911_ == 0)
{
lean_object* v___x_912_; lean_object* v_size_x27_913_; lean_object* v___x_914_; lean_object* v_buckets_x27_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; uint8_t v___x_921_; 
v___x_912_ = lean_unsigned_to_nat(1u);
v_size_x27_913_ = lean_nat_add(v_size_892_, v___x_912_);
lean_dec(v_size_892_);
lean_inc(v_bkt_910_);
v___x_914_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_914_, 0, v_a_890_);
lean_ctor_set(v___x_914_, 1, v_b_891_);
lean_ctor_set(v___x_914_, 2, v_bkt_910_);
v_buckets_x27_915_ = lean_array_uset(v_buckets_893_, v___x_909_, v___x_914_);
v___x_916_ = lean_unsigned_to_nat(4u);
v___x_917_ = lean_nat_mul(v_size_x27_913_, v___x_916_);
v___x_918_ = lean_unsigned_to_nat(3u);
v___x_919_ = lean_nat_div(v___x_917_, v___x_918_);
lean_dec(v___x_917_);
v___x_920_ = lean_array_get_size(v_buckets_x27_915_);
v___x_921_ = lean_nat_dec_le(v___x_919_, v___x_920_);
lean_dec(v___x_919_);
if (v___x_921_ == 0)
{
lean_object* v_val_922_; lean_object* v___x_924_; 
v_val_922_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1___redArg(v_buckets_x27_915_);
if (v_isShared_896_ == 0)
{
lean_ctor_set(v___x_895_, 1, v_val_922_);
lean_ctor_set(v___x_895_, 0, v_size_x27_913_);
v___x_924_ = v___x_895_;
goto v_reusejp_923_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v_size_x27_913_);
lean_ctor_set(v_reuseFailAlloc_925_, 1, v_val_922_);
v___x_924_ = v_reuseFailAlloc_925_;
goto v_reusejp_923_;
}
v_reusejp_923_:
{
return v___x_924_;
}
}
else
{
lean_object* v___x_927_; 
if (v_isShared_896_ == 0)
{
lean_ctor_set(v___x_895_, 1, v_buckets_x27_915_);
lean_ctor_set(v___x_895_, 0, v_size_x27_913_);
v___x_927_ = v___x_895_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v_size_x27_913_);
lean_ctor_set(v_reuseFailAlloc_928_, 1, v_buckets_x27_915_);
v___x_927_ = v_reuseFailAlloc_928_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
return v___x_927_;
}
}
}
else
{
lean_object* v___x_929_; lean_object* v_buckets_x27_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_934_; 
lean_inc(v_bkt_910_);
v___x_929_ = lean_box(0);
v_buckets_x27_930_ = lean_array_uset(v_buckets_893_, v___x_909_, v___x_929_);
v___x_931_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2___redArg(v_a_890_, v_b_891_, v_bkt_910_);
v___x_932_ = lean_array_uset(v_buckets_x27_930_, v___x_909_, v___x_931_);
if (v_isShared_896_ == 0)
{
lean_ctor_set(v___x_895_, 1, v___x_932_);
v___x_934_ = v___x_895_;
goto v_reusejp_933_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v_size_892_);
lean_ctor_set(v_reuseFailAlloc_935_, 1, v___x_932_);
v___x_934_ = v_reuseFailAlloc_935_;
goto v_reusejp_933_;
}
v_reusejp_933_:
{
return v___x_934_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectFnBody(lean_object* v_x_937_, lean_object* v_a_938_){
_start:
{
switch(lean_obj_tag(v_x_937_))
{
case 0:
{
lean_object* v_x_939_; lean_object* v_ty_940_; lean_object* v_b_941_; lean_object* v___x_942_; lean_object* v_fst_943_; lean_object* v_snd_944_; lean_object* v___x_946_; uint8_t v_isShared_947_; uint8_t v_isSharedCheck_952_; 
v_x_939_ = lean_ctor_get(v_x_937_, 0);
lean_inc(v_x_939_);
v_ty_940_ = lean_ctor_get(v_x_937_, 1);
lean_inc(v_ty_940_);
v_b_941_ = lean_ctor_get(v_x_937_, 3);
lean_inc(v_b_941_);
lean_dec_ref_known(v_x_937_, 4);
v___x_942_ = l_Lean_IR_CollectMaps_collectFnBody(v_b_941_, v_a_938_);
v_fst_943_ = lean_ctor_get(v___x_942_, 0);
v_snd_944_ = lean_ctor_get(v___x_942_, 1);
v_isSharedCheck_952_ = !lean_is_exclusive(v___x_942_);
if (v_isSharedCheck_952_ == 0)
{
v___x_946_ = v___x_942_;
v_isShared_947_ = v_isSharedCheck_952_;
goto v_resetjp_945_;
}
else
{
lean_inc(v_snd_944_);
lean_inc(v_fst_943_);
lean_dec(v___x_942_);
v___x_946_ = lean_box(0);
v_isShared_947_ = v_isSharedCheck_952_;
goto v_resetjp_945_;
}
v_resetjp_945_:
{
lean_object* v___x_948_; lean_object* v___x_950_; 
v___x_948_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0___redArg(v_fst_943_, v_x_939_, v_ty_940_);
if (v_isShared_947_ == 0)
{
lean_ctor_set(v___x_946_, 0, v___x_948_);
v___x_950_ = v___x_946_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_951_; 
v_reuseFailAlloc_951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_951_, 0, v___x_948_);
lean_ctor_set(v_reuseFailAlloc_951_, 1, v_snd_944_);
v___x_950_ = v_reuseFailAlloc_951_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
return v___x_950_;
}
}
}
case 1:
{
lean_object* v_j_953_; lean_object* v_xs_954_; lean_object* v_v_955_; lean_object* v_b_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v_fst_960_; lean_object* v_snd_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_969_; 
v_j_953_ = lean_ctor_get(v_x_937_, 0);
lean_inc(v_j_953_);
v_xs_954_ = lean_ctor_get(v_x_937_, 1);
lean_inc_ref(v_xs_954_);
v_v_955_ = lean_ctor_get(v_x_937_, 2);
lean_inc(v_v_955_);
v_b_956_ = lean_ctor_get(v_x_937_, 3);
lean_inc(v_b_956_);
lean_dec_ref_known(v_x_937_, 4);
v___x_957_ = l_Lean_IR_CollectMaps_collectFnBody(v_b_956_, v_a_938_);
v___x_958_ = l_Lean_IR_CollectMaps_collectFnBody(v_v_955_, v___x_957_);
v___x_959_ = l_Lean_IR_CollectMaps_collectParams(v_xs_954_, v___x_958_);
v_fst_960_ = lean_ctor_get(v___x_959_, 0);
v_snd_961_ = lean_ctor_get(v___x_959_, 1);
v_isSharedCheck_969_ = !lean_is_exclusive(v___x_959_);
if (v_isSharedCheck_969_ == 0)
{
v___x_963_ = v___x_959_;
v_isShared_964_ = v_isSharedCheck_969_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_snd_961_);
lean_inc(v_fst_960_);
lean_dec(v___x_959_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_969_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v___x_965_; lean_object* v___x_967_; 
v___x_965_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0___redArg(v_snd_961_, v_j_953_, v_xs_954_);
if (v_isShared_964_ == 0)
{
lean_ctor_set(v___x_963_, 1, v___x_965_);
v___x_967_ = v___x_963_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_fst_960_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v___x_965_);
v___x_967_ = v_reuseFailAlloc_968_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
return v___x_967_;
}
}
}
case 9:
{
lean_object* v_cs_970_; lean_object* v___x_971_; lean_object* v___x_972_; uint8_t v___x_973_; 
v_cs_970_ = lean_ctor_get(v_x_937_, 3);
lean_inc_ref(v_cs_970_);
lean_dec_ref_known(v_x_937_, 4);
v___x_971_ = lean_unsigned_to_nat(0u);
v___x_972_ = lean_array_get_size(v_cs_970_);
v___x_973_ = lean_nat_dec_lt(v___x_971_, v___x_972_);
if (v___x_973_ == 0)
{
lean_dec_ref(v_cs_970_);
return v_a_938_;
}
else
{
size_t v___x_974_; size_t v___x_975_; lean_object* v___x_976_; 
v___x_974_ = ((size_t)0ULL);
v___x_975_ = lean_usize_of_nat(v___x_972_);
v___x_976_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1(v_cs_970_, v___x_974_, v___x_975_, v_a_938_);
lean_dec_ref(v_cs_970_);
return v___x_976_;
}
}
default: 
{
uint8_t v___x_977_; 
v___x_977_ = l_Lean_IR_FnBody_isTerminal(v_x_937_);
if (v___x_977_ == 0)
{
lean_object* v___x_978_; 
v___x_978_ = l_Lean_IR_FnBody_body(v_x_937_);
lean_dec(v_x_937_);
v_x_937_ = v___x_978_;
goto _start;
}
else
{
lean_dec(v_x_937_);
return v_a_938_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1(lean_object* v_as_980_, size_t v_i_981_, size_t v_stop_982_, lean_object* v_b_983_){
_start:
{
uint8_t v___x_984_; 
v___x_984_ = lean_usize_dec_eq(v_i_981_, v_stop_982_);
if (v___x_984_ == 0)
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; size_t v___x_988_; size_t v___x_989_; 
v___x_985_ = lean_array_uget_borrowed(v_as_980_, v_i_981_);
v___x_986_ = l_Lean_IR_Alt_body(v___x_985_);
v___x_987_ = l_Lean_IR_CollectMaps_collectFnBody(v___x_986_, v_b_983_);
v___x_988_ = ((size_t)1ULL);
v___x_989_ = lean_usize_add(v_i_981_, v___x_988_);
v_i_981_ = v___x_989_;
v_b_983_ = v___x_987_;
goto _start;
}
else
{
return v_b_983_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1___boxed(lean_object* v_as_991_, lean_object* v_i_992_, lean_object* v_stop_993_, lean_object* v_b_994_){
_start:
{
size_t v_i_boxed_995_; size_t v_stop_boxed_996_; lean_object* v_res_997_; 
v_i_boxed_995_ = lean_unbox_usize(v_i_992_);
lean_dec(v_i_992_);
v_stop_boxed_996_ = lean_unbox_usize(v_stop_993_);
lean_dec(v_stop_993_);
v_res_997_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1(v_as_991_, v_i_boxed_995_, v_stop_boxed_996_, v_b_994_);
lean_dec_ref(v_as_991_);
return v_res_997_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0(lean_object* v_00_u03b2_998_, lean_object* v_m_999_, lean_object* v_a_1000_, lean_object* v_b_1001_){
_start:
{
lean_object* v___x_1002_; 
v___x_1002_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0___redArg(v_m_999_, v_a_1000_, v_b_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0(lean_object* v_00_u03b2_1003_, lean_object* v_a_1004_, lean_object* v_x_1005_){
_start:
{
uint8_t v___x_1006_; 
v___x_1006_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg(v_a_1004_, v_x_1005_);
return v___x_1006_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1007_, lean_object* v_a_1008_, lean_object* v_x_1009_){
_start:
{
uint8_t v_res_1010_; lean_object* v_r_1011_; 
v_res_1010_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0(v_00_u03b2_1007_, v_a_1008_, v_x_1009_);
lean_dec(v_x_1009_);
lean_dec(v_a_1008_);
v_r_1011_ = lean_box(v_res_1010_);
return v_r_1011_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1(lean_object* v_00_u03b2_1012_, lean_object* v_data_1013_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1___redArg(v_data_1013_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2(lean_object* v_00_u03b2_1015_, lean_object* v_a_1016_, lean_object* v_b_1017_, lean_object* v_x_1018_){
_start:
{
lean_object* v___x_1019_; 
v___x_1019_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2___redArg(v_a_1016_, v_b_1017_, v_x_1018_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1020_, lean_object* v_i_1021_, lean_object* v_source_1022_, lean_object* v_target_1023_){
_start:
{
lean_object* v___x_1024_; 
v___x_1024_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2___redArg(v_i_1021_, v_source_1022_, v_target_1023_);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1025_, lean_object* v_x_1026_, lean_object* v_x_1027_){
_start:
{
lean_object* v___x_1028_; 
v___x_1028_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4___redArg(v_x_1026_, v_x_1027_);
return v___x_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectDecl(lean_object* v_x_1029_, lean_object* v_a_1030_){
_start:
{
if (lean_ptr_tag(v_x_1029_) == 0)
{
lean_object* v_xs_1031_; lean_object* v_body_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; 
v_xs_1031_ = lean_ctor_get(v_x_1029_, 1);
lean_inc_ref(v_xs_1031_);
v_body_1032_ = lean_ctor_get(v_x_1029_, 3);
lean_inc(v_body_1032_);
lean_dec_ref_known(v_x_1029_, 5);
v___x_1033_ = l_Lean_IR_CollectMaps_collectFnBody(v_body_1032_, v_a_1030_);
v___x_1034_ = l_Lean_IR_CollectMaps_collectParams(v_xs_1031_, v___x_1033_);
lean_dec_ref(v_xs_1031_);
return v___x_1034_;
}
else
{
lean_dec_ref(v_x_1029_);
return v_a_1030_;
}
}
}
static lean_object* _init_l_Lean_IR_mkVarJPMaps___closed__0(void){
_start:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; 
v___x_1035_ = lean_box(0);
v___x_1036_ = lean_unsigned_to_nat(16u);
v___x_1037_ = lean_mk_array(v___x_1036_, v___x_1035_);
return v___x_1037_;
}
}
static lean_object* _init_l_Lean_IR_mkVarJPMaps___closed__1(void){
_start:
{
lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; 
v___x_1038_ = lean_obj_once(&l_Lean_IR_mkVarJPMaps___closed__0, &l_Lean_IR_mkVarJPMaps___closed__0_once, _init_l_Lean_IR_mkVarJPMaps___closed__0);
v___x_1039_ = lean_unsigned_to_nat(0u);
v___x_1040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1040_, 0, v___x_1039_);
lean_ctor_set(v___x_1040_, 1, v___x_1038_);
return v___x_1040_;
}
}
static lean_object* _init_l_Lean_IR_mkVarJPMaps___closed__2(void){
_start:
{
lean_object* v___x_1041_; lean_object* v___x_1042_; 
v___x_1041_ = lean_obj_once(&l_Lean_IR_mkVarJPMaps___closed__1, &l_Lean_IR_mkVarJPMaps___closed__1_once, _init_l_Lean_IR_mkVarJPMaps___closed__1);
v___x_1042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1041_);
lean_ctor_set(v___x_1042_, 1, v___x_1041_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkVarJPMaps(lean_object* v_d_1043_){
_start:
{
lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1044_ = lean_obj_once(&l_Lean_IR_mkVarJPMaps___closed__2, &l_Lean_IR_mkVarJPMaps___closed__2_once, _init_l_Lean_IR_mkVarJPMaps___closed__2);
v___x_1045_ = l_Lean_IR_CollectMaps_collectDecl(v_d_1043_, v___x_1044_);
return v___x_1045_;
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
