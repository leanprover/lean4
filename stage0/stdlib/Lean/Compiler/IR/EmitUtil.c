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
case 2:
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
default: LEAN_UNREACHABLE();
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
case 2:
{
v_t_395_ = v_r_398_;
goto _start;
}
default: LEAN_UNREACHABLE();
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
lean_object* v_head_547_; lean_object* v_tail_548_; lean_object* v___x_549_; lean_object* v_snd_550_; lean_object* v___y_552_; lean_object* v_f_570_; 
v_head_547_ = lean_ctor_get(v_as_542_, 0);
lean_inc_n(v_head_547_, 2);
v_tail_548_ = lean_ctor_get(v_as_542_, 1);
lean_inc(v_tail_548_);
lean_dec_ref_known(v_as_542_, 2);
v___x_549_ = l_Lean_IR_CollectUsedDecls_collectDecl(v_head_547_, v___y_543_, v___y_544_);
v_snd_550_ = lean_ctor_get(v___x_549_, 1);
lean_inc(v_snd_550_);
lean_dec_ref(v___x_549_);
v_f_570_ = lean_ctor_get(v_head_547_, 0);
lean_inc(v_f_570_);
lean_dec(v_head_547_);
v___y_552_ = v_f_570_;
goto v___jp_551_;
v___jp_551_:
{
lean_object* v_set_553_; lean_object* v_order_554_; uint8_t v___x_555_; 
v_set_553_ = lean_ctor_get(v_snd_550_, 0);
v_order_554_ = lean_ctor_get(v_snd_550_, 1);
v___x_555_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__0___redArg(v___y_552_, v_set_553_);
if (v___x_555_ == 0)
{
lean_object* v___x_557_; uint8_t v_isShared_558_; uint8_t v_isSharedCheck_566_; 
lean_inc_ref(v_order_554_);
lean_inc(v_set_553_);
v_isSharedCheck_566_ = !lean_is_exclusive(v_snd_550_);
if (v_isSharedCheck_566_ == 0)
{
lean_object* v_unused_567_; lean_object* v_unused_568_; 
v_unused_567_ = lean_ctor_get(v_snd_550_, 1);
lean_dec(v_unused_567_);
v_unused_568_ = lean_ctor_get(v_snd_550_, 0);
lean_dec(v_unused_568_);
v___x_557_ = v_snd_550_;
v_isShared_558_ = v_isSharedCheck_566_;
goto v_resetjp_556_;
}
else
{
lean_dec(v_snd_550_);
v___x_557_ = lean_box(0);
v_isShared_558_ = v_isSharedCheck_566_;
goto v_resetjp_556_;
}
v_resetjp_556_:
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_563_; 
v___x_559_ = lean_box(0);
lean_inc(v___y_552_);
v___x_560_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_CollectUsedDecls_collectFnBody_spec__1___redArg(v___y_552_, v___x_559_, v_set_553_);
v___x_561_ = lean_array_push(v_order_554_, v___y_552_);
if (v_isShared_558_ == 0)
{
lean_ctor_set(v___x_557_, 1, v___x_561_);
lean_ctor_set(v___x_557_, 0, v___x_560_);
v___x_563_ = v___x_557_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_565_; 
v_reuseFailAlloc_565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_565_, 0, v___x_560_);
lean_ctor_set(v_reuseFailAlloc_565_, 1, v___x_561_);
v___x_563_ = v_reuseFailAlloc_565_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
v_as_542_ = v_tail_548_;
v___y_544_ = v___x_563_;
goto _start;
}
}
}
else
{
lean_dec(v___y_552_);
v_as_542_ = v_tail_548_;
v___y_544_ = v_snd_550_;
goto _start;
}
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
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0___boxed(lean_object* v_as_571_, lean_object* v___y_572_, lean_object* v___y_573_){
_start:
{
lean_object* v_res_574_; 
v_res_574_ = l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0(v_as_571_, v___y_572_, v___y_573_);
lean_dec_ref(v___y_572_);
return v_res_574_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDeclLoop(lean_object* v_decls_575_, lean_object* v_a_576_, lean_object* v_a_577_){
_start:
{
lean_object* v___x_578_; 
v___x_578_ = l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0(v_decls_575_, v_a_576_, v_a_577_);
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectUsedDecls_collectDeclLoop___boxed(lean_object* v_decls_579_, lean_object* v_a_580_, lean_object* v_a_581_){
_start:
{
lean_object* v_res_582_; 
v_res_582_ = l_Lean_IR_CollectUsedDecls_collectDeclLoop(v_decls_579_, v_a_580_, v_a_581_);
lean_dec_ref(v_a_580_);
return v_res_582_;
}
}
static lean_object* _init_l_Lean_IR_collectUsedDecls___closed__1(void){
_start:
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; 
v___x_585_ = ((lean_object*)(l_Lean_IR_collectUsedDecls___closed__0));
v___x_586_ = l_Lean_NameSet_empty;
v___x_587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_587_, 0, v___x_586_);
lean_ctor_set(v___x_587_, 1, v___x_585_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_collectUsedDecls(lean_object* v_env_588_, lean_object* v_decls_589_){
_start:
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v_snd_592_; lean_object* v_order_593_; 
v___x_590_ = lean_obj_once(&l_Lean_IR_collectUsedDecls___closed__1, &l_Lean_IR_collectUsedDecls___closed__1_once, _init_l_Lean_IR_collectUsedDecls___closed__1);
v___x_591_ = l_List_forM___at___00Lean_IR_CollectUsedDecls_collectDeclLoop_spec__0(v_decls_589_, v_env_588_, v___x_590_);
v_snd_592_ = lean_ctor_get(v___x_591_, 1);
lean_inc(v_snd_592_);
lean_dec_ref(v___x_591_);
v_order_593_ = lean_ctor_get(v_snd_592_, 1);
lean_inc_ref(v_order_593_);
lean_dec(v_snd_592_);
return v_order_593_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_collectUsedDecls___boxed(lean_object* v_env_594_, lean_object* v_decls_595_){
_start:
{
lean_object* v_res_596_; 
v_res_596_ = l_Lean_IR_collectUsedDecls(v_env_594_, v_decls_595_);
lean_dec_ref(v_env_594_);
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectVar(lean_object* v_x_599_, lean_object* v_t_600_, lean_object* v_x_601_){
_start:
{
lean_object* v_fst_602_; lean_object* v_snd_603_; lean_object* v___x_605_; uint8_t v_isShared_606_; uint8_t v_isSharedCheck_613_; 
v_fst_602_ = lean_ctor_get(v_x_601_, 0);
v_snd_603_ = lean_ctor_get(v_x_601_, 1);
v_isSharedCheck_613_ = !lean_is_exclusive(v_x_601_);
if (v_isSharedCheck_613_ == 0)
{
v___x_605_ = v_x_601_;
v_isShared_606_ = v_isSharedCheck_613_;
goto v_resetjp_604_;
}
else
{
lean_inc(v_snd_603_);
lean_inc(v_fst_602_);
lean_dec(v_x_601_);
v___x_605_ = lean_box(0);
v_isShared_606_ = v_isSharedCheck_613_;
goto v_resetjp_604_;
}
v_resetjp_604_:
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_611_; 
v___x_607_ = ((lean_object*)(l_Lean_IR_CollectMaps_collectVar___closed__0));
v___x_608_ = ((lean_object*)(l_Lean_IR_CollectMaps_collectVar___closed__1));
v___x_609_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_607_, v___x_608_, v_fst_602_, v_x_599_, v_t_600_);
if (v_isShared_606_ == 0)
{
lean_ctor_set(v___x_605_, 0, v___x_609_);
v___x_611_ = v___x_605_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v___x_609_);
lean_ctor_set(v_reuseFailAlloc_612_, 1, v_snd_603_);
v___x_611_ = v_reuseFailAlloc_612_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
return v___x_611_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_614_, lean_object* v_x_615_){
_start:
{
if (!lean_is_scalar(v_x_615_))
{
lean_object* v_key_616_; lean_object* v_value_617_; lean_object* v_tail_618_; lean_object* v___x_620_; uint8_t v_isShared_621_; uint8_t v_isSharedCheck_641_; 
v_key_616_ = lean_ctor_get(v_x_615_, 0);
v_value_617_ = lean_ctor_get(v_x_615_, 1);
v_tail_618_ = lean_ctor_get(v_x_615_, 2);
v_isSharedCheck_641_ = !lean_is_exclusive(v_x_615_);
if (v_isSharedCheck_641_ == 0)
{
v___x_620_ = v_x_615_;
v_isShared_621_ = v_isSharedCheck_641_;
goto v_resetjp_619_;
}
else
{
lean_inc(v_tail_618_);
lean_inc(v_value_617_);
lean_inc(v_key_616_);
lean_dec(v_x_615_);
v___x_620_ = lean_box(0);
v_isShared_621_ = v_isSharedCheck_641_;
goto v_resetjp_619_;
}
v_resetjp_619_:
{
lean_object* v___x_622_; uint64_t v___x_623_; uint64_t v___x_624_; uint64_t v___x_625_; uint64_t v_fold_626_; uint64_t v___x_627_; uint64_t v___x_628_; uint64_t v___x_629_; size_t v___x_630_; size_t v___x_631_; size_t v___x_632_; size_t v___x_633_; size_t v___x_634_; lean_object* v___x_635_; lean_object* v___x_637_; 
v___x_622_ = lean_array_get_size(v_x_614_);
v___x_623_ = l_Lean_IR_instHashableVarId_hash(v_key_616_);
v___x_624_ = 32ULL;
v___x_625_ = lean_uint64_shift_right(v___x_623_, v___x_624_);
v_fold_626_ = lean_uint64_xor(v___x_623_, v___x_625_);
v___x_627_ = 16ULL;
v___x_628_ = lean_uint64_shift_right(v_fold_626_, v___x_627_);
v___x_629_ = lean_uint64_xor(v_fold_626_, v___x_628_);
v___x_630_ = lean_uint64_to_usize(v___x_629_);
v___x_631_ = lean_usize_of_nat(v___x_622_);
v___x_632_ = ((size_t)1ULL);
v___x_633_ = lean_usize_sub(v___x_631_, v___x_632_);
v___x_634_ = lean_usize_land(v___x_630_, v___x_633_);
v___x_635_ = lean_array_uget_borrowed(v_x_614_, v___x_634_);
lean_inc(v___x_635_);
if (v_isShared_621_ == 0)
{
lean_ctor_set(v___x_620_, 2, v___x_635_);
v___x_637_ = v___x_620_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v_key_616_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v_value_617_);
lean_ctor_set(v_reuseFailAlloc_640_, 2, v___x_635_);
v___x_637_ = v_reuseFailAlloc_640_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
lean_object* v___x_638_; 
v___x_638_ = lean_array_uset(v_x_614_, v___x_634_, v___x_637_);
v_x_614_ = v___x_638_;
v_x_615_ = v_tail_618_;
goto _start;
}
}
}
else
{
return v_x_614_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2___redArg(lean_object* v_i_642_, lean_object* v_source_643_, lean_object* v_target_644_){
_start:
{
lean_object* v___x_645_; uint8_t v___x_646_; 
v___x_645_ = lean_array_get_size(v_source_643_);
v___x_646_ = lean_nat_dec_lt(v_i_642_, v___x_645_);
if (v___x_646_ == 0)
{
lean_dec_ref(v_source_643_);
lean_dec(v_i_642_);
return v_target_644_;
}
else
{
lean_object* v_xs_647_; lean_object* v_es_648_; lean_object* v___x_649_; lean_object* v_source_650_; lean_object* v_target_651_; lean_object* v___x_652_; lean_object* v___x_653_; 
v_xs_647_ = lean_ensure_exclusive_array(v_source_643_);
v_es_648_ = lean_array_fget_borrowed(v_xs_647_, v_i_642_);
v___x_649_ = lean_box(0);
v_source_650_ = lean_array_fset_exclusive_no_dec(v_xs_647_, v_i_642_, v___x_649_);
v_target_651_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4___redArg(v_target_644_, v_es_648_);
v___x_652_ = lean_unsigned_to_nat(1u);
v___x_653_ = lean_nat_add(v_i_642_, v___x_652_);
lean_dec(v_i_642_);
v_i_642_ = v___x_653_;
v_source_643_ = v_source_650_;
v_target_644_ = v_target_651_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1___redArg(lean_object* v_data_655_){
_start:
{
lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v_nbuckets_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; 
v___x_656_ = lean_array_get_size(v_data_655_);
v___x_657_ = lean_unsigned_to_nat(2u);
v_nbuckets_658_ = lean_nat_mul(v___x_656_, v___x_657_);
v___x_659_ = lean_unsigned_to_nat(0u);
v___x_660_ = lean_box(0);
v___x_661_ = lean_mk_array(v_nbuckets_658_, v___x_660_);
v___x_662_ = lean_array_propagate_mark(v_data_655_, v___x_661_);
v___x_663_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2___redArg(v___x_659_, v_data_655_, v___x_662_);
return v___x_663_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg(lean_object* v_a_664_, lean_object* v_x_665_){
_start:
{
if (!lean_is_scalar(v_x_665_))
{
lean_object* v_key_667_; lean_object* v_tail_668_; uint8_t v___x_669_; 
v_key_667_ = lean_ctor_get(v_x_665_, 0);
v_tail_668_ = lean_ctor_get(v_x_665_, 2);
v___x_669_ = l_Lean_IR_instBEqVarId_beq(v_key_667_, v_a_664_);
if (v___x_669_ == 0)
{
v_x_665_ = v_tail_668_;
goto _start;
}
else
{
return v___x_669_;
}
}
else
{
uint8_t v___x_666_; 
v___x_666_ = 0;
return v___x_666_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg___boxed(lean_object* v_a_671_, lean_object* v_x_672_){
_start:
{
uint8_t v_res_673_; lean_object* v_r_674_; 
v_res_673_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg(v_a_671_, v_x_672_);
lean_dec(v_x_672_);
lean_dec(v_a_671_);
v_r_674_ = lean_box(v_res_673_);
return v_r_674_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2___redArg(lean_object* v_a_675_, lean_object* v_b_676_, lean_object* v_x_677_){
_start:
{
if (!lean_is_scalar(v_x_677_))
{
lean_object* v_key_678_; lean_object* v_value_679_; lean_object* v_tail_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_692_; 
v_key_678_ = lean_ctor_get(v_x_677_, 0);
v_value_679_ = lean_ctor_get(v_x_677_, 1);
v_tail_680_ = lean_ctor_get(v_x_677_, 2);
v_isSharedCheck_692_ = !lean_is_exclusive(v_x_677_);
if (v_isSharedCheck_692_ == 0)
{
v___x_682_ = v_x_677_;
v_isShared_683_ = v_isSharedCheck_692_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_tail_680_);
lean_inc(v_value_679_);
lean_inc(v_key_678_);
lean_dec(v_x_677_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_692_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
uint8_t v___x_684_; 
v___x_684_ = l_Lean_IR_instBEqVarId_beq(v_key_678_, v_a_675_);
if (v___x_684_ == 0)
{
lean_object* v___x_685_; lean_object* v___x_687_; 
v___x_685_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2___redArg(v_a_675_, v_b_676_, v_tail_680_);
if (v_isShared_683_ == 0)
{
lean_ctor_set(v___x_682_, 2, v___x_685_);
v___x_687_ = v___x_682_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_688_; 
v_reuseFailAlloc_688_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_688_, 0, v_key_678_);
lean_ctor_set(v_reuseFailAlloc_688_, 1, v_value_679_);
lean_ctor_set(v_reuseFailAlloc_688_, 2, v___x_685_);
v___x_687_ = v_reuseFailAlloc_688_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
return v___x_687_;
}
}
else
{
lean_object* v___x_690_; 
lean_dec(v_value_679_);
lean_dec(v_key_678_);
if (v_isShared_683_ == 0)
{
lean_ctor_set(v___x_682_, 1, v_b_676_);
lean_ctor_set(v___x_682_, 0, v_a_675_);
v___x_690_ = v___x_682_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v_a_675_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v_b_676_);
lean_ctor_set(v_reuseFailAlloc_691_, 2, v_tail_680_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
}
else
{
lean_dec(v_b_676_);
lean_dec(v_a_675_);
return v_x_677_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0___redArg(lean_object* v_m_693_, lean_object* v_a_694_, lean_object* v_b_695_){
_start:
{
lean_object* v_size_696_; lean_object* v_buckets_697_; lean_object* v___x_699_; uint8_t v_isShared_700_; uint8_t v_isSharedCheck_740_; 
v_size_696_ = lean_ctor_get(v_m_693_, 0);
v_buckets_697_ = lean_ctor_get(v_m_693_, 1);
v_isSharedCheck_740_ = !lean_is_exclusive(v_m_693_);
if (v_isSharedCheck_740_ == 0)
{
v___x_699_ = v_m_693_;
v_isShared_700_ = v_isSharedCheck_740_;
goto v_resetjp_698_;
}
else
{
lean_inc(v_buckets_697_);
lean_inc(v_size_696_);
lean_dec(v_m_693_);
v___x_699_ = lean_box(0);
v_isShared_700_ = v_isSharedCheck_740_;
goto v_resetjp_698_;
}
v_resetjp_698_:
{
lean_object* v___x_701_; uint64_t v___x_702_; uint64_t v___x_703_; uint64_t v___x_704_; uint64_t v_fold_705_; uint64_t v___x_706_; uint64_t v___x_707_; uint64_t v___x_708_; size_t v___x_709_; size_t v___x_710_; size_t v___x_711_; size_t v___x_712_; size_t v___x_713_; lean_object* v_bkt_714_; uint8_t v___x_715_; 
v___x_701_ = lean_array_get_size(v_buckets_697_);
v___x_702_ = l_Lean_IR_instHashableVarId_hash(v_a_694_);
v___x_703_ = 32ULL;
v___x_704_ = lean_uint64_shift_right(v___x_702_, v___x_703_);
v_fold_705_ = lean_uint64_xor(v___x_702_, v___x_704_);
v___x_706_ = 16ULL;
v___x_707_ = lean_uint64_shift_right(v_fold_705_, v___x_706_);
v___x_708_ = lean_uint64_xor(v_fold_705_, v___x_707_);
v___x_709_ = lean_uint64_to_usize(v___x_708_);
v___x_710_ = lean_usize_of_nat(v___x_701_);
v___x_711_ = ((size_t)1ULL);
v___x_712_ = lean_usize_sub(v___x_710_, v___x_711_);
v___x_713_ = lean_usize_land(v___x_709_, v___x_712_);
v_bkt_714_ = lean_array_uget_borrowed(v_buckets_697_, v___x_713_);
v___x_715_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg(v_a_694_, v_bkt_714_);
if (v___x_715_ == 0)
{
lean_object* v___x_716_; lean_object* v_size_x27_717_; lean_object* v___x_718_; lean_object* v_buckets_x27_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; uint8_t v___x_725_; 
v___x_716_ = lean_unsigned_to_nat(1u);
v_size_x27_717_ = lean_nat_add(v_size_696_, v___x_716_);
lean_dec(v_size_696_);
lean_inc(v_bkt_714_);
v___x_718_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_718_, 0, v_a_694_);
lean_ctor_set(v___x_718_, 1, v_b_695_);
lean_ctor_set(v___x_718_, 2, v_bkt_714_);
v_buckets_x27_719_ = lean_array_uset(v_buckets_697_, v___x_713_, v___x_718_);
v___x_720_ = lean_unsigned_to_nat(4u);
v___x_721_ = lean_nat_mul(v_size_x27_717_, v___x_720_);
v___x_722_ = lean_unsigned_to_nat(3u);
v___x_723_ = lean_nat_div(v___x_721_, v___x_722_);
lean_dec(v___x_721_);
v___x_724_ = lean_array_get_size(v_buckets_x27_719_);
v___x_725_ = lean_nat_dec_le(v___x_723_, v___x_724_);
lean_dec(v___x_723_);
if (v___x_725_ == 0)
{
lean_object* v_val_726_; lean_object* v___x_728_; 
v_val_726_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1___redArg(v_buckets_x27_719_);
if (v_isShared_700_ == 0)
{
lean_ctor_set(v___x_699_, 1, v_val_726_);
lean_ctor_set(v___x_699_, 0, v_size_x27_717_);
v___x_728_ = v___x_699_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v_size_x27_717_);
lean_ctor_set(v_reuseFailAlloc_729_, 1, v_val_726_);
v___x_728_ = v_reuseFailAlloc_729_;
goto v_reusejp_727_;
}
v_reusejp_727_:
{
return v___x_728_;
}
}
else
{
lean_object* v___x_731_; 
if (v_isShared_700_ == 0)
{
lean_ctor_set(v___x_699_, 1, v_buckets_x27_719_);
lean_ctor_set(v___x_699_, 0, v_size_x27_717_);
v___x_731_ = v___x_699_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v_size_x27_717_);
lean_ctor_set(v_reuseFailAlloc_732_, 1, v_buckets_x27_719_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
}
else
{
lean_object* v___x_733_; lean_object* v_buckets_x27_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_738_; 
lean_inc(v_bkt_714_);
v___x_733_ = lean_box(0);
v_buckets_x27_734_ = lean_array_uset(v_buckets_697_, v___x_713_, v___x_733_);
v___x_735_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2___redArg(v_a_694_, v_b_695_, v_bkt_714_);
v___x_736_ = lean_array_uset(v_buckets_x27_734_, v___x_713_, v___x_735_);
if (v_isShared_700_ == 0)
{
lean_ctor_set(v___x_699_, 1, v___x_736_);
v___x_738_ = v___x_699_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v_size_696_);
lean_ctor_set(v_reuseFailAlloc_739_, 1, v___x_736_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
return v___x_738_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1(lean_object* v_as_741_, size_t v_i_742_, size_t v_stop_743_, lean_object* v_b_744_){
_start:
{
uint8_t v___x_745_; 
v___x_745_ = lean_usize_dec_eq(v_i_742_, v_stop_743_);
if (v___x_745_ == 0)
{
lean_object* v_fst_746_; lean_object* v_snd_747_; lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_761_; 
v_fst_746_ = lean_ctor_get(v_b_744_, 0);
v_snd_747_ = lean_ctor_get(v_b_744_, 1);
v_isSharedCheck_761_ = !lean_is_exclusive(v_b_744_);
if (v_isSharedCheck_761_ == 0)
{
v___x_749_ = v_b_744_;
v_isShared_750_ = v_isSharedCheck_761_;
goto v_resetjp_748_;
}
else
{
lean_inc(v_snd_747_);
lean_inc(v_fst_746_);
lean_dec(v_b_744_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_761_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
lean_object* v___x_751_; lean_object* v_x_752_; lean_object* v_ty_753_; lean_object* v___x_754_; lean_object* v___x_756_; 
v___x_751_ = lean_array_uget_borrowed(v_as_741_, v_i_742_);
v_x_752_ = lean_ctor_get(v___x_751_, 0);
v_ty_753_ = lean_ctor_get(v___x_751_, 1);
lean_inc(v_ty_753_);
lean_inc(v_x_752_);
v___x_754_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0___redArg(v_fst_746_, v_x_752_, v_ty_753_);
if (v_isShared_750_ == 0)
{
lean_ctor_set(v___x_749_, 0, v___x_754_);
v___x_756_ = v___x_749_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v___x_754_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v_snd_747_);
v___x_756_ = v_reuseFailAlloc_760_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
size_t v___x_757_; size_t v___x_758_; 
v___x_757_ = ((size_t)1ULL);
v___x_758_ = lean_usize_add(v_i_742_, v___x_757_);
v_i_742_ = v___x_758_;
v_b_744_ = v___x_756_;
goto _start;
}
}
}
else
{
return v_b_744_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1___boxed(lean_object* v_as_762_, lean_object* v_i_763_, lean_object* v_stop_764_, lean_object* v_b_765_){
_start:
{
size_t v_i_boxed_766_; size_t v_stop_boxed_767_; lean_object* v_res_768_; 
v_i_boxed_766_ = lean_unbox_usize(v_i_763_);
lean_dec(v_i_763_);
v_stop_boxed_767_ = lean_unbox_usize(v_stop_764_);
lean_dec(v_stop_764_);
v_res_768_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1(v_as_762_, v_i_boxed_766_, v_stop_boxed_767_, v_b_765_);
lean_dec_ref(v_as_762_);
return v_res_768_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectParams(lean_object* v_ps_769_, lean_object* v_s_770_){
_start:
{
lean_object* v___x_771_; lean_object* v___x_772_; uint8_t v___x_773_; 
v___x_771_ = lean_unsigned_to_nat(0u);
v___x_772_ = lean_array_get_size(v_ps_769_);
v___x_773_ = lean_nat_dec_lt(v___x_771_, v___x_772_);
if (v___x_773_ == 0)
{
return v_s_770_;
}
else
{
size_t v___x_774_; size_t v___x_775_; lean_object* v___x_776_; 
v___x_774_ = ((size_t)0ULL);
v___x_775_ = lean_usize_of_nat(v___x_772_);
v___x_776_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectParams_spec__1(v_ps_769_, v___x_774_, v___x_775_, v_s_770_);
return v___x_776_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectParams___boxed(lean_object* v_ps_777_, lean_object* v_s_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l_Lean_IR_CollectMaps_collectParams(v_ps_777_, v_s_778_);
lean_dec_ref(v_ps_777_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0(lean_object* v_00_u03b2_780_, lean_object* v_m_781_, lean_object* v_a_782_, lean_object* v_b_783_){
_start:
{
lean_object* v___x_784_; 
v___x_784_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0___redArg(v_m_781_, v_a_782_, v_b_783_);
return v___x_784_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0(lean_object* v_00_u03b2_785_, lean_object* v_a_786_, lean_object* v_x_787_){
_start:
{
uint8_t v___x_788_; 
v___x_788_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___redArg(v_a_786_, v_x_787_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0___boxed(lean_object* v_00_u03b2_789_, lean_object* v_a_790_, lean_object* v_x_791_){
_start:
{
uint8_t v_res_792_; lean_object* v_r_793_; 
v_res_792_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__0(v_00_u03b2_789_, v_a_790_, v_x_791_);
lean_dec(v_x_791_);
lean_dec(v_a_790_);
v_r_793_ = lean_box(v_res_792_);
return v_r_793_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1(lean_object* v_00_u03b2_794_, lean_object* v_data_795_){
_start:
{
lean_object* v___x_796_; 
v___x_796_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1___redArg(v_data_795_);
return v___x_796_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2(lean_object* v_00_u03b2_797_, lean_object* v_a_798_, lean_object* v_b_799_, lean_object* v_x_800_){
_start:
{
lean_object* v___x_801_; 
v___x_801_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__2___redArg(v_a_798_, v_b_799_, v_x_800_);
return v___x_801_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_802_, lean_object* v_i_803_, lean_object* v_source_804_, lean_object* v_target_805_){
_start:
{
lean_object* v___x_806_; 
v___x_806_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2___redArg(v_i_803_, v_source_804_, v_target_805_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_807_, lean_object* v_x_808_, lean_object* v_x_809_){
_start:
{
lean_object* v___x_810_; 
v___x_810_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0_spec__1_spec__2_spec__4___redArg(v_x_808_, v_x_809_);
return v___x_810_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectJP(lean_object* v_j_813_, lean_object* v_xs_814_, lean_object* v_x_815_){
_start:
{
lean_object* v_fst_816_; lean_object* v_snd_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_827_; 
v_fst_816_ = lean_ctor_get(v_x_815_, 0);
v_snd_817_ = lean_ctor_get(v_x_815_, 1);
v_isSharedCheck_827_ = !lean_is_exclusive(v_x_815_);
if (v_isSharedCheck_827_ == 0)
{
v___x_819_ = v_x_815_;
v_isShared_820_ = v_isSharedCheck_827_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_snd_817_);
lean_inc(v_fst_816_);
lean_dec(v_x_815_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_827_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_825_; 
v___x_821_ = ((lean_object*)(l_Lean_IR_CollectMaps_collectJP___closed__0));
v___x_822_ = ((lean_object*)(l_Lean_IR_CollectMaps_collectJP___closed__1));
v___x_823_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_821_, v___x_822_, v_snd_817_, v_j_813_, v_xs_814_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 1, v___x_823_);
v___x_825_ = v___x_819_;
goto v_reusejp_824_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v_fst_816_);
lean_ctor_set(v_reuseFailAlloc_826_, 1, v___x_823_);
v___x_825_ = v_reuseFailAlloc_826_;
goto v_reusejp_824_;
}
v_reusejp_824_:
{
return v___x_825_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg(lean_object* v_a_828_, lean_object* v_x_829_){
_start:
{
if (!lean_is_scalar(v_x_829_))
{
lean_object* v_key_831_; lean_object* v_tail_832_; uint8_t v___x_833_; 
v_key_831_ = lean_ctor_get(v_x_829_, 0);
v_tail_832_ = lean_ctor_get(v_x_829_, 2);
v___x_833_ = l_Lean_IR_instBEqJoinPointId_beq(v_key_831_, v_a_828_);
if (v___x_833_ == 0)
{
v_x_829_ = v_tail_832_;
goto _start;
}
else
{
return v___x_833_;
}
}
else
{
uint8_t v___x_830_; 
v___x_830_ = 0;
return v___x_830_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg___boxed(lean_object* v_a_835_, lean_object* v_x_836_){
_start:
{
uint8_t v_res_837_; lean_object* v_r_838_; 
v_res_837_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg(v_a_835_, v_x_836_);
lean_dec(v_x_836_);
lean_dec(v_a_835_);
v_r_838_ = lean_box(v_res_837_);
return v_r_838_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_839_, lean_object* v_x_840_){
_start:
{
if (!lean_is_scalar(v_x_840_))
{
lean_object* v_key_841_; lean_object* v_value_842_; lean_object* v_tail_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_866_; 
v_key_841_ = lean_ctor_get(v_x_840_, 0);
v_value_842_ = lean_ctor_get(v_x_840_, 1);
v_tail_843_ = lean_ctor_get(v_x_840_, 2);
v_isSharedCheck_866_ = !lean_is_exclusive(v_x_840_);
if (v_isSharedCheck_866_ == 0)
{
v___x_845_ = v_x_840_;
v_isShared_846_ = v_isSharedCheck_866_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_tail_843_);
lean_inc(v_value_842_);
lean_inc(v_key_841_);
lean_dec(v_x_840_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_866_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v___x_847_; uint64_t v___x_848_; uint64_t v___x_849_; uint64_t v___x_850_; uint64_t v_fold_851_; uint64_t v___x_852_; uint64_t v___x_853_; uint64_t v___x_854_; size_t v___x_855_; size_t v___x_856_; size_t v___x_857_; size_t v___x_858_; size_t v___x_859_; lean_object* v___x_860_; lean_object* v___x_862_; 
v___x_847_ = lean_array_get_size(v_x_839_);
v___x_848_ = l_Lean_IR_instHashableJoinPointId_hash(v_key_841_);
v___x_849_ = 32ULL;
v___x_850_ = lean_uint64_shift_right(v___x_848_, v___x_849_);
v_fold_851_ = lean_uint64_xor(v___x_848_, v___x_850_);
v___x_852_ = 16ULL;
v___x_853_ = lean_uint64_shift_right(v_fold_851_, v___x_852_);
v___x_854_ = lean_uint64_xor(v_fold_851_, v___x_853_);
v___x_855_ = lean_uint64_to_usize(v___x_854_);
v___x_856_ = lean_usize_of_nat(v___x_847_);
v___x_857_ = ((size_t)1ULL);
v___x_858_ = lean_usize_sub(v___x_856_, v___x_857_);
v___x_859_ = lean_usize_land(v___x_855_, v___x_858_);
v___x_860_ = lean_array_uget_borrowed(v_x_839_, v___x_859_);
lean_inc(v___x_860_);
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 2, v___x_860_);
v___x_862_ = v___x_845_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v_key_841_);
lean_ctor_set(v_reuseFailAlloc_865_, 1, v_value_842_);
lean_ctor_set(v_reuseFailAlloc_865_, 2, v___x_860_);
v___x_862_ = v_reuseFailAlloc_865_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
lean_object* v___x_863_; 
v___x_863_ = lean_array_uset(v_x_839_, v___x_859_, v___x_862_);
v_x_839_ = v___x_863_;
v_x_840_ = v_tail_843_;
goto _start;
}
}
}
else
{
return v_x_839_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2___redArg(lean_object* v_i_867_, lean_object* v_source_868_, lean_object* v_target_869_){
_start:
{
lean_object* v___x_870_; uint8_t v___x_871_; 
v___x_870_ = lean_array_get_size(v_source_868_);
v___x_871_ = lean_nat_dec_lt(v_i_867_, v___x_870_);
if (v___x_871_ == 0)
{
lean_dec_ref(v_source_868_);
lean_dec(v_i_867_);
return v_target_869_;
}
else
{
lean_object* v_xs_872_; lean_object* v_es_873_; lean_object* v___x_874_; lean_object* v_source_875_; lean_object* v_target_876_; lean_object* v___x_877_; lean_object* v___x_878_; 
v_xs_872_ = lean_ensure_exclusive_array(v_source_868_);
v_es_873_ = lean_array_fget_borrowed(v_xs_872_, v_i_867_);
v___x_874_ = lean_box(0);
v_source_875_ = lean_array_fset_exclusive_no_dec(v_xs_872_, v_i_867_, v___x_874_);
v_target_876_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4___redArg(v_target_869_, v_es_873_);
v___x_877_ = lean_unsigned_to_nat(1u);
v___x_878_ = lean_nat_add(v_i_867_, v___x_877_);
lean_dec(v_i_867_);
v_i_867_ = v___x_878_;
v_source_868_ = v_source_875_;
v_target_869_ = v_target_876_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1___redArg(lean_object* v_data_880_){
_start:
{
lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v_nbuckets_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
v___x_881_ = lean_array_get_size(v_data_880_);
v___x_882_ = lean_unsigned_to_nat(2u);
v_nbuckets_883_ = lean_nat_mul(v___x_881_, v___x_882_);
v___x_884_ = lean_unsigned_to_nat(0u);
v___x_885_ = lean_box(0);
v___x_886_ = lean_mk_array(v_nbuckets_883_, v___x_885_);
v___x_887_ = lean_array_propagate_mark(v_data_880_, v___x_886_);
v___x_888_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2___redArg(v___x_884_, v_data_880_, v___x_887_);
return v___x_888_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2___redArg(lean_object* v_a_889_, lean_object* v_b_890_, lean_object* v_x_891_){
_start:
{
if (!lean_is_scalar(v_x_891_))
{
lean_object* v_key_892_; lean_object* v_value_893_; lean_object* v_tail_894_; lean_object* v___x_896_; uint8_t v_isShared_897_; uint8_t v_isSharedCheck_906_; 
v_key_892_ = lean_ctor_get(v_x_891_, 0);
v_value_893_ = lean_ctor_get(v_x_891_, 1);
v_tail_894_ = lean_ctor_get(v_x_891_, 2);
v_isSharedCheck_906_ = !lean_is_exclusive(v_x_891_);
if (v_isSharedCheck_906_ == 0)
{
v___x_896_ = v_x_891_;
v_isShared_897_ = v_isSharedCheck_906_;
goto v_resetjp_895_;
}
else
{
lean_inc(v_tail_894_);
lean_inc(v_value_893_);
lean_inc(v_key_892_);
lean_dec(v_x_891_);
v___x_896_ = lean_box(0);
v_isShared_897_ = v_isSharedCheck_906_;
goto v_resetjp_895_;
}
v_resetjp_895_:
{
uint8_t v___x_898_; 
v___x_898_ = l_Lean_IR_instBEqJoinPointId_beq(v_key_892_, v_a_889_);
if (v___x_898_ == 0)
{
lean_object* v___x_899_; lean_object* v___x_901_; 
v___x_899_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2___redArg(v_a_889_, v_b_890_, v_tail_894_);
if (v_isShared_897_ == 0)
{
lean_ctor_set(v___x_896_, 2, v___x_899_);
v___x_901_ = v___x_896_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v_key_892_);
lean_ctor_set(v_reuseFailAlloc_902_, 1, v_value_893_);
lean_ctor_set(v_reuseFailAlloc_902_, 2, v___x_899_);
v___x_901_ = v_reuseFailAlloc_902_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
return v___x_901_;
}
}
else
{
lean_object* v___x_904_; 
lean_dec(v_value_893_);
lean_dec(v_key_892_);
if (v_isShared_897_ == 0)
{
lean_ctor_set(v___x_896_, 1, v_b_890_);
lean_ctor_set(v___x_896_, 0, v_a_889_);
v___x_904_ = v___x_896_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v_a_889_);
lean_ctor_set(v_reuseFailAlloc_905_, 1, v_b_890_);
lean_ctor_set(v_reuseFailAlloc_905_, 2, v_tail_894_);
v___x_904_ = v_reuseFailAlloc_905_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
return v___x_904_;
}
}
}
}
else
{
lean_dec(v_b_890_);
lean_dec(v_a_889_);
return v_x_891_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0___redArg(lean_object* v_m_907_, lean_object* v_a_908_, lean_object* v_b_909_){
_start:
{
lean_object* v_size_910_; lean_object* v_buckets_911_; lean_object* v___x_913_; uint8_t v_isShared_914_; uint8_t v_isSharedCheck_954_; 
v_size_910_ = lean_ctor_get(v_m_907_, 0);
v_buckets_911_ = lean_ctor_get(v_m_907_, 1);
v_isSharedCheck_954_ = !lean_is_exclusive(v_m_907_);
if (v_isSharedCheck_954_ == 0)
{
v___x_913_ = v_m_907_;
v_isShared_914_ = v_isSharedCheck_954_;
goto v_resetjp_912_;
}
else
{
lean_inc(v_buckets_911_);
lean_inc(v_size_910_);
lean_dec(v_m_907_);
v___x_913_ = lean_box(0);
v_isShared_914_ = v_isSharedCheck_954_;
goto v_resetjp_912_;
}
v_resetjp_912_:
{
lean_object* v___x_915_; uint64_t v___x_916_; uint64_t v___x_917_; uint64_t v___x_918_; uint64_t v_fold_919_; uint64_t v___x_920_; uint64_t v___x_921_; uint64_t v___x_922_; size_t v___x_923_; size_t v___x_924_; size_t v___x_925_; size_t v___x_926_; size_t v___x_927_; lean_object* v_bkt_928_; uint8_t v___x_929_; 
v___x_915_ = lean_array_get_size(v_buckets_911_);
v___x_916_ = l_Lean_IR_instHashableJoinPointId_hash(v_a_908_);
v___x_917_ = 32ULL;
v___x_918_ = lean_uint64_shift_right(v___x_916_, v___x_917_);
v_fold_919_ = lean_uint64_xor(v___x_916_, v___x_918_);
v___x_920_ = 16ULL;
v___x_921_ = lean_uint64_shift_right(v_fold_919_, v___x_920_);
v___x_922_ = lean_uint64_xor(v_fold_919_, v___x_921_);
v___x_923_ = lean_uint64_to_usize(v___x_922_);
v___x_924_ = lean_usize_of_nat(v___x_915_);
v___x_925_ = ((size_t)1ULL);
v___x_926_ = lean_usize_sub(v___x_924_, v___x_925_);
v___x_927_ = lean_usize_land(v___x_923_, v___x_926_);
v_bkt_928_ = lean_array_uget_borrowed(v_buckets_911_, v___x_927_);
v___x_929_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg(v_a_908_, v_bkt_928_);
if (v___x_929_ == 0)
{
lean_object* v___x_930_; lean_object* v_size_x27_931_; lean_object* v___x_932_; lean_object* v_buckets_x27_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; uint8_t v___x_939_; 
v___x_930_ = lean_unsigned_to_nat(1u);
v_size_x27_931_ = lean_nat_add(v_size_910_, v___x_930_);
lean_dec(v_size_910_);
lean_inc(v_bkt_928_);
v___x_932_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_932_, 0, v_a_908_);
lean_ctor_set(v___x_932_, 1, v_b_909_);
lean_ctor_set(v___x_932_, 2, v_bkt_928_);
v_buckets_x27_933_ = lean_array_uset(v_buckets_911_, v___x_927_, v___x_932_);
v___x_934_ = lean_unsigned_to_nat(4u);
v___x_935_ = lean_nat_mul(v_size_x27_931_, v___x_934_);
v___x_936_ = lean_unsigned_to_nat(3u);
v___x_937_ = lean_nat_div(v___x_935_, v___x_936_);
lean_dec(v___x_935_);
v___x_938_ = lean_array_get_size(v_buckets_x27_933_);
v___x_939_ = lean_nat_dec_le(v___x_937_, v___x_938_);
lean_dec(v___x_937_);
if (v___x_939_ == 0)
{
lean_object* v_val_940_; lean_object* v___x_942_; 
v_val_940_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1___redArg(v_buckets_x27_933_);
if (v_isShared_914_ == 0)
{
lean_ctor_set(v___x_913_, 1, v_val_940_);
lean_ctor_set(v___x_913_, 0, v_size_x27_931_);
v___x_942_ = v___x_913_;
goto v_reusejp_941_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v_size_x27_931_);
lean_ctor_set(v_reuseFailAlloc_943_, 1, v_val_940_);
v___x_942_ = v_reuseFailAlloc_943_;
goto v_reusejp_941_;
}
v_reusejp_941_:
{
return v___x_942_;
}
}
else
{
lean_object* v___x_945_; 
if (v_isShared_914_ == 0)
{
lean_ctor_set(v___x_913_, 1, v_buckets_x27_933_);
lean_ctor_set(v___x_913_, 0, v_size_x27_931_);
v___x_945_ = v___x_913_;
goto v_reusejp_944_;
}
else
{
lean_object* v_reuseFailAlloc_946_; 
v_reuseFailAlloc_946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_946_, 0, v_size_x27_931_);
lean_ctor_set(v_reuseFailAlloc_946_, 1, v_buckets_x27_933_);
v___x_945_ = v_reuseFailAlloc_946_;
goto v_reusejp_944_;
}
v_reusejp_944_:
{
return v___x_945_;
}
}
}
else
{
lean_object* v___x_947_; lean_object* v_buckets_x27_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_952_; 
lean_inc(v_bkt_928_);
v___x_947_ = lean_box(0);
v_buckets_x27_948_ = lean_array_uset(v_buckets_911_, v___x_927_, v___x_947_);
v___x_949_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2___redArg(v_a_908_, v_b_909_, v_bkt_928_);
v___x_950_ = lean_array_uset(v_buckets_x27_948_, v___x_927_, v___x_949_);
if (v_isShared_914_ == 0)
{
lean_ctor_set(v___x_913_, 1, v___x_950_);
v___x_952_ = v___x_913_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v_size_910_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v___x_950_);
v___x_952_ = v_reuseFailAlloc_953_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
return v___x_952_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectFnBody(lean_object* v_x_955_, lean_object* v_a_956_){
_start:
{
switch(lean_obj_tag(v_x_955_))
{
case 0:
{
lean_object* v_x_957_; lean_object* v_ty_958_; lean_object* v_b_959_; lean_object* v___x_960_; lean_object* v_fst_961_; lean_object* v_snd_962_; lean_object* v___x_964_; uint8_t v_isShared_965_; uint8_t v_isSharedCheck_970_; 
v_x_957_ = lean_ctor_get(v_x_955_, 0);
lean_inc(v_x_957_);
v_ty_958_ = lean_ctor_get(v_x_955_, 1);
lean_inc(v_ty_958_);
v_b_959_ = lean_ctor_get(v_x_955_, 3);
lean_inc(v_b_959_);
lean_dec_ref_known(v_x_955_, 4);
v___x_960_ = l_Lean_IR_CollectMaps_collectFnBody(v_b_959_, v_a_956_);
v_fst_961_ = lean_ctor_get(v___x_960_, 0);
v_snd_962_ = lean_ctor_get(v___x_960_, 1);
v_isSharedCheck_970_ = !lean_is_exclusive(v___x_960_);
if (v_isSharedCheck_970_ == 0)
{
v___x_964_ = v___x_960_;
v_isShared_965_ = v_isSharedCheck_970_;
goto v_resetjp_963_;
}
else
{
lean_inc(v_snd_962_);
lean_inc(v_fst_961_);
lean_dec(v___x_960_);
v___x_964_ = lean_box(0);
v_isShared_965_ = v_isSharedCheck_970_;
goto v_resetjp_963_;
}
v_resetjp_963_:
{
lean_object* v___x_966_; lean_object* v___x_968_; 
v___x_966_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectParams_spec__0___redArg(v_fst_961_, v_x_957_, v_ty_958_);
if (v_isShared_965_ == 0)
{
lean_ctor_set(v___x_964_, 0, v___x_966_);
v___x_968_ = v___x_964_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v___x_966_);
lean_ctor_set(v_reuseFailAlloc_969_, 1, v_snd_962_);
v___x_968_ = v_reuseFailAlloc_969_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
return v___x_968_;
}
}
}
case 1:
{
lean_object* v_j_971_; lean_object* v_xs_972_; lean_object* v_v_973_; lean_object* v_b_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v_fst_978_; lean_object* v_snd_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_987_; 
v_j_971_ = lean_ctor_get(v_x_955_, 0);
lean_inc(v_j_971_);
v_xs_972_ = lean_ctor_get(v_x_955_, 1);
lean_inc_ref(v_xs_972_);
v_v_973_ = lean_ctor_get(v_x_955_, 2);
lean_inc(v_v_973_);
v_b_974_ = lean_ctor_get(v_x_955_, 3);
lean_inc(v_b_974_);
lean_dec_ref_known(v_x_955_, 4);
v___x_975_ = l_Lean_IR_CollectMaps_collectFnBody(v_b_974_, v_a_956_);
v___x_976_ = l_Lean_IR_CollectMaps_collectFnBody(v_v_973_, v___x_975_);
v___x_977_ = l_Lean_IR_CollectMaps_collectParams(v_xs_972_, v___x_976_);
v_fst_978_ = lean_ctor_get(v___x_977_, 0);
v_snd_979_ = lean_ctor_get(v___x_977_, 1);
v_isSharedCheck_987_ = !lean_is_exclusive(v___x_977_);
if (v_isSharedCheck_987_ == 0)
{
v___x_981_ = v___x_977_;
v_isShared_982_ = v_isSharedCheck_987_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_snd_979_);
lean_inc(v_fst_978_);
lean_dec(v___x_977_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_987_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_983_; lean_object* v___x_985_; 
v___x_983_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0___redArg(v_snd_979_, v_j_971_, v_xs_972_);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 1, v___x_983_);
v___x_985_ = v___x_981_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v_fst_978_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v___x_983_);
v___x_985_ = v_reuseFailAlloc_986_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
return v___x_985_;
}
}
}
case 9:
{
lean_object* v_cs_988_; lean_object* v___x_989_; lean_object* v___x_990_; uint8_t v___x_991_; 
v_cs_988_ = lean_ctor_get(v_x_955_, 3);
lean_inc_ref(v_cs_988_);
lean_dec_ref_known(v_x_955_, 4);
v___x_989_ = lean_unsigned_to_nat(0u);
v___x_990_ = lean_array_get_size(v_cs_988_);
v___x_991_ = lean_nat_dec_lt(v___x_989_, v___x_990_);
if (v___x_991_ == 0)
{
lean_dec_ref(v_cs_988_);
return v_a_956_;
}
else
{
size_t v___x_992_; size_t v___x_993_; lean_object* v___x_994_; 
v___x_992_ = ((size_t)0ULL);
v___x_993_ = lean_usize_of_nat(v___x_990_);
v___x_994_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1(v_cs_988_, v___x_992_, v___x_993_, v_a_956_);
lean_dec_ref(v_cs_988_);
return v___x_994_;
}
}
default: 
{
uint8_t v___x_995_; 
v___x_995_ = l_Lean_IR_FnBody_isTerminal(v_x_955_);
if (v___x_995_ == 0)
{
lean_object* v___x_996_; 
v___x_996_ = l_Lean_IR_FnBody_body(v_x_955_);
lean_dec(v_x_955_);
v_x_955_ = v___x_996_;
goto _start;
}
else
{
lean_dec(v_x_955_);
return v_a_956_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1(lean_object* v_as_998_, size_t v_i_999_, size_t v_stop_1000_, lean_object* v_b_1001_){
_start:
{
uint8_t v___x_1002_; 
v___x_1002_ = lean_usize_dec_eq(v_i_999_, v_stop_1000_);
if (v___x_1002_ == 0)
{
lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; size_t v___x_1006_; size_t v___x_1007_; 
v___x_1003_ = lean_array_uget_borrowed(v_as_998_, v_i_999_);
v___x_1004_ = l_Lean_IR_Alt_body(v___x_1003_);
v___x_1005_ = l_Lean_IR_CollectMaps_collectFnBody(v___x_1004_, v_b_1001_);
v___x_1006_ = ((size_t)1ULL);
v___x_1007_ = lean_usize_add(v_i_999_, v___x_1006_);
v_i_999_ = v___x_1007_;
v_b_1001_ = v___x_1005_;
goto _start;
}
else
{
return v_b_1001_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1___boxed(lean_object* v_as_1009_, lean_object* v_i_1010_, lean_object* v_stop_1011_, lean_object* v_b_1012_){
_start:
{
size_t v_i_boxed_1013_; size_t v_stop_boxed_1014_; lean_object* v_res_1015_; 
v_i_boxed_1013_ = lean_unbox_usize(v_i_1010_);
lean_dec(v_i_1010_);
v_stop_boxed_1014_ = lean_unbox_usize(v_stop_1011_);
lean_dec(v_stop_1011_);
v_res_1015_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_CollectMaps_collectFnBody_spec__1(v_as_1009_, v_i_boxed_1013_, v_stop_boxed_1014_, v_b_1012_);
lean_dec_ref(v_as_1009_);
return v_res_1015_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0(lean_object* v_00_u03b2_1016_, lean_object* v_m_1017_, lean_object* v_a_1018_, lean_object* v_b_1019_){
_start:
{
lean_object* v___x_1020_; 
v___x_1020_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0___redArg(v_m_1017_, v_a_1018_, v_b_1019_);
return v___x_1020_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0(lean_object* v_00_u03b2_1021_, lean_object* v_a_1022_, lean_object* v_x_1023_){
_start:
{
uint8_t v___x_1024_; 
v___x_1024_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___redArg(v_a_1022_, v_x_1023_);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1025_, lean_object* v_a_1026_, lean_object* v_x_1027_){
_start:
{
uint8_t v_res_1028_; lean_object* v_r_1029_; 
v_res_1028_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__0(v_00_u03b2_1025_, v_a_1026_, v_x_1027_);
lean_dec(v_x_1027_);
lean_dec(v_a_1026_);
v_r_1029_ = lean_box(v_res_1028_);
return v_r_1029_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1(lean_object* v_00_u03b2_1030_, lean_object* v_data_1031_){
_start:
{
lean_object* v___x_1032_; 
v___x_1032_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1___redArg(v_data_1031_);
return v___x_1032_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2(lean_object* v_00_u03b2_1033_, lean_object* v_a_1034_, lean_object* v_b_1035_, lean_object* v_x_1036_){
_start:
{
lean_object* v___x_1037_; 
v___x_1037_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__2___redArg(v_a_1034_, v_b_1035_, v_x_1036_);
return v___x_1037_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1038_, lean_object* v_i_1039_, lean_object* v_source_1040_, lean_object* v_target_1041_){
_start:
{
lean_object* v___x_1042_; 
v___x_1042_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2___redArg(v_i_1039_, v_source_1040_, v_target_1041_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1043_, lean_object* v_x_1044_, lean_object* v_x_1045_){
_start:
{
lean_object* v___x_1046_; 
v___x_1046_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_IR_CollectMaps_collectFnBody_spec__0_spec__1_spec__2_spec__4___redArg(v_x_1044_, v_x_1045_);
return v___x_1046_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CollectMaps_collectDecl(lean_object* v_x_1047_, lean_object* v_a_1048_){
_start:
{
if (lean_ptr_tag(v_x_1047_) == 0)
{
lean_object* v_xs_1049_; lean_object* v_body_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; 
v_xs_1049_ = lean_ctor_get(v_x_1047_, 1);
lean_inc_ref(v_xs_1049_);
v_body_1050_ = lean_ctor_get(v_x_1047_, 3);
lean_inc(v_body_1050_);
lean_dec_ref_known(v_x_1047_, 5);
v___x_1051_ = l_Lean_IR_CollectMaps_collectFnBody(v_body_1050_, v_a_1048_);
v___x_1052_ = l_Lean_IR_CollectMaps_collectParams(v_xs_1049_, v___x_1051_);
lean_dec_ref(v_xs_1049_);
return v___x_1052_;
}
else
{
lean_dec_ref(v_x_1047_);
return v_a_1048_;
}
}
}
static lean_object* _init_l_Lean_IR_mkVarJPMaps___closed__0(void){
_start:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; 
v___x_1053_ = lean_box(0);
v___x_1054_ = lean_unsigned_to_nat(16u);
v___x_1055_ = lean_mk_array(v___x_1054_, v___x_1053_);
return v___x_1055_;
}
}
static lean_object* _init_l_Lean_IR_mkVarJPMaps___closed__1(void){
_start:
{
lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1056_ = lean_obj_once(&l_Lean_IR_mkVarJPMaps___closed__0, &l_Lean_IR_mkVarJPMaps___closed__0_once, _init_l_Lean_IR_mkVarJPMaps___closed__0);
v___x_1057_ = lean_unsigned_to_nat(0u);
v___x_1058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1057_);
lean_ctor_set(v___x_1058_, 1, v___x_1056_);
return v___x_1058_;
}
}
static lean_object* _init_l_Lean_IR_mkVarJPMaps___closed__2(void){
_start:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1059_ = lean_obj_once(&l_Lean_IR_mkVarJPMaps___closed__1, &l_Lean_IR_mkVarJPMaps___closed__1_once, _init_l_Lean_IR_mkVarJPMaps___closed__1);
v___x_1060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1060_, 0, v___x_1059_);
lean_ctor_set(v___x_1060_, 1, v___x_1059_);
return v___x_1060_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkVarJPMaps(lean_object* v_d_1061_){
_start:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1062_ = lean_obj_once(&l_Lean_IR_mkVarJPMaps___closed__2, &l_Lean_IR_mkVarJPMaps___closed__2_once, _init_l_Lean_IR_mkVarJPMaps___closed__2);
v___x_1063_ = l_Lean_IR_CollectMaps_collectDecl(v_d_1061_, v___x_1062_);
return v___x_1063_;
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
