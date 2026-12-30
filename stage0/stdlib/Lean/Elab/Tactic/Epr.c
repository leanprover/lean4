// Lean compiler output
// Module: Lean.Elab.Tactic.Epr
// Imports: import Lean.Meta.Tactic.Epr import Init.Tactics import Lean.Elab.Tactic.BVDecide import Lean.Meta.Tactic.BVDecide.Attr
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_ensureBvDecide(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_TacticContext_new(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_epr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withMainContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_create_tempfile();
lean_object* lean_io_remove_file(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "epr"};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(67, 110, 239, 224, 62, 183, 238, 229)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__4_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__5_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__1_value),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__4_value),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(133, 58, 227, 168, 195, 28, 19, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Epr"};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__5_value),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(56, 126, 167, 84, 133, 50, 202, 232)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(177, 188, 79, 67, 253, 148, 110, 113)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__8_value),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 143, 112, 94, 33, 219, 195, 129)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__9_value),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(14, 239, 39, 174, 244, 67, 99, 222)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__10_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__10_value),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(115, 14, 144, 211, 5, 13, 149, 86)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__11_value),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 82, 157, 222, 94, 251, 177, 54)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__12 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__12_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "evalEpr"};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__13 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__13_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__12_value),((lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__13_value),LEAN_SCALAR_PTR_LITERAL(96, 197, 70, 117, 239, 71, 47, 171)}};
static const lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__14 = (const lean_object*)&l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__14_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___boxed(lean_object*);
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_3_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
lean_ctor_set(v___x_3_, 1, v___x_1_);
return v___x_3_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg(){
_start:
{
lean_object* v___x_5_; uint8_t v_tag_6_; 
v___x_5_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg___closed__0);
v_tag_6_ = 1;
struct lean_results_1 _res = {v___x_5_, v_tag_6_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg___boxed(lean_object* v___y_7_){
_start:
{
lean_object* v_res_8_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg();
v_res_8_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_8_, 0, _res.v0);
}
return v_res_8_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0(lean_object* v_00_u03b1_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___boxed(lean_object* v_00_u03b1_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_res_31_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0(v_00_u03b1_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_);
v_res_31_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_31_, 0, _res.v0);
}
lean_dec(v___y_29_);
lean_dec_ref(v___y_28_);
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
return v_res_31_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg___lam__0(lean_object* v_snd_32_, lean_object* v_ref_33_, lean_object* v_a_x3f_34_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = lean_io_remove_file(v_snd_32_);
if (lean_ptr_tag(v___x_36_) == 0)
{
lean_object* v_a_37_; uint8_t v_tag_38_; 
lean_dec(v_ref_33_);
v_a_37_ = lean_ctor_get(v___x_36_, 0);
lean_inc(v_a_37_);
lean_dec_ref_known(v___x_36_, 1);
v_tag_38_ = 0;
struct lean_results_1 _res = {v_a_37_, v_tag_38_};
return _res;
}
else
{
lean_object* v_a_39_; lean_object* v___x_41_; uint8_t v_isShared_42_; uint8_t v_isSharedCheck_50_; 
v_a_39_ = lean_ctor_get(v___x_36_, 0);
v_isSharedCheck_50_ = !lean_is_exclusive(v___x_36_);
if (v_isSharedCheck_50_ == 0)
{
v___x_41_ = v___x_36_;
v_isShared_42_ = v_isSharedCheck_50_;
goto v_resetjp_40_;
}
else
{
lean_inc(v_a_39_);
lean_dec(v___x_36_);
v___x_41_ = lean_box(0);
v_isShared_42_ = v_isSharedCheck_50_;
goto v_resetjp_40_;
}
v_resetjp_40_:
{
lean_object* v___x_43_; lean_object* v___x_45_; 
v___x_43_ = lean_io_error_to_string(v_a_39_);
if (v_isShared_42_ == 0)
{
lean_ctor_set_tag(v___x_41_, 3);
lean_ctor_set(v___x_41_, 0, v___x_43_);
v___x_45_ = v___x_41_;
goto v_reusejp_44_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v___x_43_);
v___x_45_ = v_reuseFailAlloc_49_;
goto v_reusejp_44_;
}
v_reusejp_44_:
{
lean_object* v___x_46_; lean_object* v___x_47_; uint8_t v_tag_48_; 
v___x_46_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_46_, 0, v___x_45_);
v___x_47_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_47_, 0, v_ref_33_);
lean_ctor_set(v___x_47_, 1, v___x_46_);
v_tag_48_ = 1;
struct lean_results_1 _res = {v___x_47_, v_tag_48_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg___lam__0___boxed(lean_object* v_snd_51_, lean_object* v_ref_52_, lean_object* v_a_x3f_53_, lean_object* v___y_54_){
_start:
{
lean_object* v_res_55_; 
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg___lam__0(v_snd_51_, v_ref_52_, v_a_x3f_53_);
v_res_55_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_55_, 0, _res.v0);
}
lean_dec(v_a_x3f_53_);
lean_dec_ref(v_snd_51_);
return v_res_55_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg(lean_object* v_f_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_){
_start:
{
lean_object* v_ref_66_; lean_object* v___x_67_; 
v_ref_66_ = lean_ctor_get(v___y_63_, 2);
v___x_67_ = lean_io_create_tempfile();
if (lean_ptr_tag(v___x_67_) == 0)
{
lean_object* v_a_68_; lean_object* v_fst_69_; lean_object* v_snd_70_; lean_object* v_r_71_; 
v_a_68_ = lean_ctor_get(v___x_67_, 0);
lean_inc(v_a_68_);
lean_dec_ref_known(v___x_67_, 1);
v_fst_69_ = lean_ctor_get(v_a_68_, 0);
lean_inc(v_fst_69_);
v_snd_70_ = lean_ctor_get(v_a_68_, 1);
lean_inc_n(v_snd_70_, 2);
lean_dec(v_a_68_);
lean_inc(v___y_64_);
lean_inc_ref(v___y_63_);
lean_inc(v___y_62_);
lean_inc_ref(v___y_61_);
lean_inc(v___y_60_);
lean_inc_ref(v___y_59_);
lean_inc(v___y_58_);
lean_inc_ref(v___y_57_);
v_r_71_ = lean_apply_11(v_f_56_, v_fst_69_, v_snd_70_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, lean_box(0));
if (lean_ptr_tag(v_r_71_) == 0)
{
lean_object* v_a_72_; lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_83_; 
v_a_72_ = lean_ctor_get(v_r_71_, 0);
v_isSharedCheck_83_ = !lean_is_exclusive(v_r_71_);
if (v_isSharedCheck_83_ == 0)
{
v___x_74_ = v_r_71_;
v_isShared_75_ = v_isSharedCheck_83_;
goto v_resetjp_73_;
}
else
{
lean_inc(v_a_72_);
lean_dec(v_r_71_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_83_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
lean_object* v___x_77_; 
lean_inc(v_a_72_);
if (v_isShared_75_ == 0)
{
lean_ctor_set_tag(v___x_74_, 1);
v___x_77_ = v___x_74_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_82_; 
v_reuseFailAlloc_82_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_82_, 0, v_a_72_);
v___x_77_ = v_reuseFailAlloc_82_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
lean_object* v___y_78_; uint8_t v___y_79_; 
lean_inc(v_ref_66_);
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg___lam__0(v_snd_70_, v_ref_66_, v___x_77_);
v___y_78_ = _res.v0;
v___y_79_ = _res.v1;
}
lean_dec_ref(v___x_77_);
lean_dec(v_snd_70_);
if (v___y_79_ == 0)
{
uint8_t v_tag_80_; 
lean_dec(v___y_78_);
v_tag_80_ = 0;
struct lean_results_1 _res = {v_a_72_, v_tag_80_};
return _res;
}
else
{
uint8_t v_tag_81_; 
lean_dec(v_a_72_);
v_tag_81_ = 1;
struct lean_results_1 _res = {v___y_78_, v_tag_81_};
return _res;
}
}
}
}
else
{
lean_object* v_a_84_; lean_object* v___x_85_; lean_object* v___y_86_; uint8_t v___y_87_; 
v_a_84_ = lean_ctor_get(v_r_71_, 0);
lean_inc(v_a_84_);
lean_dec_ref_known(v_r_71_, 1);
v___x_85_ = lean_box(0);
lean_inc(v_ref_66_);
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg___lam__0(v_snd_70_, v_ref_66_, v___x_85_);
v___y_86_ = _res.v0;
v___y_87_ = _res.v1;
}
lean_dec(v_snd_70_);
if (v___y_87_ == 0)
{
uint8_t v_tag_88_; 
lean_dec(v___y_86_);
v_tag_88_ = 1;
struct lean_results_1 _res = {v_a_84_, v_tag_88_};
return _res;
}
else
{
uint8_t v_tag_89_; 
lean_dec(v_a_84_);
v_tag_89_ = 1;
struct lean_results_1 _res = {v___y_86_, v_tag_89_};
return _res;
}
}
}
else
{
lean_object* v_a_90_; lean_object* v___x_92_; uint8_t v_isShared_93_; uint8_t v_isSharedCheck_101_; 
lean_dec_ref(v_f_56_);
v_a_90_ = lean_ctor_get(v___x_67_, 0);
v_isSharedCheck_101_ = !lean_is_exclusive(v___x_67_);
if (v_isSharedCheck_101_ == 0)
{
v___x_92_ = v___x_67_;
v_isShared_93_ = v_isSharedCheck_101_;
goto v_resetjp_91_;
}
else
{
lean_inc(v_a_90_);
lean_dec(v___x_67_);
v___x_92_ = lean_box(0);
v_isShared_93_ = v_isSharedCheck_101_;
goto v_resetjp_91_;
}
v_resetjp_91_:
{
lean_object* v___x_94_; lean_object* v___x_96_; 
v___x_94_ = lean_io_error_to_string(v_a_90_);
if (v_isShared_93_ == 0)
{
lean_ctor_set_tag(v___x_92_, 3);
lean_ctor_set(v___x_92_, 0, v___x_94_);
v___x_96_ = v___x_92_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v___x_94_);
v___x_96_ = v_reuseFailAlloc_100_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v_tag_99_; 
v___x_97_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_97_, 0, v___x_96_);
lean_inc(v_ref_66_);
v___x_98_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_98_, 0, v_ref_66_);
lean_ctor_set(v___x_98_, 1, v___x_97_);
v_tag_99_ = 1;
struct lean_results_1 _res = {v___x_98_, v_tag_99_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg___boxed(lean_object* v_f_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_){
_start:
{
lean_object* v_res_112_; 
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg(v_f_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_);
v_res_112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_112_, 0, _res.v0);
}
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
lean_dec(v___y_108_);
lean_dec_ref(v___y_107_);
lean_dec(v___y_106_);
lean_dec_ref(v___y_105_);
lean_dec(v___y_104_);
lean_dec_ref(v___y_103_);
return v_res_112_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1(lean_object* v_00_u03b1_113_, lean_object* v_f_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_){
_start:
{
return l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg(v_f_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_, v___y_121_, v___y_122_);
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___boxed(lean_object* v_00_u03b1_126_, lean_object* v_f_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_){
_start:
{
lean_object* v_res_137_; 
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1(v_00_u03b1_126_, v_f_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_);
v_res_137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_137_, 0, _res.v0);
}
lean_dec(v___y_135_);
lean_dec_ref(v___y_134_);
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
return v_res_137_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__0(lean_object* v_a_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_){
_start:
{
lean_object* v___y_148_; uint8_t v___y_149_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_140_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
v___y_148_ = _res.v0;
v___y_149_ = _res.v1;
}
if (v___y_149_ == 0)
{
lean_object* v___y_150_; uint8_t v___y_151_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_epr(v___y_148_, v_a_138_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
v___y_150_ = _res.v0;
v___y_151_ = _res.v1;
}
if (v___y_151_ == 0)
{
lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___y_154_; uint8_t v___y_155_; 
lean_dec(v___y_150_);
v___x_152_ = lean_box(0);
v___x_153_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_152_, v___y_140_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
v___y_154_ = _res.v0;
v___y_155_ = _res.v1;
}
if (v___y_155_ == 0)
{
uint8_t v_tag_156_; 
lean_dec(v___y_154_);
v_tag_156_ = 0;
struct lean_results_1 _res = {v___x_153_, v_tag_156_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_154_, v___y_155_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_150_, v___y_151_};
return _res;
}
}
else
{
uint8_t v_tag_157_; 
lean_dec_ref(v_a_138_);
v_tag_157_ = 1;
struct lean_results_1 _res = {v___y_148_, v_tag_157_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__0___boxed(lean_object* v_a_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_){
_start:
{
lean_object* v_res_168_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__0(v_a_158_, v___y_159_, v___y_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_);
v_res_168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_168_, 0, _res.v0);
}
lean_dec(v___y_166_);
lean_dec_ref(v___y_165_);
lean_dec(v___y_164_);
lean_dec_ref(v___y_163_);
lean_dec(v___y_162_);
lean_dec_ref(v___y_161_);
lean_dec(v___y_160_);
lean_dec_ref(v___y_159_);
return v_res_168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1(lean_object* v_a_173_, lean_object* v_x_174_, lean_object* v_lratFile_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_){
_start:
{
lean_object* v___x_185_; lean_object* v___y_186_; uint8_t v___y_187_; 
v___x_185_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_TacticContext_new(v_lratFile_175_, v_a_173_, v___x_185_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_);
v___y_186_ = _res.v0;
v___y_187_ = _res.v1;
}
if (v___y_187_ == 0)
{
lean_object* v___f_188_; 
v___f_188_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__0___boxed), 10, 1);
lean_closure_set(v___f_188_, 0, v___y_186_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_188_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_);
}
else
{
uint8_t v_tag_191_; 
v_tag_191_ = 1;
struct lean_results_1 _res = {v___y_186_, v_tag_191_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1___boxed(lean_object* v_a_192_, lean_object* v_x_193_, lean_object* v_lratFile_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_){
_start:
{
lean_object* v_res_204_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1(v_a_192_, v_x_193_, v_lratFile_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_, v___y_202_);
v_res_204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_204_, 0, _res.v0);
}
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
lean_dec(v___y_200_);
lean_dec_ref(v___y_199_);
lean_dec(v___y_198_);
lean_dec_ref(v___y_197_);
lean_dec(v___y_196_);
lean_dec_ref(v___y_195_);
lean_dec(v_x_193_);
return v_res_204_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr(lean_object* v_x_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_){
_start:
{
lean_object* v___x_230_; uint8_t v___x_231_; 
v___x_230_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__4));
lean_inc(v_x_220_);
v___x_231_ = l_Lean_Syntax_isOfKind(v_x_220_, v___x_230_);
if (v___x_231_ == 0)
{
lean_dec(v_x_220_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg();
}
else
{
lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; uint8_t v___x_237_; 
v___x_234_ = lean_unsigned_to_nat(1u);
v___x_235_ = l_Lean_Syntax_getArg(v_x_220_, v___x_234_);
lean_dec(v_x_220_);
v___x_236_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__6));
lean_inc(v___x_235_);
v___x_237_ = l_Lean_Syntax_isOfKind(v___x_235_, v___x_236_);
if (v___x_237_ == 0)
{
lean_dec(v___x_235_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__0___redArg();
}
else
{
lean_object* v___y_240_; uint8_t v___y_241_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_ensureBvDecide(v_a_227_, v_a_228_);
v___y_240_ = _res.v0;
v___y_241_ = _res.v1;
}
if (v___y_241_ == 0)
{
lean_object* v___x_242_; uint8_t v___x_243_; lean_object* v___x_244_; uint8_t v___x_245_; lean_object* v___x_246_; uint8_t v___x_247_; lean_object* v___x_248_; lean_object* v___y_249_; uint8_t v___y_250_; 
lean_dec(v___y_240_);
v___x_242_ = lean_unsigned_to_nat(10u);
v___x_243_ = 0;
v___x_244_ = lean_unsigned_to_nat(100000u);
v___x_245_ = 0;
v___x_246_ = lean_unsigned_to_nat(1000u);
v___x_247_ = 1;
v___x_248_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v___x_248_, 0, v___x_242_);
lean_ctor_set(v___x_248_, 1, v___x_244_);
lean_ctor_set(v___x_248_, 2, v___x_246_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3, v___x_237_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 1, v___x_237_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 2, v___x_243_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 3, v___x_237_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 4, v___x_237_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 5, v___x_243_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 6, v___x_243_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 7, v___x_243_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 8, v___x_243_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 9, v___x_243_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 10, v___x_245_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 11, v___x_237_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 12, v___x_237_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 13, v___x_247_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 14, v___x_237_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 15, v___x_237_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg(v___x_235_, v___x_248_, v___x_237_, v_a_221_, v_a_227_, v_a_228_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
if (v___y_250_ == 0)
{
lean_object* v___f_251_; 
v___f_251_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___lam__1___boxed), 12, 1);
lean_closure_set(v___f_251_, 0, v___y_249_);
return l_IO_FS_withTempFile___at___00__private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr_spec__1___redArg(v___f_251_, v_a_221_, v_a_222_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_);
}
else
{
uint8_t v_tag_254_; 
v_tag_254_ = 1;
struct lean_results_1 _res = {v___y_249_, v_tag_254_};
return _res;
}
}
else
{
lean_dec(v___x_235_);
struct lean_results_1 _res = {v___y_240_, v___y_241_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___boxed(lean_object* v_x_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_){
_start:
{
lean_object* v_res_265_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr(v_x_255_, v_a_256_, v_a_257_, v_a_258_, v_a_259_, v_a_260_, v_a_261_, v_a_262_, v_a_263_);
v_res_265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_265_, 0, _res.v0);
}
lean_dec(v_a_263_);
lean_dec_ref(v_a_262_);
lean_dec(v_a_261_);
lean_dec_ref(v_a_260_);
lean_dec(v_a_259_);
lean_dec_ref(v_a_258_);
lean_dec(v_a_257_);
lean_dec_ref(v_a_256_);
return v_res_265_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1(){
_start:
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_304_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_305_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___closed__4));
v___x_306_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___closed__14));
v___x_307_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_304_, v___x_305_, v___x_306_, v___x_307_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___boxed(lean_object* v_a_310_){
_start:
{
lean_object* v_res_311_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1();
v_res_311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_311_, 0, _res.v0);
}
return v_res_311_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Epr(uint8_t builtin);
lean_object* runtime_initialize_Init_Tactics(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_BVDecide(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Attr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Epr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Epr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_BVDecide(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr___regBuiltin___private_Lean_Elab_Tactic_Epr_0__Lean_Elab_Tactic_Epr_evalEpr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Epr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Epr(uint8_t builtin);
lean_object* initialize_Init_Tactics(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_BVDecide(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Attr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Epr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Epr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_BVDecide(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Epr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Epr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Epr(builtin);
}
#ifdef __cplusplus
}
#endif
