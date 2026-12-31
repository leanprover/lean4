// Lean compiler output
// Module: Lean.Linter.AmbiguousOpen
// Imports: public import Lean.ResolveName public import Lean.Linter.Init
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
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l_Lean_Environment_isNamespace(lean_object*, lean_object*);
extern lean_object* l_Lean_rootNamespace;
lean_object* l_Lean_Name_replacePrefix(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Linter_logLint___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
uint8_t l_List_elem___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_List_any___redArg(lean_object*, lean_object*);
lean_object* l_List_filterTR_loop___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
lean_object* l_List_eraseDups___redArg(lean_object*, lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_joinSep(lean_object*, lean_object*);
lean_object* l_Lean_Name_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Linter_getLinterOptions___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "ambiguousOpen"};
static const lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(55, 219, 89, 241, 127, 128, 208, 200)}};
static const lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 212, .m_capacity = 212, .m_length = 211, .m_data = "if true, warn when the namespace of an `open` declaration could also refer to a namespace that is silently not opened, e.g. `open B` inside `namespace A` only opens `A.B` even if the namespace `B` exists as well"};
static const lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Linter"};
static const lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(53, 243, 121, 207, 53, 172, 203, 87)}};
static const lean_ctor_object l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(164, 74, 3, 36, 226, 77, 50, 136)}};
static const lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_linter_ambiguousOpen;
LEAN_EXPORT lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_scopeCandidates(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_scopeCandidates___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__0(lean_object*);
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1___closed__0_value)}};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1___closed__1_value;
static const lean_ctor_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1___closed__1_value)}};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1___closed__2 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__2(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__3(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Ambiguous namespace `"};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__0 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__0_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__1;
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "`: this `open` refers to all of "};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__2 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__2_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__3;
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ", while "};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__4 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__4_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__5;
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = " because the `open` occurs inside `namespace "};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__6 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__6_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__7;
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__8 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__8_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__9;
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = " Specify the namespace unambiguously, e.g. `"};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__10 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__10_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__11;
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 108, .m_capacity = 108, .m_length = 107, .m_data = "`. The warning can sometimes also be addressed by moving the `open` outside of the surrounding `namespace`."};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__12 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__12_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__13;
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "`: it is interpreted as "};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__14 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__14_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__15;
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = " because this `open` occurs inside `namespace "};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__16 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__16_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__17;
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "`, while "};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__18 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__18_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__19;
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__20 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__20_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__21;
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = " are silently not opened"};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__22 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__22_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__23;
static const lean_string_object l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = " is silently not opened"};
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__24 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__24_value;
static lean_once_cell_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__25;
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__6(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__6___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__7(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__7___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Linter_checkAmbiguousOpen___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_checkAmbiguousOpen___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___closed__0 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___closed__0_value;
static const lean_closure_object l_Lean_Linter_checkAmbiguousOpen___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___closed__0_value)} };
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___closed__1 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___closed__1_value;
static const lean_closure_object l_Lean_Linter_checkAmbiguousOpen___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___closed__2 = (const lean_object*)&l_Lean_Linter_checkAmbiguousOpen___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
v___x_8_ = lean_alloc_ctor(1, 0, 1);
v___x_9_ = lean_unbox(v_defValue_5_);
lean_ctor_set_uint8(v___x_8_, 0, v___x_9_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v_name_1_);
lean_ctor_set(v___x_10_, 1, v_ref_3_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v_descr_6_);
lean_ctor_set(v___x_10_, 4, v_deprecation_x3f_7_);
v___x_11_ = lean_register_option(v_name_1_, v___x_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_defValue_5_);
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v_name_1_);
lean_ctor_set(v___x_12_, 1, v_defValue_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec(v_name_1_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_40_ = ((lean_object*)(l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_));
v___x_41_ = ((lean_object*)(l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_));
v___x_42_ = ((lean_object*)(l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4__spec__0(v___x_40_, v___x_41_, v___x_42_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4____boxed(lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4_();
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_scopeCandidates(lean_object* v_env_47_, lean_object* v_id_48_, lean_object* v_x_49_){
_start:
{
if (lean_obj_tag(v_x_49_) == 1)
{
lean_object* v_pre_50_; lean_object* v_rest_51_; lean_object* v___x_52_; uint8_t v___x_53_; 
v_pre_50_ = lean_ctor_get(v_x_49_, 0);
lean_inc(v_pre_50_);
lean_inc(v_id_48_);
v_rest_51_ = l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_scopeCandidates(v_env_47_, v_id_48_, v_pre_50_);
v___x_52_ = l_Lean_Name_append(v_x_49_, v_id_48_);
v___x_53_ = l_Lean_Environment_isNamespace(v_env_47_, v___x_52_);
if (v___x_53_ == 0)
{
lean_dec(v___x_52_);
return v_rest_51_;
}
else
{
lean_object* v___x_54_; 
v___x_54_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_54_, 0, v___x_52_);
lean_ctor_set(v___x_54_, 1, v_rest_51_);
return v___x_54_;
}
}
else
{
lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v_id_57_; uint8_t v___x_58_; 
lean_dec(v_x_49_);
v___x_55_ = l_Lean_rootNamespace;
v___x_56_ = lean_box(0);
v_id_57_ = l_Lean_Name_replacePrefix(v_id_48_, v___x_55_, v___x_56_);
v___x_58_ = l_Lean_Environment_isNamespace(v_env_47_, v_id_57_);
if (v___x_58_ == 0)
{
lean_object* v___x_59_; 
lean_dec(v_id_57_);
v___x_59_ = lean_box(0);
return v___x_59_;
}
else
{
lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_60_ = lean_box(0);
v___x_61_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_61_, 0, v_id_57_);
lean_ctor_set(v___x_61_, 1, v___x_60_);
return v___x_61_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_scopeCandidates___boxed(lean_object* v_env_62_, lean_object* v_id_63_, lean_object* v_x_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_scopeCandidates(v_env_62_, v_id_63_, v_x_64_);
lean_dec_ref(v_env_62_);
return v_res_65_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_67_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__0___closed__0));
v___x_68_ = l_Lean_stringToMessageData(v___x_67_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__0(lean_object* v_n_69_){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_70_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__0___closed__1, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__0___closed__1_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__0___closed__1);
v___x_71_ = l_Lean_rootNamespace;
v___x_72_ = l_Lean_Name_append(v___x_71_, v_n_69_);
v___x_73_ = l_Lean_MessageData_ofName(v___x_72_);
v___x_74_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_74_, 0, v___x_70_);
lean_ctor_set(v___x_74_, 1, v___x_73_);
v___x_75_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_75_, 0, v___x_74_);
lean_ctor_set(v___x_75_, 1, v___x_70_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1(lean_object* v_display_81_, lean_object* v_ns_82_){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_83_ = lean_box(0);
v___x_84_ = l_List_mapTR_loop___redArg(v_display_81_, v_ns_82_, v___x_83_);
v___x_85_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__1___closed__2));
v___x_86_ = l_Lean_MessageData_joinSep(v___x_84_, v___x_85_);
return v___x_86_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__2(uint8_t v___x_87_, lean_object* v_x_88_){
_start:
{
if (lean_ptr_tag(v_x_88_) == 0)
{
return v___x_87_;
}
else
{
uint8_t v___x_89_; 
v___x_89_ = 0;
return v___x_89_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__2___boxed(lean_object* v___x_90_, lean_object* v_x_91_){
_start:
{
uint8_t v___x_1238__boxed_92_; uint8_t v_res_93_; lean_object* v_r_94_; 
v___x_1238__boxed_92_ = lean_unbox(v___x_90_);
v_res_93_ = l_Lean_Linter_checkAmbiguousOpen___redArg___lam__2(v___x_1238__boxed_92_, v_x_91_);
lean_dec_ref(v_x_91_);
v_r_94_ = lean_box(v_res_93_);
return v_r_94_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__3(lean_object* v_n_95_, uint8_t v___x_96_, lean_object* v_x_97_){
_start:
{
if (lean_ptr_tag(v_x_97_) == 0)
{
lean_object* v_except_98_; 
v_except_98_ = lean_ctor_get(v_x_97_, 1);
if (lean_obj_tag(v_except_98_) == 0)
{
lean_object* v_ns_99_; uint8_t v___x_100_; 
v_ns_99_ = lean_ctor_get(v_x_97_, 0);
v___x_100_ = lean_name_eq(v_ns_99_, v_n_95_);
return v___x_100_;
}
else
{
return v___x_96_;
}
}
else
{
return v___x_96_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__3___boxed(lean_object* v_n_101_, lean_object* v___x_102_, lean_object* v_x_103_){
_start:
{
uint8_t v___x_1247__boxed_104_; uint8_t v_res_105_; lean_object* v_r_106_; 
v___x_1247__boxed_104_ = lean_unbox(v___x_102_);
v_res_105_ = l_Lean_Linter_checkAmbiguousOpen___redArg___lam__3(v_n_101_, v___x_1247__boxed_104_, v_x_103_);
lean_dec_ref(v_x_103_);
lean_dec(v_n_101_);
v_r_106_ = lean_box(v_res_105_);
return v_r_106_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_checkAmbiguousOpen___redArg___lam__4(lean_object* v___x_107_, lean_object* v_resolved_108_, lean_object* v_currNamespace_109_, uint8_t v___x_110_, lean_object* v_openDecls_111_, uint8_t v___x_112_, lean_object* v_n_113_){
_start:
{
uint8_t v___x_114_; 
lean_inc(v_n_113_);
v___x_114_ = l_List_elem___redArg(v___x_107_, v_n_113_, v_resolved_108_);
if (v___x_114_ == 0)
{
uint8_t v___x_115_; 
v___x_115_ = l_Lean_Name_isPrefixOf(v_n_113_, v_currNamespace_109_);
if (v___x_115_ == 0)
{
lean_object* v___x_116_; lean_object* v___f_117_; uint8_t v___x_118_; 
v___x_116_ = lean_box(v___x_110_);
v___f_117_ = lean_alloc_closure((void*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_117_, 0, v_n_113_);
lean_closure_set(v___f_117_, 1, v___x_116_);
v___x_118_ = l_List_any___redArg(v_openDecls_111_, v___f_117_);
if (v___x_118_ == 0)
{
return v___x_112_;
}
else
{
return v___x_110_;
}
}
else
{
lean_dec(v_n_113_);
lean_dec(v_openDecls_111_);
return v___x_110_;
}
}
else
{
lean_dec(v_n_113_);
lean_dec(v_openDecls_111_);
return v___x_110_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__4___boxed(lean_object* v___x_119_, lean_object* v_resolved_120_, lean_object* v_currNamespace_121_, lean_object* v___x_122_, lean_object* v_openDecls_123_, lean_object* v___x_124_, lean_object* v_n_125_){
_start:
{
uint8_t v___x_1260__boxed_126_; uint8_t v___x_1261__boxed_127_; uint8_t v_res_128_; lean_object* v_r_129_; 
v___x_1260__boxed_126_ = lean_unbox(v___x_122_);
v___x_1261__boxed_127_ = lean_unbox(v___x_124_);
v_res_128_ = l_Lean_Linter_checkAmbiguousOpen___redArg___lam__4(v___x_119_, v_resolved_120_, v_currNamespace_121_, v___x_1260__boxed_126_, v_openDecls_123_, v___x_1261__boxed_127_, v_n_125_);
lean_dec(v_currNamespace_121_);
v_r_129_ = lean_box(v_res_128_);
return v_r_129_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__1(void){
_start:
{
lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_131_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__0));
v___x_132_ = l_Lean_stringToMessageData(v___x_131_);
return v___x_132_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__3(void){
_start:
{
lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_134_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__2));
v___x_135_ = l_Lean_stringToMessageData(v___x_134_);
return v___x_135_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__5(void){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_137_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__4));
v___x_138_ = l_Lean_stringToMessageData(v___x_137_);
return v___x_138_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__7(void){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_140_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__6));
v___x_141_ = l_Lean_stringToMessageData(v___x_140_);
return v___x_141_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__9(void){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_143_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__8));
v___x_144_ = l_Lean_stringToMessageData(v___x_143_);
return v___x_144_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__11(void){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_146_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__10));
v___x_147_ = l_Lean_stringToMessageData(v___x_146_);
return v___x_147_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__13(void){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_149_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__12));
v___x_150_ = l_Lean_stringToMessageData(v___x_149_);
return v___x_150_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__15(void){
_start:
{
lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_152_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__14));
v___x_153_ = l_Lean_stringToMessageData(v___x_152_);
return v___x_153_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__17(void){
_start:
{
lean_object* v___x_155_; lean_object* v___x_156_; 
v___x_155_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__16));
v___x_156_ = l_Lean_stringToMessageData(v___x_155_);
return v___x_156_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__19(void){
_start:
{
lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_158_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__18));
v___x_159_ = l_Lean_stringToMessageData(v___x_158_);
return v___x_159_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__21(void){
_start:
{
lean_object* v___x_161_; lean_object* v___x_162_; 
v___x_161_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__20));
v___x_162_ = l_Lean_stringToMessageData(v___x_161_);
return v___x_162_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__23(void){
_start:
{
lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_164_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__22));
v___x_165_ = l_Lean_stringToMessageData(v___x_164_);
return v___x_165_;
}
}
static lean_object* _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__25(void){
_start:
{
lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_167_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__24));
v___x_168_ = l_Lean_stringToMessageData(v___x_167_);
return v___x_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5(lean_object* v___x_169_, lean_object* v_resolved_170_, lean_object* v_currNamespace_171_, uint8_t v___x_172_, uint8_t v___x_173_, lean_object* v_env_174_, lean_object* v_val_175_, lean_object* v_displayAll_176_, lean_object* v_inst_177_, lean_object* v_inst_178_, lean_object* v_inst_179_, lean_object* v_inst_180_, lean_object* v___x_181_, lean_object* v_nsStx_182_, lean_object* v___x_183_, lean_object* v_display_184_, lean_object* v_toPure_185_, lean_object* v_openDecls_186_){
_start:
{
lean_object* v___y_188_; lean_object* v___y_189_; lean_object* v___y_209_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___f_247_; lean_object* v_candidates_248_; lean_object* v___x_249_; lean_object* v_shadowed_250_; uint8_t v___x_251_; 
v___x_245_ = lean_box(v___x_172_);
v___x_246_ = lean_box(v___x_173_);
lean_inc_n(v_currNamespace_171_, 2);
lean_inc(v_resolved_170_);
v___f_247_ = lean_alloc_closure((void*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__4___boxed), 7, 6);
lean_closure_set(v___f_247_, 0, v___x_169_);
lean_closure_set(v___f_247_, 1, v_resolved_170_);
lean_closure_set(v___f_247_, 2, v_currNamespace_171_);
lean_closure_set(v___f_247_, 3, v___x_245_);
lean_closure_set(v___f_247_, 4, v_openDecls_186_);
lean_closure_set(v___f_247_, 5, v___x_246_);
lean_inc(v_val_175_);
v_candidates_248_ = l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_scopeCandidates(v_env_174_, v_val_175_, v_currNamespace_171_);
v___x_249_ = lean_box(0);
v_shadowed_250_ = l_List_filterTR_loop___redArg(v___f_247_, v_candidates_248_, v___x_249_);
v___x_251_ = l_List_isEmpty___redArg(v_shadowed_250_);
if (v___x_251_ == 0)
{
lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; 
lean_dec(v_toPure_185_);
v___x_252_ = l_List_lengthTR___redArg(v_shadowed_250_);
v___x_253_ = lean_unsigned_to_nat(1u);
v___x_254_ = lean_nat_dec_eq(v___x_252_, v___x_253_);
lean_dec(v___x_252_);
if (v___x_254_ == 0)
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; 
lean_inc_ref(v_displayAll_176_);
v___x_255_ = lean_apply_1(v_displayAll_176_, v_shadowed_250_);
v___x_256_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__23, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__23_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__23);
v___x_257_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_257_, 0, v___x_255_);
lean_ctor_set(v___x_257_, 1, v___x_256_);
v___y_209_ = v___x_257_;
goto v___jp_208_;
}
else
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
lean_inc_ref(v_displayAll_176_);
v___x_258_ = lean_apply_1(v_displayAll_176_, v_shadowed_250_);
v___x_259_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__25, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__25_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__25);
v___x_260_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_258_);
lean_ctor_set(v___x_260_, 1, v___x_259_);
v___y_209_ = v___x_260_;
goto v___jp_208_;
}
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; 
lean_dec(v_shadowed_250_);
lean_dec_ref(v_display_184_);
lean_dec(v_nsStx_182_);
lean_dec_ref(v___x_181_);
lean_dec_ref(v_inst_180_);
lean_dec(v_inst_179_);
lean_dec_ref(v_inst_178_);
lean_dec_ref(v_inst_177_);
lean_dec_ref(v_displayAll_176_);
lean_dec(v_val_175_);
lean_dec(v_currNamespace_171_);
lean_dec(v_resolved_170_);
v___x_261_ = lean_box(0);
v___x_262_ = lean_apply_2(v_toPure_185_, lean_box(0), v___x_261_);
return v___x_262_;
}
v___jp_187_:
{
lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_190_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__1, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__1_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__1);
v___x_191_ = l_Lean_MessageData_ofName(v_val_175_);
v___x_192_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_192_, 0, v___x_190_);
lean_ctor_set(v___x_192_, 1, v___x_191_);
v___x_193_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__3, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__3_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__3);
v___x_194_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_194_, 0, v___x_192_);
lean_ctor_set(v___x_194_, 1, v___x_193_);
v___x_195_ = lean_apply_1(v_displayAll_176_, v_resolved_170_);
v___x_196_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_196_, 0, v___x_194_);
lean_ctor_set(v___x_196_, 1, v___x_195_);
v___x_197_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__5, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__5_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__5);
v___x_198_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_198_, 0, v___x_196_);
lean_ctor_set(v___x_198_, 1, v___x_197_);
v___x_199_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_199_, 0, v___x_198_);
lean_ctor_set(v___x_199_, 1, v___y_188_);
v___x_200_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__7, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__7_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__7);
v___x_201_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_201_, 0, v___x_199_);
lean_ctor_set(v___x_201_, 1, v___x_200_);
v___x_202_ = l_Lean_MessageData_ofName(v_currNamespace_171_);
v___x_203_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_203_, 0, v___x_201_);
lean_ctor_set(v___x_203_, 1, v___x_202_);
v___x_204_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__9, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__9_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__9);
v___x_205_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_203_);
lean_ctor_set(v___x_205_, 1, v___x_204_);
v___x_206_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_206_, 0, v___x_205_);
lean_ctor_set(v___x_206_, 1, v___y_189_);
v___x_207_ = l_Lean_Linter_logLint___redArg(v_inst_177_, v_inst_178_, v_inst_179_, v_inst_180_, v___x_181_, v_nsStx_182_, v___x_206_);
return v___x_207_;
}
v___jp_208_:
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v_hint_217_; 
v___x_210_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__11, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__11_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__11);
v___x_211_ = l_Lean_rootNamespace;
v___x_212_ = l_List_head_x21___redArg(v___x_183_, v_resolved_170_);
v___x_213_ = l_Lean_Name_append(v___x_211_, v___x_212_);
v___x_214_ = l_Lean_MessageData_ofName(v___x_213_);
v___x_215_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_215_, 0, v___x_210_);
lean_ctor_set(v___x_215_, 1, v___x_214_);
v___x_216_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__13, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__13_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__13);
v_hint_217_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_hint_217_, 0, v___x_215_);
lean_ctor_set(v_hint_217_, 1, v___x_216_);
if (lean_obj_tag(v_resolved_170_) == 1)
{
lean_object* v_tail_218_; 
v_tail_218_ = lean_ctor_get(v_resolved_170_, 1);
if (lean_obj_tag(v_tail_218_) == 0)
{
lean_object* v_head_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_243_; 
lean_dec_ref(v_displayAll_176_);
v_head_219_ = lean_ctor_get(v_resolved_170_, 0);
v_isSharedCheck_243_ = !lean_is_exclusive(v_resolved_170_);
if (v_isSharedCheck_243_ == 0)
{
lean_object* v_unused_244_; 
v_unused_244_ = lean_ctor_get(v_resolved_170_, 1);
lean_dec(v_unused_244_);
v___x_221_ = v_resolved_170_;
v_isShared_222_ = v_isSharedCheck_243_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_head_219_);
lean_dec(v_resolved_170_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_243_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_226_; 
v___x_223_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__1, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__1_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__1);
v___x_224_ = l_Lean_MessageData_ofName(v_val_175_);
if (v_isShared_222_ == 0)
{
lean_ctor_set_tag(v___x_221_, 8);
lean_ctor_set(v___x_221_, 1, v___x_224_);
lean_ctor_set(v___x_221_, 0, v___x_223_);
v___x_226_ = v___x_221_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v___x_223_);
lean_ctor_set(v_reuseFailAlloc_242_, 1, v___x_224_);
v___x_226_ = v_reuseFailAlloc_242_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_227_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__15, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__15_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__15);
v___x_228_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_228_, 0, v___x_226_);
lean_ctor_set(v___x_228_, 1, v___x_227_);
v___x_229_ = lean_apply_1(v_display_184_, v_head_219_);
v___x_230_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_230_, 0, v___x_228_);
lean_ctor_set(v___x_230_, 1, v___x_229_);
v___x_231_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__17, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__17_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__17);
v___x_232_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_232_, 0, v___x_230_);
lean_ctor_set(v___x_232_, 1, v___x_231_);
v___x_233_ = l_Lean_MessageData_ofName(v_currNamespace_171_);
v___x_234_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_234_, 0, v___x_232_);
lean_ctor_set(v___x_234_, 1, v___x_233_);
v___x_235_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__19, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__19_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__19);
v___x_236_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_236_, 0, v___x_234_);
lean_ctor_set(v___x_236_, 1, v___x_235_);
v___x_237_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_237_, 0, v___x_236_);
lean_ctor_set(v___x_237_, 1, v___y_209_);
v___x_238_ = lean_obj_once(&l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__21, &l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__21_once, _init_l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___closed__21);
v___x_239_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_239_, 0, v___x_237_);
lean_ctor_set(v___x_239_, 1, v___x_238_);
v___x_240_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_240_, 0, v___x_239_);
lean_ctor_set(v___x_240_, 1, v_hint_217_);
v___x_241_ = l_Lean_Linter_logLint___redArg(v_inst_177_, v_inst_178_, v_inst_179_, v_inst_180_, v___x_181_, v_nsStx_182_, v___x_240_);
return v___x_241_;
}
}
}
else
{
lean_dec_ref(v_display_184_);
v___y_188_ = v___y_209_;
v___y_189_ = v_hint_217_;
goto v___jp_187_;
}
}
else
{
lean_dec_ref(v_display_184_);
v___y_188_ = v___y_209_;
v___y_189_ = v_hint_217_;
goto v___jp_187_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___boxed(lean_object** _args){
lean_object* v___x_263_ = _args[0];
lean_object* v_resolved_264_ = _args[1];
lean_object* v_currNamespace_265_ = _args[2];
lean_object* v___x_266_ = _args[3];
lean_object* v___x_267_ = _args[4];
lean_object* v_env_268_ = _args[5];
lean_object* v_val_269_ = _args[6];
lean_object* v_displayAll_270_ = _args[7];
lean_object* v_inst_271_ = _args[8];
lean_object* v_inst_272_ = _args[9];
lean_object* v_inst_273_ = _args[10];
lean_object* v_inst_274_ = _args[11];
lean_object* v___x_275_ = _args[12];
lean_object* v_nsStx_276_ = _args[13];
lean_object* v___x_277_ = _args[14];
lean_object* v_display_278_ = _args[15];
lean_object* v_toPure_279_ = _args[16];
lean_object* v_openDecls_280_ = _args[17];
_start:
{
uint8_t v___x_1360__boxed_281_; uint8_t v___x_1361__boxed_282_; lean_object* v_res_283_; 
v___x_1360__boxed_281_ = lean_unbox(v___x_266_);
v___x_1361__boxed_282_ = lean_unbox(v___x_267_);
v_res_283_ = l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5(v___x_263_, v_resolved_264_, v_currNamespace_265_, v___x_1360__boxed_281_, v___x_1361__boxed_282_, v_env_268_, v_val_269_, v_displayAll_270_, v_inst_271_, v_inst_272_, v_inst_273_, v_inst_274_, v___x_275_, v_nsStx_276_, v___x_277_, v_display_278_, v_toPure_279_, v_openDecls_280_);
lean_dec(v___x_277_);
lean_dec_ref(v_env_268_);
return v_res_283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__6(lean_object* v___x_284_, lean_object* v_resolved_285_, uint8_t v___x_286_, uint8_t v___x_287_, lean_object* v_env_288_, lean_object* v_val_289_, lean_object* v_displayAll_290_, lean_object* v_inst_291_, lean_object* v_inst_292_, lean_object* v_inst_293_, lean_object* v_inst_294_, lean_object* v___x_295_, lean_object* v_nsStx_296_, lean_object* v___x_297_, lean_object* v_display_298_, lean_object* v_toPure_299_, lean_object* v_toBind_300_, lean_object* v_getOpenDecls_301_, lean_object* v_currNamespace_302_){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___f_305_; lean_object* v___x_306_; 
v___x_303_ = lean_box(v___x_286_);
v___x_304_ = lean_box(v___x_287_);
v___f_305_ = lean_alloc_closure((void*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__5___boxed), 18, 17);
lean_closure_set(v___f_305_, 0, v___x_284_);
lean_closure_set(v___f_305_, 1, v_resolved_285_);
lean_closure_set(v___f_305_, 2, v_currNamespace_302_);
lean_closure_set(v___f_305_, 3, v___x_303_);
lean_closure_set(v___f_305_, 4, v___x_304_);
lean_closure_set(v___f_305_, 5, v_env_288_);
lean_closure_set(v___f_305_, 6, v_val_289_);
lean_closure_set(v___f_305_, 7, v_displayAll_290_);
lean_closure_set(v___f_305_, 8, v_inst_291_);
lean_closure_set(v___f_305_, 9, v_inst_292_);
lean_closure_set(v___f_305_, 10, v_inst_293_);
lean_closure_set(v___f_305_, 11, v_inst_294_);
lean_closure_set(v___f_305_, 12, v___x_295_);
lean_closure_set(v___f_305_, 13, v_nsStx_296_);
lean_closure_set(v___f_305_, 14, v___x_297_);
lean_closure_set(v___f_305_, 15, v_display_298_);
lean_closure_set(v___f_305_, 16, v_toPure_299_);
v___x_306_ = lean_apply_4(v_toBind_300_, lean_box(0), lean_box(0), v_getOpenDecls_301_, v___f_305_);
return v___x_306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__6___boxed(lean_object** _args){
lean_object* v___x_307_ = _args[0];
lean_object* v_resolved_308_ = _args[1];
lean_object* v___x_309_ = _args[2];
lean_object* v___x_310_ = _args[3];
lean_object* v_env_311_ = _args[4];
lean_object* v_val_312_ = _args[5];
lean_object* v_displayAll_313_ = _args[6];
lean_object* v_inst_314_ = _args[7];
lean_object* v_inst_315_ = _args[8];
lean_object* v_inst_316_ = _args[9];
lean_object* v_inst_317_ = _args[10];
lean_object* v___x_318_ = _args[11];
lean_object* v_nsStx_319_ = _args[12];
lean_object* v___x_320_ = _args[13];
lean_object* v_display_321_ = _args[14];
lean_object* v_toPure_322_ = _args[15];
lean_object* v_toBind_323_ = _args[16];
lean_object* v_getOpenDecls_324_ = _args[17];
lean_object* v_currNamespace_325_ = _args[18];
_start:
{
uint8_t v___x_1575__boxed_326_; uint8_t v___x_1576__boxed_327_; lean_object* v_res_328_; 
v___x_1575__boxed_326_ = lean_unbox(v___x_309_);
v___x_1576__boxed_327_ = lean_unbox(v___x_310_);
v_res_328_ = l_Lean_Linter_checkAmbiguousOpen___redArg___lam__6(v___x_307_, v_resolved_308_, v___x_1575__boxed_326_, v___x_1576__boxed_327_, v_env_311_, v_val_312_, v_displayAll_313_, v_inst_314_, v_inst_315_, v_inst_316_, v_inst_317_, v___x_318_, v_nsStx_319_, v___x_320_, v_display_321_, v_toPure_322_, v_toBind_323_, v_getOpenDecls_324_, v_currNamespace_325_);
return v_res_328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__7(lean_object* v_inst_329_, lean_object* v___x_330_, lean_object* v_resolved_331_, uint8_t v___x_332_, uint8_t v___x_333_, lean_object* v_val_334_, lean_object* v_displayAll_335_, lean_object* v_inst_336_, lean_object* v_inst_337_, lean_object* v_inst_338_, lean_object* v_inst_339_, lean_object* v___x_340_, lean_object* v_nsStx_341_, lean_object* v___x_342_, lean_object* v_display_343_, lean_object* v_toPure_344_, lean_object* v_toBind_345_, lean_object* v_env_346_){
_start:
{
lean_object* v_getCurrNamespace_347_; lean_object* v_getOpenDecls_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___f_351_; lean_object* v___x_352_; 
v_getCurrNamespace_347_ = lean_ctor_get(v_inst_329_, 0);
lean_inc(v_getCurrNamespace_347_);
v_getOpenDecls_348_ = lean_ctor_get(v_inst_329_, 1);
lean_inc(v_getOpenDecls_348_);
lean_dec_ref(v_inst_329_);
v___x_349_ = lean_box(v___x_332_);
v___x_350_ = lean_box(v___x_333_);
lean_inc(v_toBind_345_);
v___f_351_ = lean_alloc_closure((void*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__6___boxed), 19, 18);
lean_closure_set(v___f_351_, 0, v___x_330_);
lean_closure_set(v___f_351_, 1, v_resolved_331_);
lean_closure_set(v___f_351_, 2, v___x_349_);
lean_closure_set(v___f_351_, 3, v___x_350_);
lean_closure_set(v___f_351_, 4, v_env_346_);
lean_closure_set(v___f_351_, 5, v_val_334_);
lean_closure_set(v___f_351_, 6, v_displayAll_335_);
lean_closure_set(v___f_351_, 7, v_inst_336_);
lean_closure_set(v___f_351_, 8, v_inst_337_);
lean_closure_set(v___f_351_, 9, v_inst_338_);
lean_closure_set(v___f_351_, 10, v_inst_339_);
lean_closure_set(v___f_351_, 11, v___x_340_);
lean_closure_set(v___f_351_, 12, v_nsStx_341_);
lean_closure_set(v___f_351_, 13, v___x_342_);
lean_closure_set(v___f_351_, 14, v_display_343_);
lean_closure_set(v___f_351_, 15, v_toPure_344_);
lean_closure_set(v___f_351_, 16, v_toBind_345_);
lean_closure_set(v___f_351_, 17, v_getOpenDecls_348_);
v___x_352_ = lean_apply_4(v_toBind_345_, lean_box(0), lean_box(0), v_getCurrNamespace_347_, v___f_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__7___boxed(lean_object** _args){
lean_object* v_inst_353_ = _args[0];
lean_object* v___x_354_ = _args[1];
lean_object* v_resolved_355_ = _args[2];
lean_object* v___x_356_ = _args[3];
lean_object* v___x_357_ = _args[4];
lean_object* v_val_358_ = _args[5];
lean_object* v_displayAll_359_ = _args[6];
lean_object* v_inst_360_ = _args[7];
lean_object* v_inst_361_ = _args[8];
lean_object* v_inst_362_ = _args[9];
lean_object* v_inst_363_ = _args[10];
lean_object* v___x_364_ = _args[11];
lean_object* v_nsStx_365_ = _args[12];
lean_object* v___x_366_ = _args[13];
lean_object* v_display_367_ = _args[14];
lean_object* v_toPure_368_ = _args[15];
lean_object* v_toBind_369_ = _args[16];
lean_object* v_env_370_ = _args[17];
_start:
{
uint8_t v___x_1614__boxed_371_; uint8_t v___x_1615__boxed_372_; lean_object* v_res_373_; 
v___x_1614__boxed_371_ = lean_unbox(v___x_356_);
v___x_1615__boxed_372_ = lean_unbox(v___x_357_);
v_res_373_ = l_Lean_Linter_checkAmbiguousOpen___redArg___lam__7(v_inst_353_, v___x_354_, v_resolved_355_, v___x_1614__boxed_371_, v___x_1615__boxed_372_, v_val_358_, v_displayAll_359_, v_inst_360_, v_inst_361_, v_inst_362_, v_inst_363_, v___x_364_, v_nsStx_365_, v___x_366_, v_display_367_, v_toPure_368_, v_toBind_369_, v_env_370_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__8(lean_object* v_toPure_374_, lean_object* v_nsStx_375_, lean_object* v_inst_376_, lean_object* v___x_377_, lean_object* v_resolved_378_, lean_object* v_inst_379_, lean_object* v_displayAll_380_, lean_object* v_inst_381_, lean_object* v_inst_382_, lean_object* v_inst_383_, lean_object* v_inst_384_, lean_object* v___x_385_, lean_object* v_display_386_, lean_object* v_toBind_387_, lean_object* v_____do__lift_388_){
_start:
{
lean_object* v___x_389_; uint8_t v___x_390_; 
v___x_389_ = l_Lean_Linter_linter_ambiguousOpen;
v___x_390_ = l_Lean_Linter_getLinterValue(v___x_389_, v_____do__lift_388_);
if (v___x_390_ == 0)
{
lean_object* v___x_391_; lean_object* v___x_392_; 
lean_dec(v_toBind_387_);
lean_dec_ref(v_display_386_);
lean_dec(v___x_385_);
lean_dec_ref(v_inst_384_);
lean_dec(v_inst_383_);
lean_dec_ref(v_inst_382_);
lean_dec_ref(v_inst_381_);
lean_dec_ref(v_displayAll_380_);
lean_dec_ref(v_inst_379_);
lean_dec(v_resolved_378_);
lean_dec_ref(v___x_377_);
lean_dec_ref(v_inst_376_);
lean_dec(v_nsStx_375_);
v___x_391_ = lean_box(0);
v___x_392_ = lean_apply_2(v_toPure_374_, lean_box(0), v___x_391_);
return v___x_392_;
}
else
{
if (lean_obj_tag(v_nsStx_375_) == 3)
{
lean_object* v_info_393_; 
v_info_393_ = lean_ctor_get(v_nsStx_375_, 0);
if (lean_obj_tag(v_info_393_) == 0)
{
lean_object* v_val_394_; lean_object* v_preresolved_395_; lean_object* v___x_396_; lean_object* v___f_397_; uint8_t v___x_398_; 
v_val_394_ = lean_ctor_get(v_nsStx_375_, 2);
lean_inc(v_val_394_);
v_preresolved_395_ = lean_ctor_get(v_nsStx_375_, 3);
v___x_396_ = lean_box(v___x_390_);
v___f_397_ = lean_alloc_closure((void*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_397_, 0, v___x_396_);
lean_inc(v_preresolved_395_);
v___x_398_ = l_List_any___redArg(v_preresolved_395_, v___f_397_);
if (v___x_398_ == 0)
{
lean_object* v_getEnv_399_; lean_object* v_resolved_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___f_403_; lean_object* v___x_404_; 
v_getEnv_399_ = lean_ctor_get(v_inst_376_, 0);
lean_inc(v_getEnv_399_);
lean_dec_ref(v_inst_376_);
lean_inc_ref(v___x_377_);
v_resolved_400_ = l_List_eraseDups___redArg(v___x_377_, v_resolved_378_);
v___x_401_ = lean_box(v___x_398_);
v___x_402_ = lean_box(v___x_390_);
lean_inc(v_toBind_387_);
v___f_403_ = lean_alloc_closure((void*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__7___boxed), 18, 17);
lean_closure_set(v___f_403_, 0, v_inst_379_);
lean_closure_set(v___f_403_, 1, v___x_377_);
lean_closure_set(v___f_403_, 2, v_resolved_400_);
lean_closure_set(v___f_403_, 3, v___x_401_);
lean_closure_set(v___f_403_, 4, v___x_402_);
lean_closure_set(v___f_403_, 5, v_val_394_);
lean_closure_set(v___f_403_, 6, v_displayAll_380_);
lean_closure_set(v___f_403_, 7, v_inst_381_);
lean_closure_set(v___f_403_, 8, v_inst_382_);
lean_closure_set(v___f_403_, 9, v_inst_383_);
lean_closure_set(v___f_403_, 10, v_inst_384_);
lean_closure_set(v___f_403_, 11, v___x_389_);
lean_closure_set(v___f_403_, 12, v_nsStx_375_);
lean_closure_set(v___f_403_, 13, v___x_385_);
lean_closure_set(v___f_403_, 14, v_display_386_);
lean_closure_set(v___f_403_, 15, v_toPure_374_);
lean_closure_set(v___f_403_, 16, v_toBind_387_);
v___x_404_ = lean_apply_4(v_toBind_387_, lean_box(0), lean_box(0), v_getEnv_399_, v___f_403_);
return v___x_404_;
}
else
{
lean_object* v___x_405_; lean_object* v___x_406_; 
lean_dec(v_val_394_);
lean_dec_ref_known(v_nsStx_375_, 4);
lean_dec(v_toBind_387_);
lean_dec_ref(v_display_386_);
lean_dec(v___x_385_);
lean_dec_ref(v_inst_384_);
lean_dec(v_inst_383_);
lean_dec_ref(v_inst_382_);
lean_dec_ref(v_inst_381_);
lean_dec_ref(v_displayAll_380_);
lean_dec_ref(v_inst_379_);
lean_dec(v_resolved_378_);
lean_dec_ref(v___x_377_);
lean_dec_ref(v_inst_376_);
v___x_405_ = lean_box(0);
v___x_406_ = lean_apply_2(v_toPure_374_, lean_box(0), v___x_405_);
return v___x_406_;
}
}
else
{
lean_object* v___x_407_; lean_object* v___x_408_; 
lean_dec_ref_known(v_nsStx_375_, 4);
lean_dec(v_toBind_387_);
lean_dec_ref(v_display_386_);
lean_dec(v___x_385_);
lean_dec_ref(v_inst_384_);
lean_dec(v_inst_383_);
lean_dec_ref(v_inst_382_);
lean_dec_ref(v_inst_381_);
lean_dec_ref(v_displayAll_380_);
lean_dec_ref(v_inst_379_);
lean_dec(v_resolved_378_);
lean_dec_ref(v___x_377_);
lean_dec_ref(v_inst_376_);
v___x_407_ = lean_box(0);
v___x_408_ = lean_apply_2(v_toPure_374_, lean_box(0), v___x_407_);
return v___x_408_;
}
}
else
{
lean_object* v___x_409_; lean_object* v___x_410_; 
lean_dec(v_toBind_387_);
lean_dec_ref(v_display_386_);
lean_dec(v___x_385_);
lean_dec_ref(v_inst_384_);
lean_dec(v_inst_383_);
lean_dec_ref(v_inst_382_);
lean_dec_ref(v_inst_381_);
lean_dec_ref(v_displayAll_380_);
lean_dec_ref(v_inst_379_);
lean_dec(v_resolved_378_);
lean_dec_ref(v___x_377_);
lean_dec_ref(v_inst_376_);
lean_dec(v_nsStx_375_);
v___x_409_ = lean_box(0);
v___x_410_ = lean_apply_2(v_toPure_374_, lean_box(0), v___x_409_);
return v___x_410_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg___lam__8___boxed(lean_object* v_toPure_411_, lean_object* v_nsStx_412_, lean_object* v_inst_413_, lean_object* v___x_414_, lean_object* v_resolved_415_, lean_object* v_inst_416_, lean_object* v_displayAll_417_, lean_object* v_inst_418_, lean_object* v_inst_419_, lean_object* v_inst_420_, lean_object* v_inst_421_, lean_object* v___x_422_, lean_object* v_display_423_, lean_object* v_toBind_424_, lean_object* v_____do__lift_425_){
_start:
{
lean_object* v_res_426_; 
v_res_426_ = l_Lean_Linter_checkAmbiguousOpen___redArg___lam__8(v_toPure_411_, v_nsStx_412_, v_inst_413_, v___x_414_, v_resolved_415_, v_inst_416_, v_displayAll_417_, v_inst_418_, v_inst_419_, v_inst_420_, v_inst_421_, v___x_422_, v_display_423_, v_toBind_424_, v_____do__lift_425_);
lean_dec_ref(v_____do__lift_425_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg(lean_object* v_inst_431_, lean_object* v_inst_432_, lean_object* v_inst_433_, lean_object* v_inst_434_, lean_object* v_inst_435_, lean_object* v_inst_436_, lean_object* v_nsStx_437_, lean_object* v_resolved_438_){
_start:
{
lean_object* v_toApplicative_439_; lean_object* v_toBind_440_; lean_object* v_toPure_441_; lean_object* v_display_442_; lean_object* v_displayAll_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___f_447_; lean_object* v___x_448_; 
v_toApplicative_439_ = lean_ctor_get(v_inst_431_, 0);
v_toBind_440_ = lean_ctor_get(v_inst_431_, 1);
lean_inc_n(v_toBind_440_, 2);
v_toPure_441_ = lean_ctor_get(v_toApplicative_439_, 1);
lean_inc(v_toPure_441_);
v_display_442_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___closed__0));
v_displayAll_443_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___closed__1));
v___x_444_ = ((lean_object*)(l_Lean_Linter_checkAmbiguousOpen___redArg___closed__2));
v___x_445_ = lean_box(0);
lean_inc_ref(v_inst_432_);
lean_inc_ref(v_inst_433_);
lean_inc_ref(v_inst_431_);
v___x_446_ = l_Lean_Linter_getLinterOptions___redArg(v_inst_431_, v_inst_433_, v_inst_432_);
v___f_447_ = lean_alloc_closure((void*)(l_Lean_Linter_checkAmbiguousOpen___redArg___lam__8___boxed), 15, 14);
lean_closure_set(v___f_447_, 0, v_toPure_441_);
lean_closure_set(v___f_447_, 1, v_nsStx_437_);
lean_closure_set(v___f_447_, 2, v_inst_432_);
lean_closure_set(v___f_447_, 3, v___x_444_);
lean_closure_set(v___f_447_, 4, v_resolved_438_);
lean_closure_set(v___f_447_, 5, v_inst_436_);
lean_closure_set(v___f_447_, 6, v_displayAll_443_);
lean_closure_set(v___f_447_, 7, v_inst_431_);
lean_closure_set(v___f_447_, 8, v_inst_434_);
lean_closure_set(v___f_447_, 9, v_inst_435_);
lean_closure_set(v___f_447_, 10, v_inst_433_);
lean_closure_set(v___f_447_, 11, v___x_445_);
lean_closure_set(v___f_447_, 12, v_display_442_);
lean_closure_set(v___f_447_, 13, v_toBind_440_);
v___x_448_ = lean_apply_4(v_toBind_440_, lean_box(0), lean_box(0), v___x_446_, v___f_447_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkAmbiguousOpen(lean_object* v_m_449_, lean_object* v_inst_450_, lean_object* v_inst_451_, lean_object* v_inst_452_, lean_object* v_inst_453_, lean_object* v_inst_454_, lean_object* v_inst_455_, lean_object* v_nsStx_456_, lean_object* v_resolved_457_){
_start:
{
lean_object* v___x_458_; 
v___x_458_ = l_Lean_Linter_checkAmbiguousOpen___redArg(v_inst_450_, v_inst_451_, v_inst_452_, v_inst_453_, v_inst_454_, v_inst_455_, v_nsStx_456_, v_resolved_457_);
return v___x_458_;
}
}
lean_object* runtime_initialize_Lean_ResolveName(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Linter_AmbiguousOpen(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_ResolveName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Linter_AmbiguousOpen_0__Lean_Linter_initFn_00___x40_Lean_Linter_AmbiguousOpen_603296505____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_linter_ambiguousOpen = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_linter_ambiguousOpen);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Linter_AmbiguousOpen(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_ResolveName(uint8_t builtin);
lean_object* initialize_Lean_Linter_Init(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Linter_AmbiguousOpen(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_ResolveName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_AmbiguousOpen(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Linter_AmbiguousOpen(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Linter_AmbiguousOpen(builtin);
}
#ifdef __cplusplus
}
#endif
