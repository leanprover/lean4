// Lean compiler output
// Module: Lean.Log
// Imports: public import Lean.ErrorExplanation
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
extern lean_object* l_Lean_KVMap_instValueBool;
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_stripNestedTags(lean_object*);
lean_object* l_Lean_MessageData_errorName_x3f(lean_object*);
extern lean_object* l_Lean_manualRoot;
extern lean_object* l_Lean_errorExplanationManualDomain;
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_MessageData_composePreservingKind(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_Option_get___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_MessageData_tagWithErrorName(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadLogOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadLogOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadLogOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRefPos___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRefPos___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRefPos___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRefPos(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRefPosition___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRefPosition___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRefPosition___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRefPosition___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRefPosition(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Log_0__Lean_initFn_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Log_0__Lean_initFn_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Log_0__Lean_initFn___closed__0_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "warningAsError"};
static const lean_object* l___private_Lean_Log_0__Lean_initFn___closed__0_00___x40_Lean_Log_3265821404____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Log_0__Lean_initFn___closed__0_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Log_0__Lean_initFn___closed__1_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Log_0__Lean_initFn___closed__0_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(67, 210, 29, 118, 39, 158, 180, 72)}};
static const lean_object* l___private_Lean_Log_0__Lean_initFn___closed__1_00___x40_Lean_Log_3265821404____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Log_0__Lean_initFn___closed__1_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Log_0__Lean_initFn___closed__2_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "treat warnings as errors"};
static const lean_object* l___private_Lean_Log_0__Lean_initFn___closed__2_00___x40_Lean_Log_3265821404____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Log_0__Lean_initFn___closed__2_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Log_0__Lean_initFn___closed__3_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Log_0__Lean_initFn___closed__2_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Log_0__Lean_initFn___closed__3_00___x40_Lean_Log_3265821404____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Log_0__Lean_initFn___closed__3_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Log_0__Lean_initFn___closed__4_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Log_0__Lean_initFn___closed__4_00___x40_Lean_Log_3265821404____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Log_0__Lean_initFn___closed__4_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Log_0__Lean_initFn___closed__5_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Log_0__Lean_initFn___closed__4_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Log_0__Lean_initFn___closed__5_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Log_0__Lean_initFn___closed__5_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Log_0__Lean_initFn___closed__0_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(82, 127, 119, 5, 244, 162, 222, 133)}};
static const lean_object* l___private_Lean_Log_0__Lean_initFn___closed__5_00___x40_Lean_Log_3265821404____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Log_0__Lean_initFn___closed__5_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Log_0__Lean_initFn_00___x40_Lean_Log_3265821404____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Log_0__Lean_initFn_00___x40_Lean_Log_3265821404____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_warningAsError;
static const lean_string_object l_Lean_errorDescriptionWidget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 623, .m_capacity = 623, .m_length = 622, .m_data = "\nimport { createElement } from 'react';\n\nexport default function ({ code, explanationUrl }) {\n  const sansText = { fontFamily: 'var(--vscode-font-family)' }\n\n  const codeSpan = createElement('span', {}, [\n    createElement('span', { style: sansText }, 'Error code: '), code])\n  const brSpan = createElement('span', {}, '\\n')\n  const linkSpan = createElement('span', { style: sansText },\n    createElement('a', { href: explanationUrl, target: '_blank', rel: 'noreferrer noopener' },\n      'View explanation'))\n\n  const all = createElement('div', { style: { marginTop: '1em' } }, [codeSpan, brSpan, linkSpan])\n  return all\n}"};
static const lean_object* l_Lean_errorDescriptionWidget___closed__0 = (const lean_object*)&l_Lean_errorDescriptionWidget___closed__0_value;
static const lean_ctor_object l_Lean_errorDescriptionWidget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_errorDescriptionWidget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(51, 195, 126, 77, 82, 115, 229, 194)}};
static const lean_object* l_Lean_errorDescriptionWidget___closed__1 = (const lean_object*)&l_Lean_errorDescriptionWidget___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_errorDescriptionWidget = (const lean_object*)&l_Lean_errorDescriptionWidget___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___lam__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "find/\?domain="};
static const lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__0 = (const lean_object*)&l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__0_value;
static lean_once_cell_t l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__1;
static const lean_string_object l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "&name="};
static const lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__2 = (const lean_object*)&l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__2_value;
static lean_once_cell_t l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__3;
static const lean_string_object l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "errorDescriptionWidget"};
static const lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__4 = (const lean_object*)&l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__4_value;
static const lean_ctor_object l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Log_0__Lean_initFn___closed__4_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__4_value),LEAN_SCALAR_PTR_LITERAL(97, 213, 240, 52, 84, 173, 13, 164)}};
static const lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__5 = (const lean_object*)&l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__5_value;
static const lean_string_object l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "code"};
static const lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__6 = (const lean_object*)&l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__6_value;
static const lean_string_object l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "explanationUrl"};
static const lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__7 = (const lean_object*)&l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__7_value;
LEAN_EXPORT lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
static const lean_string_object l_Lean_logAt___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__2(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__3(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__4(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_logAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logNamedErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logNamedErrorAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logNamedWarningAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logNamedWarningAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfoAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfoAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_log___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_log___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logNamedError___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logNamedError(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logNamedWarning___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logNamedWarning(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logUnknownDecl___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unknown declaration '"};
static const lean_object* l_Lean_logUnknownDecl___redArg___closed__0 = (const lean_object*)&l_Lean_logUnknownDecl___redArg___closed__0_value;
static lean_once_cell_t l_Lean_logUnknownDecl___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_logUnknownDecl___redArg___closed__1;
static const lean_string_object l_Lean_logUnknownDecl___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_logUnknownDecl___redArg___closed__2 = (const lean_object*)&l_Lean_logUnknownDecl___redArg___closed__2_value;
static lean_once_cell_t l_Lean_logUnknownDecl___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_logUnknownDecl___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_logUnknownDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logUnknownDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadLogOfMonadLift___redArg___lam__0(lean_object* v_logMessage_1_, lean_object* v_inst_2_, lean_object* v_msg_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = lean_apply_1(v_logMessage_1_, v_msg_3_);
v___x_5_ = lean_apply_2(v_inst_2_, lean_box(0), v___x_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadLogOfMonadLift___redArg(lean_object* v_inst_6_, lean_object* v_inst_7_){
_start:
{
lean_object* v_toMonadFileMap_8_; lean_object* v_getRef_9_; lean_object* v_getFileName_10_; lean_object* v_hasErrors_11_; lean_object* v_logMessage_12_; lean_object* v___x_14_; uint8_t v_isShared_15_; uint8_t v_isSharedCheck_24_; 
v_toMonadFileMap_8_ = lean_ctor_get(v_inst_7_, 0);
v_getRef_9_ = lean_ctor_get(v_inst_7_, 1);
v_getFileName_10_ = lean_ctor_get(v_inst_7_, 2);
v_hasErrors_11_ = lean_ctor_get(v_inst_7_, 3);
v_logMessage_12_ = lean_ctor_get(v_inst_7_, 4);
v_isSharedCheck_24_ = !lean_is_exclusive(v_inst_7_);
if (v_isSharedCheck_24_ == 0)
{
v___x_14_ = v_inst_7_;
v_isShared_15_ = v_isSharedCheck_24_;
goto v_resetjp_13_;
}
else
{
lean_inc(v_logMessage_12_);
lean_inc(v_hasErrors_11_);
lean_inc(v_getFileName_10_);
lean_inc(v_getRef_9_);
lean_inc(v_toMonadFileMap_8_);
lean_dec(v_inst_7_);
v___x_14_ = lean_box(0);
v_isShared_15_ = v_isSharedCheck_24_;
goto v_resetjp_13_;
}
v_resetjp_13_:
{
lean_object* v___f_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_22_; 
lean_inc_n(v_inst_6_, 4);
v___f_16_ = lean_alloc_closure((void*)(l_Lean_instMonadLogOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_16_, 0, v_logMessage_12_);
lean_closure_set(v___f_16_, 1, v_inst_6_);
v___x_17_ = lean_apply_2(v_inst_6_, lean_box(0), v_toMonadFileMap_8_);
v___x_18_ = lean_apply_2(v_inst_6_, lean_box(0), v_getRef_9_);
v___x_19_ = lean_apply_2(v_inst_6_, lean_box(0), v_getFileName_10_);
v___x_20_ = lean_apply_2(v_inst_6_, lean_box(0), v_hasErrors_11_);
if (v_isShared_15_ == 0)
{
lean_ctor_set(v___x_14_, 4, v___f_16_);
lean_ctor_set(v___x_14_, 3, v___x_20_);
lean_ctor_set(v___x_14_, 2, v___x_19_);
lean_ctor_set(v___x_14_, 1, v___x_18_);
lean_ctor_set(v___x_14_, 0, v___x_17_);
v___x_22_ = v___x_14_;
goto v_reusejp_21_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v___x_17_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v___x_18_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v___x_19_);
lean_ctor_set(v_reuseFailAlloc_23_, 3, v___x_20_);
lean_ctor_set(v_reuseFailAlloc_23_, 4, v___f_16_);
v___x_22_ = v_reuseFailAlloc_23_;
goto v_reusejp_21_;
}
v_reusejp_21_:
{
return v___x_22_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadLogOfMonadLift(lean_object* v_m_25_, lean_object* v_n_26_, lean_object* v_inst_27_, lean_object* v_inst_28_){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = l_Lean_instMonadLogOfMonadLift___redArg(v_inst_27_, v_inst_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRefPos___redArg___lam__0(lean_object* v_toPure_30_, lean_object* v_ref_31_){
_start:
{
uint8_t v___x_32_; lean_object* v___x_33_; 
v___x_32_ = 0;
v___x_33_ = l_Lean_Syntax_getPos_x3f(v_ref_31_, v___x_32_);
if (!lean_is_scalar(v___x_33_))
{
lean_object* v_val_36_; lean_object* v___x_37_; 
v_val_36_ = lean_ctor_get(v___x_33_, 0);
lean_inc(v_val_36_);
lean_dec_ref_known(v___x_33_, 1);
v___x_37_ = lean_apply_2(v_toPure_30_, lean_box(0), v_val_36_);
return v___x_37_;
}
else
{
lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_34_ = lean_unsigned_to_nat(0u);
v___x_35_ = lean_apply_2(v_toPure_30_, lean_box(0), v___x_34_);
return v___x_35_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getRefPos___redArg___lam__0___boxed(lean_object* v_toPure_38_, lean_object* v_ref_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_Lean_getRefPos___redArg___lam__0(v_toPure_38_, v_ref_39_);
lean_dec(v_ref_39_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRefPos___redArg(lean_object* v_inst_41_, lean_object* v_inst_42_){
_start:
{
lean_object* v_toApplicative_43_; lean_object* v_toBind_44_; lean_object* v_getRef_45_; lean_object* v_toPure_46_; lean_object* v___f_47_; lean_object* v___x_48_; 
v_toApplicative_43_ = lean_ctor_get(v_inst_41_, 0);
lean_inc_ref(v_toApplicative_43_);
v_toBind_44_ = lean_ctor_get(v_inst_41_, 1);
lean_inc(v_toBind_44_);
lean_dec_ref(v_inst_41_);
v_getRef_45_ = lean_ctor_get(v_inst_42_, 1);
lean_inc(v_getRef_45_);
lean_dec_ref(v_inst_42_);
v_toPure_46_ = lean_ctor_get(v_toApplicative_43_, 1);
lean_inc(v_toPure_46_);
lean_dec_ref(v_toApplicative_43_);
v___f_47_ = lean_alloc_closure((void*)(l_Lean_getRefPos___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_47_, 0, v_toPure_46_);
v___x_48_ = lean_apply_4(v_toBind_44_, lean_box(0), lean_box(0), v_getRef_45_, v___f_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRefPos(lean_object* v_m_49_, lean_object* v_inst_50_, lean_object* v_inst_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Lean_getRefPos___redArg(v_inst_50_, v_inst_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRefPosition___redArg___lam__0(lean_object* v_fileMap_53_, lean_object* v_toPure_54_, lean_object* v_____do__lift_55_){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_56_ = l_Lean_FileMap_toPosition(v_fileMap_53_, v_____do__lift_55_);
v___x_57_ = lean_apply_2(v_toPure_54_, lean_box(0), v___x_56_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRefPosition___redArg___lam__0___boxed(lean_object* v_fileMap_58_, lean_object* v_toPure_59_, lean_object* v_____do__lift_60_){
_start:
{
lean_object* v_res_61_; 
v_res_61_ = l_Lean_getRefPosition___redArg___lam__0(v_fileMap_58_, v_toPure_59_, v_____do__lift_60_);
lean_dec(v_____do__lift_60_);
return v_res_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRefPosition___redArg___lam__1(lean_object* v_toPure_62_, lean_object* v_inst_63_, lean_object* v_inst_64_, lean_object* v_toBind_65_, lean_object* v_fileMap_66_){
_start:
{
lean_object* v___f_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___f_67_ = lean_alloc_closure((void*)(l_Lean_getRefPosition___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_67_, 0, v_fileMap_66_);
lean_closure_set(v___f_67_, 1, v_toPure_62_);
v___x_68_ = l_Lean_getRefPos___redArg(v_inst_63_, v_inst_64_);
v___x_69_ = lean_apply_4(v_toBind_65_, lean_box(0), lean_box(0), v___x_68_, v___f_67_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRefPosition___redArg(lean_object* v_inst_70_, lean_object* v_inst_71_){
_start:
{
lean_object* v_toApplicative_72_; lean_object* v_toBind_73_; lean_object* v_toMonadFileMap_74_; lean_object* v_toPure_75_; lean_object* v___f_76_; lean_object* v___x_77_; 
v_toApplicative_72_ = lean_ctor_get(v_inst_70_, 0);
v_toBind_73_ = lean_ctor_get(v_inst_70_, 1);
lean_inc_n(v_toBind_73_, 2);
v_toMonadFileMap_74_ = lean_ctor_get(v_inst_71_, 0);
lean_inc(v_toMonadFileMap_74_);
v_toPure_75_ = lean_ctor_get(v_toApplicative_72_, 1);
lean_inc(v_toPure_75_);
v___f_76_ = lean_alloc_closure((void*)(l_Lean_getRefPosition___redArg___lam__1), 5, 4);
lean_closure_set(v___f_76_, 0, v_toPure_75_);
lean_closure_set(v___f_76_, 1, v_inst_70_);
lean_closure_set(v___f_76_, 2, v_inst_71_);
lean_closure_set(v___f_76_, 3, v_toBind_73_);
v___x_77_ = lean_apply_4(v_toBind_73_, lean_box(0), lean_box(0), v_toMonadFileMap_74_, v___f_76_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRefPosition(lean_object* v_m_78_, lean_object* v_inst_79_, lean_object* v_inst_80_){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = l_Lean_getRefPosition___redArg(v_inst_79_, v_inst_80_);
return v___x_81_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Log_0__Lean_initFn_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__spec__0(lean_object* v_name_82_, lean_object* v_decl_83_, lean_object* v_ref_84_){
_start:
{
lean_object* v_defValue_86_; lean_object* v_descr_87_; lean_object* v_deprecation_x3f_88_; lean_object* v___x_89_; uint8_t v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; 
v_defValue_86_ = lean_ctor_get(v_decl_83_, 0);
v_descr_87_ = lean_ctor_get(v_decl_83_, 1);
v_deprecation_x3f_88_ = lean_ctor_get(v_decl_83_, 2);
v___x_89_ = lean_alloc_ctor(1, 0, 1);
v___x_90_ = lean_unbox(v_defValue_86_);
lean_ctor_set_uint8(v___x_89_, 0, v___x_90_);
lean_inc(v_deprecation_x3f_88_);
lean_inc_ref(v_descr_87_);
lean_inc_n(v_name_82_, 2);
v___x_91_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_91_, 0, v_name_82_);
lean_ctor_set(v___x_91_, 1, v_ref_84_);
lean_ctor_set(v___x_91_, 2, v___x_89_);
lean_ctor_set(v___x_91_, 3, v_descr_87_);
lean_ctor_set(v___x_91_, 4, v_deprecation_x3f_88_);
v___x_92_ = lean_register_option(v_name_82_, v___x_91_);
if (lean_ptr_tag(v___x_92_) == 0)
{
lean_object* v___x_93_; uint8_t v_tag_94_; 
lean_dec_ref_known(v___x_92_, 1);
lean_inc(v_defValue_86_);
v___x_93_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_93_, 0, v_name_82_);
lean_ctor_set(v___x_93_, 1, v_defValue_86_);
v_tag_94_ = 0;
struct lean_results_1 _res = {v___x_93_, v_tag_94_};
return _res;
}
else
{
lean_object* v_a_95_; uint8_t v_tag_96_; 
lean_dec(v_name_82_);
v_a_95_ = lean_ctor_get(v___x_92_, 0);
lean_inc(v_a_95_);
lean_dec_ref_known(v___x_92_, 1);
v_tag_96_ = 1;
struct lean_results_1 _res = {v_a_95_, v_tag_96_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Log_0__Lean_initFn_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_97_, lean_object* v_decl_98_, lean_object* v_ref_99_, lean_object* v_a_100_){
_start:
{
lean_object* v_res_101_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Log_0__Lean_initFn_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__spec__0(v_name_97_, v_decl_98_, v_ref_99_);
v_res_101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_101_, 0, _res.v0);
}
lean_dec_ref(v_decl_98_);
return v_res_101_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Log_0__Lean_initFn_00___x40_Lean_Log_3265821404____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_116_ = ((lean_object*)(l___private_Lean_Log_0__Lean_initFn___closed__1_00___x40_Lean_Log_3265821404____hygCtx___hyg_4_));
v___x_117_ = ((lean_object*)(l___private_Lean_Log_0__Lean_initFn___closed__3_00___x40_Lean_Log_3265821404____hygCtx___hyg_4_));
v___x_118_ = ((lean_object*)(l___private_Lean_Log_0__Lean_initFn___closed__5_00___x40_Lean_Log_3265821404____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Log_0__Lean_initFn_00___x40_Lean_Log_3265821404____hygCtx___hyg_4__spec__0(v___x_116_, v___x_117_, v___x_118_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Log_0__Lean_initFn_00___x40_Lean_Log_3265821404____hygCtx___hyg_4____boxed(lean_object* v_a_121_){
_start:
{
lean_object* v_res_122_; 
{
struct lean_results_1 _res = l___private_Lean_Log_0__Lean_initFn_00___x40_Lean_Log_3265821404____hygCtx___hyg_4_();
v_res_122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_122_, 0, _res.v0);
}
return v_res_122_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___lam__0(lean_object* v___x_128_, lean_object* v___y_129_){
_start:
{
lean_object* v___x_130_; 
v___x_130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_130_, 0, v___x_128_);
lean_ctor_set(v___x_130_, 1, v___y_129_);
return v___x_130_;
}
}
static lean_object* _init_l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__1(void){
_start:
{
lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_132_ = l_Lean_errorExplanationManualDomain;
v___x_133_ = ((lean_object*)(l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__0));
v___x_134_ = lean_string_append(v___x_133_, v___x_132_);
return v___x_134_;
}
}
static lean_object* _init_l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__3(void){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_136_ = ((lean_object*)(l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__2));
v___x_137_ = lean_obj_once(&l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__1, &l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__1_once, _init_l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__1);
v___x_138_ = lean_string_append(v___x_137_, v___x_136_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object* v_msg_145_){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; 
lean_inc_ref(v_msg_145_);
v___x_146_ = l_Lean_MessageData_stripNestedTags(v_msg_145_);
v___x_147_ = l_Lean_MessageData_errorName_x3f(v___x_146_);
lean_dec_ref(v___x_146_);
if (!lean_is_scalar(v___x_147_))
{
lean_object* v_val_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_178_; 
v_val_148_ = lean_ctor_get(v___x_147_, 0);
v_isSharedCheck_178_ = !lean_is_exclusive(v___x_147_);
if (v_isSharedCheck_178_ == 0)
{
v___x_150_ = v___x_147_;
v_isShared_151_ = v_isSharedCheck_178_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_val_148_);
lean_dec(v___x_147_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_178_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_152_; uint64_t v_javascriptHash_153_; lean_object* v___x_154_; lean_object* v___x_155_; uint8_t v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v_url_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_163_; 
v___x_152_ = ((lean_object*)(l_Lean_errorDescriptionWidget));
v_javascriptHash_153_ = lean_ctor_get_uint64(v___x_152_, sizeof(void*)*1);
v___x_154_ = l_Lean_manualRoot;
v___x_155_ = lean_obj_once(&l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__3, &l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__3_once, _init_l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__3);
v___x_156_ = 1;
v___x_157_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_148_, v___x_156_);
v___x_158_ = lean_string_append(v___x_155_, v___x_157_);
v_url_159_ = lean_string_append(v___x_154_, v___x_158_);
lean_dec_ref(v___x_158_);
v___x_160_ = ((lean_object*)(l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__5));
v___x_161_ = ((lean_object*)(l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__6));
if (v_isShared_151_ == 0)
{
lean_ctor_set_tag(v___x_150_, 3);
lean_ctor_set(v___x_150_, 0, v___x_157_);
v___x_163_ = v___x_150_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_177_; 
v_reuseFailAlloc_177_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_177_, 0, v___x_157_);
v___x_163_ = v_reuseFailAlloc_177_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___f_172_; lean_object* v_inst_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
v___x_164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_164_, 0, v___x_161_);
lean_ctor_set(v___x_164_, 1, v___x_163_);
v___x_165_ = ((lean_object*)(l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___closed__7));
v___x_166_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_166_, 0, v_url_159_);
v___x_167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_167_, 0, v___x_165_);
lean_ctor_set(v___x_167_, 1, v___x_166_);
v___x_168_ = lean_box(0);
v___x_169_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_169_, 0, v___x_167_);
lean_ctor_set(v___x_169_, 1, v___x_168_);
v___x_170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_170_, 0, v___x_164_);
lean_ctor_set(v___x_170_, 1, v___x_169_);
v___x_171_ = l_Lean_Json_mkObj(v___x_170_);
lean_dec_ref_known(v___x_170_, 2);
v___f_172_ = lean_alloc_closure((void*)(l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___lam__0), 2, 1);
lean_closure_set(v___f_172_, 0, v___x_171_);
v_inst_173_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v_inst_173_, 0, v___x_160_);
lean_ctor_set(v_inst_173_, 1, v___f_172_);
lean_ctor_set_uint64(v_inst_173_, sizeof(void*)*2, v_javascriptHash_153_);
v___x_174_ = l_Lean_MessageData_nil;
v___x_175_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_175_, 0, v_inst_173_);
lean_ctor_set(v___x_175_, 1, v___x_174_);
v___x_176_ = l_Lean_MessageData_composePreservingKind(v_msg_145_, v___x_175_);
return v___x_176_;
}
}
}
else
{
return v_msg_145_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__0(lean_object* v_fileMap_180_, lean_object* v___y_181_, lean_object* v___y_182_, uint8_t v___y_183_, uint8_t v___y_184_, uint8_t v_isSilent_185_, lean_object* v_msgData_186_, lean_object* v_logMessage_187_, lean_object* v_____do__lift_188_){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; 
lean_inc_ref(v_fileMap_180_);
v___x_189_ = l_Lean_FileMap_toPosition(v_fileMap_180_, v___y_181_);
v___x_190_ = l_Lean_FileMap_toPosition(v_fileMap_180_, v___y_182_);
v___x_191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_191_, 0, v___x_190_);
v___x_192_ = ((lean_object*)(l_Lean_logAt___redArg___lam__0___closed__0));
v___x_193_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_193_, 0, v_____do__lift_188_);
lean_ctor_set(v___x_193_, 1, v___x_189_);
lean_ctor_set(v___x_193_, 2, v___x_191_);
lean_ctor_set(v___x_193_, 3, v___x_192_);
lean_ctor_set(v___x_193_, 4, v_msgData_186_);
lean_ctor_set_uint8(v___x_193_, sizeof(void*)*5, v___y_183_);
lean_ctor_set_uint8(v___x_193_, sizeof(void*)*5 + 1, v___y_184_);
lean_ctor_set_uint8(v___x_193_, sizeof(void*)*5 + 2, v_isSilent_185_);
v___x_194_ = lean_apply_1(v_logMessage_187_, v___x_193_);
return v___x_194_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__0___boxed(lean_object* v_fileMap_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v_isSilent_200_, lean_object* v_msgData_201_, lean_object* v_logMessage_202_, lean_object* v_____do__lift_203_){
_start:
{
uint8_t v___y_291__boxed_204_; uint8_t v___y_292__boxed_205_; uint8_t v_isSilent_boxed_206_; lean_object* v_res_207_; 
v___y_291__boxed_204_ = lean_unbox(v___y_198_);
v___y_292__boxed_205_ = lean_unbox(v___y_199_);
v_isSilent_boxed_206_ = lean_unbox(v_isSilent_200_);
v_res_207_ = l_Lean_logAt___redArg___lam__0(v_fileMap_195_, v___y_196_, v___y_197_, v___y_291__boxed_204_, v___y_292__boxed_205_, v_isSilent_boxed_206_, v_msgData_201_, v_logMessage_202_, v_____do__lift_203_);
lean_dec(v___y_197_);
lean_dec(v___y_196_);
return v_res_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__1(lean_object* v_fileMap_208_, lean_object* v___y_209_, lean_object* v___y_210_, uint8_t v___y_211_, uint8_t v___y_212_, uint8_t v_isSilent_213_, lean_object* v_logMessage_214_, lean_object* v_toBind_215_, lean_object* v_getFileName_216_, lean_object* v_msgData_217_){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___f_221_; lean_object* v___x_222_; 
v___x_218_ = lean_box(v___y_211_);
v___x_219_ = lean_box(v___y_212_);
v___x_220_ = lean_box(v_isSilent_213_);
v___f_221_ = lean_alloc_closure((void*)(l_Lean_logAt___redArg___lam__0___boxed), 9, 8);
lean_closure_set(v___f_221_, 0, v_fileMap_208_);
lean_closure_set(v___f_221_, 1, v___y_209_);
lean_closure_set(v___f_221_, 2, v___y_210_);
lean_closure_set(v___f_221_, 3, v___x_218_);
lean_closure_set(v___f_221_, 4, v___x_219_);
lean_closure_set(v___f_221_, 5, v___x_220_);
lean_closure_set(v___f_221_, 6, v_msgData_217_);
lean_closure_set(v___f_221_, 7, v_logMessage_214_);
v___x_222_ = lean_apply_4(v_toBind_215_, lean_box(0), lean_box(0), v_getFileName_216_, v___f_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__1___boxed(lean_object* v_fileMap_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v_isSilent_228_, lean_object* v_logMessage_229_, lean_object* v_toBind_230_, lean_object* v_getFileName_231_, lean_object* v_msgData_232_){
_start:
{
uint8_t v___y_319__boxed_233_; uint8_t v___y_320__boxed_234_; uint8_t v_isSilent_boxed_235_; lean_object* v_res_236_; 
v___y_319__boxed_233_ = lean_unbox(v___y_226_);
v___y_320__boxed_234_ = lean_unbox(v___y_227_);
v_isSilent_boxed_235_ = lean_unbox(v_isSilent_228_);
v_res_236_ = l_Lean_logAt___redArg___lam__1(v_fileMap_223_, v___y_224_, v___y_225_, v___y_319__boxed_233_, v___y_320__boxed_234_, v_isSilent_boxed_235_, v_logMessage_229_, v_toBind_230_, v_getFileName_231_, v_msgData_232_);
return v_res_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__2(lean_object* v___y_237_, lean_object* v___y_238_, uint8_t v___y_239_, uint8_t v___y_240_, uint8_t v_isSilent_241_, lean_object* v_logMessage_242_, lean_object* v_toBind_243_, lean_object* v_getFileName_244_, lean_object* v_msgData_245_, lean_object* v_inst_246_, lean_object* v_fileMap_247_){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___f_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_248_ = lean_box(v___y_239_);
v___x_249_ = lean_box(v___y_240_);
v___x_250_ = lean_box(v_isSilent_241_);
lean_inc(v_toBind_243_);
v___f_251_ = lean_alloc_closure((void*)(l_Lean_logAt___redArg___lam__1___boxed), 10, 9);
lean_closure_set(v___f_251_, 0, v_fileMap_247_);
lean_closure_set(v___f_251_, 1, v___y_237_);
lean_closure_set(v___f_251_, 2, v___y_238_);
lean_closure_set(v___f_251_, 3, v___x_248_);
lean_closure_set(v___f_251_, 4, v___x_249_);
lean_closure_set(v___f_251_, 5, v___x_250_);
lean_closure_set(v___f_251_, 6, v_logMessage_242_);
lean_closure_set(v___f_251_, 7, v_toBind_243_);
lean_closure_set(v___f_251_, 8, v_getFileName_244_);
v___x_252_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_245_);
v___x_253_ = lean_apply_1(v_inst_246_, v___x_252_);
v___x_254_ = lean_apply_4(v_toBind_243_, lean_box(0), lean_box(0), v___x_253_, v___f_251_);
return v___x_254_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__2___boxed(lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v_isSilent_259_, lean_object* v_logMessage_260_, lean_object* v_toBind_261_, lean_object* v_getFileName_262_, lean_object* v_msgData_263_, lean_object* v_inst_264_, lean_object* v_fileMap_265_){
_start:
{
uint8_t v___y_341__boxed_266_; uint8_t v___y_342__boxed_267_; uint8_t v_isSilent_boxed_268_; lean_object* v_res_269_; 
v___y_341__boxed_266_ = lean_unbox(v___y_257_);
v___y_342__boxed_267_ = lean_unbox(v___y_258_);
v_isSilent_boxed_268_ = lean_unbox(v_isSilent_259_);
v_res_269_ = l_Lean_logAt___redArg___lam__2(v___y_255_, v___y_256_, v___y_341__boxed_266_, v___y_342__boxed_267_, v_isSilent_boxed_268_, v_logMessage_260_, v_toBind_261_, v_getFileName_262_, v_msgData_263_, v_inst_264_, v_fileMap_265_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__3(lean_object* v_ref_270_, uint8_t v___y_271_, uint8_t v___y_272_, uint8_t v_isSilent_273_, lean_object* v_logMessage_274_, lean_object* v_toBind_275_, lean_object* v_getFileName_276_, lean_object* v_msgData_277_, lean_object* v_inst_278_, lean_object* v_toMonadFileMap_279_, lean_object* v_____do__lift_280_){
_start:
{
lean_object* v___y_282_; lean_object* v___y_283_; lean_object* v_ref_289_; lean_object* v___y_291_; lean_object* v___x_294_; 
v_ref_289_ = l_Lean_replaceRef(v_ref_270_, v_____do__lift_280_);
v___x_294_ = l_Lean_Syntax_getPos_x3f(v_ref_289_, v___y_271_);
if (!lean_is_scalar(v___x_294_))
{
lean_object* v_val_296_; 
v_val_296_ = lean_ctor_get(v___x_294_, 0);
lean_inc(v_val_296_);
lean_dec_ref_known(v___x_294_, 1);
v___y_291_ = v_val_296_;
goto v___jp_290_;
}
else
{
lean_object* v___x_295_; 
v___x_295_ = lean_unsigned_to_nat(0u);
v___y_291_ = v___x_295_;
goto v___jp_290_;
}
v___jp_281_:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___f_287_; lean_object* v___x_288_; 
v___x_284_ = lean_box(v___y_271_);
v___x_285_ = lean_box(v___y_272_);
v___x_286_ = lean_box(v_isSilent_273_);
lean_inc(v_toBind_275_);
v___f_287_ = lean_alloc_closure((void*)(l_Lean_logAt___redArg___lam__2___boxed), 11, 10);
lean_closure_set(v___f_287_, 0, v___y_282_);
lean_closure_set(v___f_287_, 1, v___y_283_);
lean_closure_set(v___f_287_, 2, v___x_284_);
lean_closure_set(v___f_287_, 3, v___x_285_);
lean_closure_set(v___f_287_, 4, v___x_286_);
lean_closure_set(v___f_287_, 5, v_logMessage_274_);
lean_closure_set(v___f_287_, 6, v_toBind_275_);
lean_closure_set(v___f_287_, 7, v_getFileName_276_);
lean_closure_set(v___f_287_, 8, v_msgData_277_);
lean_closure_set(v___f_287_, 9, v_inst_278_);
v___x_288_ = lean_apply_4(v_toBind_275_, lean_box(0), lean_box(0), v_toMonadFileMap_279_, v___f_287_);
return v___x_288_;
}
v___jp_290_:
{
lean_object* v___x_292_; 
v___x_292_ = l_Lean_Syntax_getTailPos_x3f(v_ref_289_, v___y_271_);
lean_dec(v_ref_289_);
if (!lean_is_scalar(v___x_292_))
{
lean_object* v_val_293_; 
v_val_293_ = lean_ctor_get(v___x_292_, 0);
lean_inc(v_val_293_);
lean_dec_ref_known(v___x_292_, 1);
v___y_282_ = v___y_291_;
v___y_283_ = v_val_293_;
goto v___jp_281_;
}
else
{
lean_inc(v___y_291_);
v___y_282_ = v___y_291_;
v___y_283_ = v___y_291_;
goto v___jp_281_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__3___boxed(lean_object* v_ref_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v_isSilent_300_, lean_object* v_logMessage_301_, lean_object* v_toBind_302_, lean_object* v_getFileName_303_, lean_object* v_msgData_304_, lean_object* v_inst_305_, lean_object* v_toMonadFileMap_306_, lean_object* v_____do__lift_307_){
_start:
{
uint8_t v___y_369__boxed_308_; uint8_t v___y_370__boxed_309_; uint8_t v_isSilent_boxed_310_; lean_object* v_res_311_; 
v___y_369__boxed_308_ = lean_unbox(v___y_298_);
v___y_370__boxed_309_ = lean_unbox(v___y_299_);
v_isSilent_boxed_310_ = lean_unbox(v_isSilent_300_);
v_res_311_ = l_Lean_logAt___redArg___lam__3(v_ref_297_, v___y_369__boxed_308_, v___y_370__boxed_309_, v_isSilent_boxed_310_, v_logMessage_301_, v_toBind_302_, v_getFileName_303_, v_msgData_304_, v_inst_305_, v_toMonadFileMap_306_, v_____do__lift_307_);
lean_dec(v_____do__lift_307_);
lean_dec(v_ref_297_);
return v_res_311_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__4(lean_object* v_ref_312_, uint8_t v___y_313_, uint8_t v_isSilent_314_, lean_object* v_logMessage_315_, lean_object* v_toBind_316_, lean_object* v_getFileName_317_, lean_object* v_msgData_318_, lean_object* v_inst_319_, lean_object* v_toMonadFileMap_320_, lean_object* v_getRef_321_, uint8_t v_severity_322_, lean_object* v___x_323_, uint8_t v___x_324_, lean_object* v_____do__lift_325_){
_start:
{
uint8_t v___y_327_; uint8_t v___x_333_; uint8_t v___x_334_; 
v___x_333_ = 1;
v___x_334_ = l_Lean_instBEqMessageSeverity_beq(v_severity_322_, v___x_333_);
if (v___x_334_ == 0)
{
lean_dec_ref(v___x_323_);
v___y_327_ = v_severity_322_;
goto v___jp_326_;
}
else
{
lean_object* v___x_335_; lean_object* v___x_336_; uint8_t v___x_337_; 
v___x_335_ = l_Lean_warningAsError;
v___x_336_ = l_Lean_Option_get___redArg(v___x_323_, v_____do__lift_325_, v___x_335_);
v___x_337_ = lean_unbox(v___x_336_);
lean_dec(v___x_336_);
if (v___x_337_ == 0)
{
v___y_327_ = v_severity_322_;
goto v___jp_326_;
}
else
{
v___y_327_ = v___x_324_;
goto v___jp_326_;
}
}
v___jp_326_:
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___f_331_; lean_object* v___x_332_; 
v___x_328_ = lean_box(v___y_313_);
v___x_329_ = lean_box(v___y_327_);
v___x_330_ = lean_box(v_isSilent_314_);
lean_inc(v_toBind_316_);
v___f_331_ = lean_alloc_closure((void*)(l_Lean_logAt___redArg___lam__3___boxed), 11, 10);
lean_closure_set(v___f_331_, 0, v_ref_312_);
lean_closure_set(v___f_331_, 1, v___x_328_);
lean_closure_set(v___f_331_, 2, v___x_329_);
lean_closure_set(v___f_331_, 3, v___x_330_);
lean_closure_set(v___f_331_, 4, v_logMessage_315_);
lean_closure_set(v___f_331_, 5, v_toBind_316_);
lean_closure_set(v___f_331_, 6, v_getFileName_317_);
lean_closure_set(v___f_331_, 7, v_msgData_318_);
lean_closure_set(v___f_331_, 8, v_inst_319_);
lean_closure_set(v___f_331_, 9, v_toMonadFileMap_320_);
v___x_332_ = lean_apply_4(v_toBind_316_, lean_box(0), lean_box(0), v_getRef_321_, v___f_331_);
return v___x_332_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___lam__4___boxed(lean_object* v_ref_338_, lean_object* v___y_339_, lean_object* v_isSilent_340_, lean_object* v_logMessage_341_, lean_object* v_toBind_342_, lean_object* v_getFileName_343_, lean_object* v_msgData_344_, lean_object* v_inst_345_, lean_object* v_toMonadFileMap_346_, lean_object* v_getRef_347_, lean_object* v_severity_348_, lean_object* v___x_349_, lean_object* v___x_350_, lean_object* v_____do__lift_351_){
_start:
{
uint8_t v___y_411__boxed_352_; uint8_t v_isSilent_boxed_353_; uint8_t v_severity_boxed_354_; uint8_t v___x_414__boxed_355_; lean_object* v_res_356_; 
v___y_411__boxed_352_ = lean_unbox(v___y_339_);
v_isSilent_boxed_353_ = lean_unbox(v_isSilent_340_);
v_severity_boxed_354_ = lean_unbox(v_severity_348_);
v___x_414__boxed_355_ = lean_unbox(v___x_350_);
v_res_356_ = l_Lean_logAt___redArg___lam__4(v_ref_338_, v___y_411__boxed_352_, v_isSilent_boxed_353_, v_logMessage_341_, v_toBind_342_, v_getFileName_343_, v_msgData_344_, v_inst_345_, v_toMonadFileMap_346_, v_getRef_347_, v_severity_boxed_354_, v___x_349_, v___x_414__boxed_355_, v_____do__lift_351_);
lean_dec_ref(v_____do__lift_351_);
return v_res_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___redArg(lean_object* v_inst_357_, lean_object* v_inst_358_, lean_object* v_inst_359_, lean_object* v_inst_360_, lean_object* v_ref_361_, lean_object* v_msgData_362_, uint8_t v_severity_363_, uint8_t v_isSilent_364_){
_start:
{
lean_object* v___x_365_; lean_object* v_toApplicative_366_; lean_object* v_toBind_367_; lean_object* v_toMonadFileMap_368_; lean_object* v_getRef_369_; lean_object* v_getFileName_370_; lean_object* v_logMessage_371_; lean_object* v_toPure_372_; uint8_t v___x_373_; uint8_t v___y_375_; uint8_t v___x_383_; 
v___x_365_ = l_Lean_KVMap_instValueBool;
v_toApplicative_366_ = lean_ctor_get(v_inst_357_, 0);
lean_inc_ref(v_toApplicative_366_);
v_toBind_367_ = lean_ctor_get(v_inst_357_, 1);
lean_inc(v_toBind_367_);
lean_dec_ref(v_inst_357_);
v_toMonadFileMap_368_ = lean_ctor_get(v_inst_358_, 0);
lean_inc(v_toMonadFileMap_368_);
v_getRef_369_ = lean_ctor_get(v_inst_358_, 1);
lean_inc(v_getRef_369_);
v_getFileName_370_ = lean_ctor_get(v_inst_358_, 2);
lean_inc(v_getFileName_370_);
v_logMessage_371_ = lean_ctor_get(v_inst_358_, 4);
lean_inc(v_logMessage_371_);
lean_dec_ref(v_inst_358_);
v_toPure_372_ = lean_ctor_get(v_toApplicative_366_, 1);
lean_inc(v_toPure_372_);
lean_dec_ref(v_toApplicative_366_);
v___x_373_ = 2;
v___x_383_ = l_Lean_instBEqMessageSeverity_beq(v_severity_363_, v___x_373_);
if (v___x_383_ == 0)
{
lean_dec(v_toPure_372_);
v___y_375_ = v___x_383_;
goto v___jp_374_;
}
else
{
uint8_t v___x_384_; 
lean_inc_ref(v_msgData_362_);
v___x_384_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_362_);
if (v___x_384_ == 0)
{
lean_dec(v_toPure_372_);
v___y_375_ = v___x_384_;
goto v___jp_374_;
}
else
{
lean_object* v___x_385_; lean_object* v___x_386_; 
lean_dec(v_logMessage_371_);
lean_dec(v_getFileName_370_);
lean_dec(v_getRef_369_);
lean_dec(v_toMonadFileMap_368_);
lean_dec(v_toBind_367_);
lean_dec_ref(v_msgData_362_);
lean_dec(v_ref_361_);
lean_dec_ref(v_inst_360_);
lean_dec(v_inst_359_);
v___x_385_ = lean_box(0);
v___x_386_ = lean_apply_2(v_toPure_372_, lean_box(0), v___x_385_);
return v___x_386_;
}
}
v___jp_374_:
{
lean_object* v_getOptions_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___f_381_; lean_object* v___x_382_; 
v_getOptions_376_ = lean_ctor_get(v_inst_360_, 0);
lean_inc(v_getOptions_376_);
lean_dec_ref(v_inst_360_);
v___x_377_ = lean_box(v___y_375_);
v___x_378_ = lean_box(v_isSilent_364_);
v___x_379_ = lean_box(v_severity_363_);
v___x_380_ = lean_box(v___x_373_);
lean_inc(v_toBind_367_);
v___f_381_ = lean_alloc_closure((void*)(l_Lean_logAt___redArg___lam__4___boxed), 14, 13);
lean_closure_set(v___f_381_, 0, v_ref_361_);
lean_closure_set(v___f_381_, 1, v___x_377_);
lean_closure_set(v___f_381_, 2, v___x_378_);
lean_closure_set(v___f_381_, 3, v_logMessage_371_);
lean_closure_set(v___f_381_, 4, v_toBind_367_);
lean_closure_set(v___f_381_, 5, v_getFileName_370_);
lean_closure_set(v___f_381_, 6, v_msgData_362_);
lean_closure_set(v___f_381_, 7, v_inst_359_);
lean_closure_set(v___f_381_, 8, v_toMonadFileMap_368_);
lean_closure_set(v___f_381_, 9, v_getRef_369_);
lean_closure_set(v___f_381_, 10, v___x_379_);
lean_closure_set(v___f_381_, 11, v___x_365_);
lean_closure_set(v___f_381_, 12, v___x_380_);
v___x_382_ = lean_apply_4(v_toBind_367_, lean_box(0), lean_box(0), v_getOptions_376_, v___f_381_);
return v___x_382_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___redArg___boxed(lean_object* v_inst_387_, lean_object* v_inst_388_, lean_object* v_inst_389_, lean_object* v_inst_390_, lean_object* v_ref_391_, lean_object* v_msgData_392_, lean_object* v_severity_393_, lean_object* v_isSilent_394_){
_start:
{
uint8_t v_severity_boxed_395_; uint8_t v_isSilent_boxed_396_; lean_object* v_res_397_; 
v_severity_boxed_395_ = lean_unbox(v_severity_393_);
v_isSilent_boxed_396_ = lean_unbox(v_isSilent_394_);
v_res_397_ = l_Lean_logAt___redArg(v_inst_387_, v_inst_388_, v_inst_389_, v_inst_390_, v_ref_391_, v_msgData_392_, v_severity_boxed_395_, v_isSilent_boxed_396_);
return v_res_397_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt(lean_object* v_m_398_, lean_object* v_inst_399_, lean_object* v_inst_400_, lean_object* v_inst_401_, lean_object* v_inst_402_, lean_object* v_ref_403_, lean_object* v_msgData_404_, uint8_t v_severity_405_, uint8_t v_isSilent_406_){
_start:
{
lean_object* v___x_407_; 
v___x_407_ = l_Lean_logAt___redArg(v_inst_399_, v_inst_400_, v_inst_401_, v_inst_402_, v_ref_403_, v_msgData_404_, v_severity_405_, v_isSilent_406_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___boxed(lean_object* v_m_408_, lean_object* v_inst_409_, lean_object* v_inst_410_, lean_object* v_inst_411_, lean_object* v_inst_412_, lean_object* v_ref_413_, lean_object* v_msgData_414_, lean_object* v_severity_415_, lean_object* v_isSilent_416_){
_start:
{
uint8_t v_severity_boxed_417_; uint8_t v_isSilent_boxed_418_; lean_object* v_res_419_; 
v_severity_boxed_417_ = lean_unbox(v_severity_415_);
v_isSilent_boxed_418_ = lean_unbox(v_isSilent_416_);
v_res_419_ = l_Lean_logAt(v_m_408_, v_inst_409_, v_inst_410_, v_inst_411_, v_inst_412_, v_ref_413_, v_msgData_414_, v_severity_boxed_417_, v_isSilent_boxed_418_);
return v_res_419_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___redArg(lean_object* v_inst_420_, lean_object* v_inst_421_, lean_object* v_inst_422_, lean_object* v_inst_423_, lean_object* v_ref_424_, lean_object* v_msgData_425_){
_start:
{
uint8_t v___x_426_; uint8_t v___x_427_; lean_object* v___x_428_; 
v___x_426_ = 2;
v___x_427_ = 0;
v___x_428_ = l_Lean_logAt___redArg(v_inst_420_, v_inst_421_, v_inst_422_, v_inst_423_, v_ref_424_, v_msgData_425_, v___x_426_, v___x_427_);
return v___x_428_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt(lean_object* v_m_429_, lean_object* v_inst_430_, lean_object* v_inst_431_, lean_object* v_inst_432_, lean_object* v_inst_433_, lean_object* v_ref_434_, lean_object* v_msgData_435_){
_start:
{
lean_object* v___x_436_; 
v___x_436_ = l_Lean_logErrorAt___redArg(v_inst_430_, v_inst_431_, v_inst_432_, v_inst_433_, v_ref_434_, v_msgData_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_logNamedErrorAt___redArg(lean_object* v_inst_437_, lean_object* v_inst_438_, lean_object* v_inst_439_, lean_object* v_inst_440_, lean_object* v_ref_441_, lean_object* v_name_442_, lean_object* v_msgData_443_){
_start:
{
lean_object* v___x_444_; uint8_t v___x_445_; uint8_t v___x_446_; lean_object* v___x_447_; 
v___x_444_ = l_Lean_MessageData_tagWithErrorName(v_msgData_443_, v_name_442_);
v___x_445_ = 2;
v___x_446_ = 0;
v___x_447_ = l_Lean_logAt___redArg(v_inst_437_, v_inst_438_, v_inst_439_, v_inst_440_, v_ref_441_, v___x_444_, v___x_445_, v___x_446_);
return v___x_447_;
}
}
LEAN_EXPORT lean_object* l_Lean_logNamedErrorAt(lean_object* v_m_448_, lean_object* v_inst_449_, lean_object* v_inst_450_, lean_object* v_inst_451_, lean_object* v_inst_452_, lean_object* v_ref_453_, lean_object* v_name_454_, lean_object* v_msgData_455_){
_start:
{
lean_object* v___x_456_; 
v___x_456_ = l_Lean_logNamedErrorAt___redArg(v_inst_449_, v_inst_450_, v_inst_451_, v_inst_452_, v_ref_453_, v_name_454_, v_msgData_455_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___redArg(lean_object* v_inst_457_, lean_object* v_inst_458_, lean_object* v_inst_459_, lean_object* v_inst_460_, lean_object* v_ref_461_, lean_object* v_msgData_462_){
_start:
{
uint8_t v___x_463_; uint8_t v___x_464_; lean_object* v___x_465_; 
v___x_463_ = 1;
v___x_464_ = 0;
v___x_465_ = l_Lean_logAt___redArg(v_inst_457_, v_inst_458_, v_inst_459_, v_inst_460_, v_ref_461_, v_msgData_462_, v___x_463_, v___x_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt(lean_object* v_m_466_, lean_object* v_inst_467_, lean_object* v_inst_468_, lean_object* v_inst_469_, lean_object* v_inst_470_, lean_object* v_ref_471_, lean_object* v_msgData_472_){
_start:
{
lean_object* v___x_473_; 
v___x_473_ = l_Lean_logWarningAt___redArg(v_inst_467_, v_inst_468_, v_inst_469_, v_inst_470_, v_ref_471_, v_msgData_472_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_logNamedWarningAt___redArg(lean_object* v_inst_474_, lean_object* v_inst_475_, lean_object* v_inst_476_, lean_object* v_inst_477_, lean_object* v_ref_478_, lean_object* v_name_479_, lean_object* v_msgData_480_){
_start:
{
lean_object* v___x_481_; uint8_t v___x_482_; uint8_t v___x_483_; lean_object* v___x_484_; 
v___x_481_ = l_Lean_MessageData_tagWithErrorName(v_msgData_480_, v_name_479_);
v___x_482_ = 1;
v___x_483_ = 0;
v___x_484_ = l_Lean_logAt___redArg(v_inst_474_, v_inst_475_, v_inst_476_, v_inst_477_, v_ref_478_, v___x_481_, v___x_482_, v___x_483_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l_Lean_logNamedWarningAt(lean_object* v_m_485_, lean_object* v_inst_486_, lean_object* v_inst_487_, lean_object* v_inst_488_, lean_object* v_inst_489_, lean_object* v_ref_490_, lean_object* v_name_491_, lean_object* v_msgData_492_){
_start:
{
lean_object* v___x_493_; 
v___x_493_ = l_Lean_logNamedWarningAt___redArg(v_inst_486_, v_inst_487_, v_inst_488_, v_inst_489_, v_ref_490_, v_name_491_, v_msgData_492_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l_Lean_logInfoAt___redArg(lean_object* v_inst_494_, lean_object* v_inst_495_, lean_object* v_inst_496_, lean_object* v_inst_497_, lean_object* v_ref_498_, lean_object* v_msgData_499_){
_start:
{
uint8_t v___x_500_; uint8_t v___x_501_; lean_object* v___x_502_; 
v___x_500_ = 0;
v___x_501_ = 0;
v___x_502_ = l_Lean_logAt___redArg(v_inst_494_, v_inst_495_, v_inst_496_, v_inst_497_, v_ref_498_, v_msgData_499_, v___x_500_, v___x_501_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_Lean_logInfoAt(lean_object* v_m_503_, lean_object* v_inst_504_, lean_object* v_inst_505_, lean_object* v_inst_506_, lean_object* v_inst_507_, lean_object* v_ref_508_, lean_object* v_msgData_509_){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = l_Lean_logInfoAt___redArg(v_inst_504_, v_inst_505_, v_inst_506_, v_inst_507_, v_ref_508_, v_msgData_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___redArg___lam__0(lean_object* v_inst_511_, lean_object* v_inst_512_, lean_object* v_inst_513_, lean_object* v_inst_514_, lean_object* v_msgData_515_, uint8_t v_severity_516_, uint8_t v_isSilent_517_, lean_object* v_ref_518_){
_start:
{
lean_object* v___x_519_; 
v___x_519_ = l_Lean_logAt___redArg(v_inst_511_, v_inst_512_, v_inst_513_, v_inst_514_, v_ref_518_, v_msgData_515_, v_severity_516_, v_isSilent_517_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___redArg___lam__0___boxed(lean_object* v_inst_520_, lean_object* v_inst_521_, lean_object* v_inst_522_, lean_object* v_inst_523_, lean_object* v_msgData_524_, lean_object* v_severity_525_, lean_object* v_isSilent_526_, lean_object* v_ref_527_){
_start:
{
uint8_t v_severity_boxed_528_; uint8_t v_isSilent_boxed_529_; lean_object* v_res_530_; 
v_severity_boxed_528_ = lean_unbox(v_severity_525_);
v_isSilent_boxed_529_ = lean_unbox(v_isSilent_526_);
v_res_530_ = l_Lean_log___redArg___lam__0(v_inst_520_, v_inst_521_, v_inst_522_, v_inst_523_, v_msgData_524_, v_severity_boxed_528_, v_isSilent_boxed_529_, v_ref_527_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___redArg(lean_object* v_inst_531_, lean_object* v_inst_532_, lean_object* v_inst_533_, lean_object* v_inst_534_, lean_object* v_msgData_535_, uint8_t v_severity_536_, uint8_t v_isSilent_537_){
_start:
{
lean_object* v_toBind_538_; lean_object* v_getRef_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___f_542_; lean_object* v___x_543_; 
v_toBind_538_ = lean_ctor_get(v_inst_531_, 1);
lean_inc(v_toBind_538_);
v_getRef_539_ = lean_ctor_get(v_inst_532_, 1);
lean_inc(v_getRef_539_);
v___x_540_ = lean_box(v_severity_536_);
v___x_541_ = lean_box(v_isSilent_537_);
v___f_542_ = lean_alloc_closure((void*)(l_Lean_log___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_542_, 0, v_inst_531_);
lean_closure_set(v___f_542_, 1, v_inst_532_);
lean_closure_set(v___f_542_, 2, v_inst_533_);
lean_closure_set(v___f_542_, 3, v_inst_534_);
lean_closure_set(v___f_542_, 4, v_msgData_535_);
lean_closure_set(v___f_542_, 5, v___x_540_);
lean_closure_set(v___f_542_, 6, v___x_541_);
v___x_543_ = lean_apply_4(v_toBind_538_, lean_box(0), lean_box(0), v_getRef_539_, v___f_542_);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___redArg___boxed(lean_object* v_inst_544_, lean_object* v_inst_545_, lean_object* v_inst_546_, lean_object* v_inst_547_, lean_object* v_msgData_548_, lean_object* v_severity_549_, lean_object* v_isSilent_550_){
_start:
{
uint8_t v_severity_boxed_551_; uint8_t v_isSilent_boxed_552_; lean_object* v_res_553_; 
v_severity_boxed_551_ = lean_unbox(v_severity_549_);
v_isSilent_boxed_552_ = lean_unbox(v_isSilent_550_);
v_res_553_ = l_Lean_log___redArg(v_inst_544_, v_inst_545_, v_inst_546_, v_inst_547_, v_msgData_548_, v_severity_boxed_551_, v_isSilent_boxed_552_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l_Lean_log(lean_object* v_m_554_, lean_object* v_inst_555_, lean_object* v_inst_556_, lean_object* v_inst_557_, lean_object* v_inst_558_, lean_object* v_msgData_559_, uint8_t v_severity_560_, uint8_t v_isSilent_561_){
_start:
{
lean_object* v___x_562_; 
v___x_562_ = l_Lean_log___redArg(v_inst_555_, v_inst_556_, v_inst_557_, v_inst_558_, v_msgData_559_, v_severity_560_, v_isSilent_561_);
return v___x_562_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___boxed(lean_object* v_m_563_, lean_object* v_inst_564_, lean_object* v_inst_565_, lean_object* v_inst_566_, lean_object* v_inst_567_, lean_object* v_msgData_568_, lean_object* v_severity_569_, lean_object* v_isSilent_570_){
_start:
{
uint8_t v_severity_boxed_571_; uint8_t v_isSilent_boxed_572_; lean_object* v_res_573_; 
v_severity_boxed_571_ = lean_unbox(v_severity_569_);
v_isSilent_boxed_572_ = lean_unbox(v_isSilent_570_);
v_res_573_ = l_Lean_log(v_m_563_, v_inst_564_, v_inst_565_, v_inst_566_, v_inst_567_, v_msgData_568_, v_severity_boxed_571_, v_isSilent_boxed_572_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___redArg(lean_object* v_inst_574_, lean_object* v_inst_575_, lean_object* v_inst_576_, lean_object* v_inst_577_, lean_object* v_msgData_578_){
_start:
{
uint8_t v___x_579_; uint8_t v___x_580_; lean_object* v___x_581_; 
v___x_579_ = 2;
v___x_580_ = 0;
v___x_581_ = l_Lean_log___redArg(v_inst_574_, v_inst_575_, v_inst_576_, v_inst_577_, v_msgData_578_, v___x_579_, v___x_580_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError(lean_object* v_m_582_, lean_object* v_inst_583_, lean_object* v_inst_584_, lean_object* v_inst_585_, lean_object* v_inst_586_, lean_object* v_msgData_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l_Lean_logError___redArg(v_inst_583_, v_inst_584_, v_inst_585_, v_inst_586_, v_msgData_587_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l_Lean_logNamedError___redArg(lean_object* v_inst_589_, lean_object* v_inst_590_, lean_object* v_inst_591_, lean_object* v_inst_592_, lean_object* v_name_593_, lean_object* v_msgData_594_){
_start:
{
lean_object* v___x_595_; uint8_t v___x_596_; uint8_t v___x_597_; lean_object* v___x_598_; 
v___x_595_ = l_Lean_MessageData_tagWithErrorName(v_msgData_594_, v_name_593_);
v___x_596_ = 2;
v___x_597_ = 0;
v___x_598_ = l_Lean_log___redArg(v_inst_589_, v_inst_590_, v_inst_591_, v_inst_592_, v___x_595_, v___x_596_, v___x_597_);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l_Lean_logNamedError(lean_object* v_m_599_, lean_object* v_inst_600_, lean_object* v_inst_601_, lean_object* v_inst_602_, lean_object* v_inst_603_, lean_object* v_name_604_, lean_object* v_msgData_605_){
_start:
{
lean_object* v___x_606_; 
v___x_606_ = l_Lean_logNamedError___redArg(v_inst_600_, v_inst_601_, v_inst_602_, v_inst_603_, v_name_604_, v_msgData_605_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___redArg(lean_object* v_inst_607_, lean_object* v_inst_608_, lean_object* v_inst_609_, lean_object* v_inst_610_, lean_object* v_msgData_611_){
_start:
{
uint8_t v___x_612_; uint8_t v___x_613_; lean_object* v___x_614_; 
v___x_612_ = 1;
v___x_613_ = 0;
v___x_614_ = l_Lean_log___redArg(v_inst_607_, v_inst_608_, v_inst_609_, v_inst_610_, v_msgData_611_, v___x_612_, v___x_613_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning(lean_object* v_m_615_, lean_object* v_inst_616_, lean_object* v_inst_617_, lean_object* v_inst_618_, lean_object* v_inst_619_, lean_object* v_msgData_620_){
_start:
{
lean_object* v___x_621_; 
v___x_621_ = l_Lean_logWarning___redArg(v_inst_616_, v_inst_617_, v_inst_618_, v_inst_619_, v_msgData_620_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_Lean_logNamedWarning___redArg(lean_object* v_inst_622_, lean_object* v_inst_623_, lean_object* v_inst_624_, lean_object* v_inst_625_, lean_object* v_name_626_, lean_object* v_msgData_627_){
_start:
{
lean_object* v___x_628_; uint8_t v___x_629_; uint8_t v___x_630_; lean_object* v___x_631_; 
v___x_628_ = l_Lean_MessageData_tagWithErrorName(v_msgData_627_, v_name_626_);
v___x_629_ = 1;
v___x_630_ = 0;
v___x_631_ = l_Lean_log___redArg(v_inst_622_, v_inst_623_, v_inst_624_, v_inst_625_, v___x_628_, v___x_629_, v___x_630_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_logNamedWarning(lean_object* v_m_632_, lean_object* v_inst_633_, lean_object* v_inst_634_, lean_object* v_inst_635_, lean_object* v_inst_636_, lean_object* v_name_637_, lean_object* v_msgData_638_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = l_Lean_logNamedWarning___redArg(v_inst_633_, v_inst_634_, v_inst_635_, v_inst_636_, v_name_637_, v_msgData_638_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_logInfo___redArg(lean_object* v_inst_640_, lean_object* v_inst_641_, lean_object* v_inst_642_, lean_object* v_inst_643_, lean_object* v_msgData_644_){
_start:
{
uint8_t v___x_645_; uint8_t v___x_646_; lean_object* v___x_647_; 
v___x_645_ = 0;
v___x_646_ = 0;
v___x_647_ = l_Lean_log___redArg(v_inst_640_, v_inst_641_, v_inst_642_, v_inst_643_, v_msgData_644_, v___x_645_, v___x_646_);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l_Lean_logInfo(lean_object* v_m_648_, lean_object* v_inst_649_, lean_object* v_inst_650_, lean_object* v_inst_651_, lean_object* v_inst_652_, lean_object* v_msgData_653_){
_start:
{
lean_object* v___x_654_; 
v___x_654_ = l_Lean_logInfo___redArg(v_inst_649_, v_inst_650_, v_inst_651_, v_inst_652_, v_msgData_653_);
return v___x_654_;
}
}
static lean_object* _init_l_Lean_logUnknownDecl___redArg___closed__1(void){
_start:
{
lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_656_ = ((lean_object*)(l_Lean_logUnknownDecl___redArg___closed__0));
v___x_657_ = l_Lean_stringToMessageData(v___x_656_);
return v___x_657_;
}
}
static lean_object* _init_l_Lean_logUnknownDecl___redArg___closed__3(void){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_659_ = ((lean_object*)(l_Lean_logUnknownDecl___redArg___closed__2));
v___x_660_ = l_Lean_stringToMessageData(v___x_659_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_logUnknownDecl___redArg(lean_object* v_inst_661_, lean_object* v_inst_662_, lean_object* v_inst_663_, lean_object* v_inst_664_, lean_object* v_declName_665_){
_start:
{
lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_666_ = lean_obj_once(&l_Lean_logUnknownDecl___redArg___closed__1, &l_Lean_logUnknownDecl___redArg___closed__1_once, _init_l_Lean_logUnknownDecl___redArg___closed__1);
v___x_667_ = l_Lean_MessageData_ofName(v_declName_665_);
v___x_668_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_668_, 0, v___x_666_);
lean_ctor_set(v___x_668_, 1, v___x_667_);
v___x_669_ = lean_obj_once(&l_Lean_logUnknownDecl___redArg___closed__3, &l_Lean_logUnknownDecl___redArg___closed__3_once, _init_l_Lean_logUnknownDecl___redArg___closed__3);
v___x_670_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_670_, 0, v___x_668_);
lean_ctor_set(v___x_670_, 1, v___x_669_);
v___x_671_ = l_Lean_logError___redArg(v_inst_661_, v_inst_662_, v_inst_663_, v_inst_664_, v___x_670_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_logUnknownDecl(lean_object* v_m_672_, lean_object* v_inst_673_, lean_object* v_inst_674_, lean_object* v_inst_675_, lean_object* v_inst_676_, lean_object* v_declName_677_){
_start:
{
lean_object* v___x_678_; 
v___x_678_ = l_Lean_logUnknownDecl___redArg(v_inst_673_, v_inst_674_, v_inst_675_, v_inst_676_, v_declName_677_);
return v___x_678_;
}
}
lean_object* runtime_initialize_Lean_ErrorExplanation(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Log(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_ErrorExplanation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Log_0__Lean_initFn_00___x40_Lean_Log_3265821404____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_warningAsError = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_warningAsError);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Log(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_ErrorExplanation(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Log(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_ErrorExplanation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Log(builtin);
}
#ifdef __cplusplus
}
#endif
