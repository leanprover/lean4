// Lean compiler output
// Module: Lake.Config.Artifact
// Imports: public import Lake.Build.Trace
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
lean_object* lean_nat_to_int(lean_object*);
extern uint64_t l_Lake_Hash_nil;
lean_object* l_Lake_instReprHash_repr___redArg(uint64_t);
lean_object* l_String_quote(lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_IO_FS_instReprSystemTime_repr___redArg(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_Hash_ofHex_x3f(lean_object*);
lean_object* l_Lake_lowerHexUInt64(uint64_t);
static const lean_string_object l_Lake_artifactPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lake_artifactPath___closed__0 = (const lean_object*)&l_Lake_artifactPath___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_artifactPath(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_artifactPath___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_instInhabitedArtifactDescr_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "art"};
static const lean_object* l_Lake_instInhabitedArtifactDescr_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedArtifactDescr_default___closed__0_value;
static lean_once_cell_t l_Lake_instInhabitedArtifactDescr_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedArtifactDescr_default___closed__1;
LEAN_EXPORT lean_object* l_Lake_instInhabitedArtifactDescr_default;
LEAN_EXPORT lean_object* l_Lake_instInhabitedArtifactDescr;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lake_instReprArtifactDescr_repr_spec__0(lean_object*);
static const lean_string_object l_Lake_instReprArtifactDescr_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__0 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__0_value;
static const lean_string_object l_Lake_instReprArtifactDescr_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hash"};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__1 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lake_instReprArtifactDescr_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__1_value)}};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__2 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lake_instReprArtifactDescr_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__2_value)}};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__3 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__3_value;
static const lean_string_object l_Lake_instReprArtifactDescr_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__4 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lake_instReprArtifactDescr_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__4_value)}};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__5 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lake_instReprArtifactDescr_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__3_value),((lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__5_value)}};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__6 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lake_instReprArtifactDescr_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__7;
static const lean_string_object l_Lake_instReprArtifactDescr_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__8 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lake_instReprArtifactDescr_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__8_value)}};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__9 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__9_value;
static const lean_string_object l_Lake_instReprArtifactDescr_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ext"};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__10 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lake_instReprArtifactDescr_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__10_value)}};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__11 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__11_value;
static lean_once_cell_t l_Lake_instReprArtifactDescr_repr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__12;
static const lean_string_object l_Lake_instReprArtifactDescr_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__13 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__13_value;
static lean_once_cell_t l_Lake_instReprArtifactDescr_repr___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__14;
static lean_once_cell_t l_Lake_instReprArtifactDescr_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__15;
static const lean_ctor_object l_Lake_instReprArtifactDescr_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__0_value)}};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__16 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__16_value;
static const lean_ctor_object l_Lake_instReprArtifactDescr_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__13_value)}};
static const lean_object* l_Lake_instReprArtifactDescr_repr___redArg___closed__17 = (const lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__17_value;
LEAN_EXPORT lean_object* l_Lake_instReprArtifactDescr_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprArtifactDescr_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprArtifactDescr_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprArtifactDescr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprArtifactDescr_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprArtifactDescr___closed__0 = (const lean_object*)&l_Lake_instReprArtifactDescr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprArtifactDescr = (const lean_object*)&l_Lake_instReprArtifactDescr___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_artifactWithExt(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_artifactWithExt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_relPath(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_relPath___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_instToString___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_instToString___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_ArtifactDescr_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ArtifactDescr_instToString___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ArtifactDescr_instToString___closed__0 = (const lean_object*)&l_Lake_ArtifactDescr_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_ArtifactDescr_instToString = (const lean_object*)&l_Lake_ArtifactDescr_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_instToJson___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_instToJson___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_ArtifactDescr_instToJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ArtifactDescr_instToJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ArtifactDescr_instToJson___closed__0 = (const lean_object*)&l_Lake_ArtifactDescr_instToJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_ArtifactDescr_instToJson = (const lean_object*)&l_Lake_ArtifactDescr_instToJson___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ArtifactDescr_ofFilePath_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ArtifactDescr_ofFilePath_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_ArtifactDescr_ofFilePath_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "expected artifact file name to be a content hash"};
static const lean_object* l_Lake_ArtifactDescr_ofFilePath_x3f___closed__0 = (const lean_object*)&l_Lake_ArtifactDescr_ofFilePath_x3f___closed__0_value;
static const lean_ctor_object l_Lake_ArtifactDescr_ofFilePath_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_ArtifactDescr_ofFilePath_x3f___closed__0_value)}};
static const lean_object* l_Lake_ArtifactDescr_ofFilePath_x3f___closed__1 = (const lean_object*)&l_Lake_ArtifactDescr_ofFilePath_x3f___closed__1_value;
static const lean_string_object l_Lake_ArtifactDescr_ofFilePath_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_ArtifactDescr_ofFilePath_x3f___closed__2 = (const lean_object*)&l_Lake_ArtifactDescr_ofFilePath_x3f___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lake_ArtifactDescr_ofFilePath_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_ofFilePath_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ArtifactDescr_ofFilePath_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ArtifactDescr_ofFilePath_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_ArtifactDescr_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "artifact in unexpected JSON format: "};
static const lean_object* l_Lake_ArtifactDescr_fromJson_x3f___closed__0 = (const lean_object*)&l_Lake_ArtifactDescr_fromJson_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_ArtifactDescr_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lake_ArtifactDescr_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ArtifactDescr_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ArtifactDescr_instFromJson___closed__0 = (const lean_object*)&l_Lake_ArtifactDescr_instFromJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_ArtifactDescr_instFromJson = (const lean_object*)&l_Lake_ArtifactDescr_instFromJson___closed__0_value;
static lean_once_cell_t l_Lake_instInhabitedArtifact_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedArtifact_default___closed__0;
static lean_once_cell_t l_Lake_instInhabitedArtifact_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedArtifact_default___closed__1;
static lean_once_cell_t l_Lake_instInhabitedArtifact_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedArtifact_default___closed__2;
LEAN_EXPORT lean_object* l_Lake_instInhabitedArtifact_default;
LEAN_EXPORT lean_object* l_Lake_instInhabitedArtifact;
static const lean_string_object l_Lake_instReprArtifact_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "descr"};
static const lean_object* l_Lake_instReprArtifact_repr___redArg___closed__0 = (const lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lake_instReprArtifact_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__0_value)}};
static const lean_object* l_Lake_instReprArtifact_repr___redArg___closed__1 = (const lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lake_instReprArtifact_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__1_value)}};
static const lean_object* l_Lake_instReprArtifact_repr___redArg___closed__2 = (const lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lake_instReprArtifact_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__2_value),((lean_object*)&l_Lake_instReprArtifactDescr_repr___redArg___closed__5_value)}};
static const lean_object* l_Lake_instReprArtifact_repr___redArg___closed__3 = (const lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lake_instReprArtifact_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprArtifact_repr___redArg___closed__4;
static const lean_string_object l_Lake_instReprArtifact_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "path"};
static const lean_object* l_Lake_instReprArtifact_repr___redArg___closed__5 = (const lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lake_instReprArtifact_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__5_value)}};
static const lean_object* l_Lake_instReprArtifact_repr___redArg___closed__6 = (const lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__6_value;
static const lean_string_object l_Lake_instReprArtifact_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "FilePath.mk "};
static const lean_object* l_Lake_instReprArtifact_repr___redArg___closed__7 = (const lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__7_value;
static const lean_ctor_object l_Lake_instReprArtifact_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__7_value)}};
static const lean_object* l_Lake_instReprArtifact_repr___redArg___closed__8 = (const lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__8_value;
static const lean_string_object l_Lake_instReprArtifact_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lake_instReprArtifact_repr___redArg___closed__9 = (const lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__9_value;
static const lean_ctor_object l_Lake_instReprArtifact_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__9_value)}};
static const lean_object* l_Lake_instReprArtifact_repr___redArg___closed__10 = (const lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__10_value;
static const lean_string_object l_Lake_instReprArtifact_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "mtime"};
static const lean_object* l_Lake_instReprArtifact_repr___redArg___closed__11 = (const lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__11_value;
static const lean_ctor_object l_Lake_instReprArtifact_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__11_value)}};
static const lean_object* l_Lake_instReprArtifact_repr___redArg___closed__12 = (const lean_object*)&l_Lake_instReprArtifact_repr___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Lake_instReprArtifact_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprArtifact_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprArtifact_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprArtifact___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprArtifact_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprArtifact___closed__0 = (const lean_object*)&l_Lake_instReprArtifact___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprArtifact = (const lean_object*)&l_Lake_instReprArtifact___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Artifact_withName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Artifact_useLocalFile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Artifact_trace(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Artifact_trace___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_artifactPath(uint64_t v_contentHash_2_, lean_object* v_ext_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; uint8_t v___x_6_; 
v___x_4_ = lean_string_utf8_byte_size(v_ext_3_);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_nat_dec_eq(v___x_4_, v___x_5_);
if (v___x_6_ == 0)
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_7_ = l_Lake_lowerHexUInt64(v_contentHash_2_);
v___x_8_ = ((lean_object*)(l_Lake_artifactPath___closed__0));
v___x_9_ = lean_string_append(v___x_7_, v___x_8_);
v___x_10_ = lean_string_append(v___x_9_, v_ext_3_);
return v___x_10_;
}
else
{
lean_object* v___x_11_; 
v___x_11_ = l_Lake_lowerHexUInt64(v_contentHash_2_);
return v___x_11_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_artifactPath___boxed(lean_object* v_contentHash_12_, lean_object* v_ext_13_){
_start:
{
uint64_t v_contentHash_boxed_14_; lean_object* v_res_15_; 
v_contentHash_boxed_14_ = lean_unbox_uint64(v_contentHash_12_);
lean_dec_ref(v_contentHash_12_);
v_res_15_ = l_Lake_artifactPath(v_contentHash_boxed_14_, v_ext_13_);
lean_dec_ref(v_ext_13_);
return v_res_15_;
}
}
static lean_object* _init_l_Lake_instInhabitedArtifactDescr_default___closed__1(void){
_start:
{
lean_object* v___x_17_; uint64_t v___x_18_; lean_object* v___x_19_; 
v___x_17_ = ((lean_object*)(l_Lake_instInhabitedArtifactDescr_default___closed__0));
v___x_18_ = l_Lake_Hash_nil;
v___x_19_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_19_, 0, v___x_17_);
lean_ctor_set_uint64(v___x_19_, sizeof(void*)*1, v___x_18_);
return v___x_19_;
}
}
static lean_object* _init_l_Lake_instInhabitedArtifactDescr_default(void){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = lean_obj_once(&l_Lake_instInhabitedArtifactDescr_default___closed__1, &l_Lake_instInhabitedArtifactDescr_default___closed__1_once, _init_l_Lake_instInhabitedArtifactDescr_default___closed__1);
return v___x_20_;
}
}
static lean_object* _init_l_Lake_instInhabitedArtifactDescr(void){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = l_Lake_instInhabitedArtifactDescr_default;
return v___x_21_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lake_instReprArtifactDescr_repr_spec__0(lean_object* v_a_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = lean_nat_to_int(v_a_22_);
return v___x_23_;
}
}
static lean_object* _init_l_Lake_instReprArtifactDescr_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_37_ = lean_unsigned_to_nat(8u);
v___x_38_ = lean_nat_to_int(v___x_37_);
return v___x_38_;
}
}
static lean_object* _init_l_Lake_instReprArtifactDescr_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = lean_unsigned_to_nat(7u);
v___x_46_ = lean_nat_to_int(v___x_45_);
return v___x_46_;
}
}
static lean_object* _init_l_Lake_instReprArtifactDescr_repr___redArg___closed__14(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_48_ = ((lean_object*)(l_Lake_instReprArtifactDescr_repr___redArg___closed__0));
v___x_49_ = lean_string_length(v___x_48_);
return v___x_49_;
}
}
static lean_object* _init_l_Lake_instReprArtifactDescr_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_50_ = lean_obj_once(&l_Lake_instReprArtifactDescr_repr___redArg___closed__14, &l_Lake_instReprArtifactDescr_repr___redArg___closed__14_once, _init_l_Lake_instReprArtifactDescr_repr___redArg___closed__14);
v___x_51_ = lean_nat_to_int(v___x_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprArtifactDescr_repr___redArg(lean_object* v_x_56_){
_start:
{
uint64_t v_hash_57_; lean_object* v_ext_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; uint8_t v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v_hash_57_ = lean_ctor_get_uint64(v_x_56_, sizeof(void*)*1);
v_ext_58_ = lean_ctor_get(v_x_56_, 0);
lean_inc_ref(v_ext_58_);
lean_dec_ref(v_x_56_);
v___x_59_ = ((lean_object*)(l_Lake_instReprArtifactDescr_repr___redArg___closed__5));
v___x_60_ = ((lean_object*)(l_Lake_instReprArtifactDescr_repr___redArg___closed__6));
v___x_61_ = lean_obj_once(&l_Lake_instReprArtifactDescr_repr___redArg___closed__7, &l_Lake_instReprArtifactDescr_repr___redArg___closed__7_once, _init_l_Lake_instReprArtifactDescr_repr___redArg___closed__7);
v___x_62_ = l_Lake_instReprHash_repr___redArg(v_hash_57_);
v___x_63_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_63_, 0, v___x_61_);
lean_ctor_set(v___x_63_, 1, v___x_62_);
v___x_64_ = 0;
v___x_65_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_65_, 0, v___x_63_);
lean_ctor_set_uint8(v___x_65_, sizeof(void*)*1, v___x_64_);
v___x_66_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_66_, 0, v___x_60_);
lean_ctor_set(v___x_66_, 1, v___x_65_);
v___x_67_ = ((lean_object*)(l_Lake_instReprArtifactDescr_repr___redArg___closed__9));
v___x_68_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_68_, 0, v___x_66_);
lean_ctor_set(v___x_68_, 1, v___x_67_);
v___x_69_ = lean_box(1);
v___x_70_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_70_, 0, v___x_68_);
lean_ctor_set(v___x_70_, 1, v___x_69_);
v___x_71_ = ((lean_object*)(l_Lake_instReprArtifactDescr_repr___redArg___closed__11));
v___x_72_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_72_, 0, v___x_70_);
lean_ctor_set(v___x_72_, 1, v___x_71_);
v___x_73_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_73_, 0, v___x_72_);
lean_ctor_set(v___x_73_, 1, v___x_59_);
v___x_74_ = lean_obj_once(&l_Lake_instReprArtifactDescr_repr___redArg___closed__12, &l_Lake_instReprArtifactDescr_repr___redArg___closed__12_once, _init_l_Lake_instReprArtifactDescr_repr___redArg___closed__12);
v___x_75_ = l_String_quote(v_ext_58_);
v___x_76_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
v___x_77_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_77_, 0, v___x_74_);
lean_ctor_set(v___x_77_, 1, v___x_76_);
v___x_78_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_78_, 0, v___x_77_);
lean_ctor_set_uint8(v___x_78_, sizeof(void*)*1, v___x_64_);
v___x_79_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_79_, 0, v___x_73_);
lean_ctor_set(v___x_79_, 1, v___x_78_);
v___x_80_ = lean_obj_once(&l_Lake_instReprArtifactDescr_repr___redArg___closed__15, &l_Lake_instReprArtifactDescr_repr___redArg___closed__15_once, _init_l_Lake_instReprArtifactDescr_repr___redArg___closed__15);
v___x_81_ = ((lean_object*)(l_Lake_instReprArtifactDescr_repr___redArg___closed__16));
v___x_82_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
lean_ctor_set(v___x_82_, 1, v___x_79_);
v___x_83_ = ((lean_object*)(l_Lake_instReprArtifactDescr_repr___redArg___closed__17));
v___x_84_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_84_, 0, v___x_82_);
lean_ctor_set(v___x_84_, 1, v___x_83_);
v___x_85_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_85_, 0, v___x_80_);
lean_ctor_set(v___x_85_, 1, v___x_84_);
v___x_86_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_86_, 0, v___x_85_);
lean_ctor_set_uint8(v___x_86_, sizeof(void*)*1, v___x_64_);
return v___x_86_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprArtifactDescr_repr(lean_object* v_x_87_, lean_object* v_prec_88_){
_start:
{
lean_object* v___x_89_; 
v___x_89_ = l_Lake_instReprArtifactDescr_repr___redArg(v_x_87_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprArtifactDescr_repr___boxed(lean_object* v_x_90_, lean_object* v_prec_91_){
_start:
{
lean_object* v_res_92_; 
v_res_92_ = l_Lake_instReprArtifactDescr_repr(v_x_90_, v_prec_91_);
lean_dec(v_prec_91_);
return v_res_92_;
}
}
LEAN_EXPORT lean_object* l_Lake_artifactWithExt(uint64_t v_contentHash_95_, lean_object* v_ext_96_){
_start:
{
lean_object* v___x_97_; 
v___x_97_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_97_, 0, v_ext_96_);
lean_ctor_set_uint64(v___x_97_, sizeof(void*)*1, v_contentHash_95_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l_Lake_artifactWithExt___boxed(lean_object* v_contentHash_98_, lean_object* v_ext_99_){
_start:
{
uint64_t v_contentHash_boxed_100_; lean_object* v_res_101_; 
v_contentHash_boxed_100_ = lean_unbox_uint64(v_contentHash_98_);
lean_dec_ref(v_contentHash_98_);
v_res_101_ = l_Lake_artifactWithExt(v_contentHash_boxed_100_, v_ext_99_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_relPath(lean_object* v_self_102_){
_start:
{
uint64_t v_hash_103_; lean_object* v_ext_104_; lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v___x_107_; 
v_hash_103_ = lean_ctor_get_uint64(v_self_102_, sizeof(void*)*1);
v_ext_104_ = lean_ctor_get(v_self_102_, 0);
v___x_105_ = lean_string_utf8_byte_size(v_ext_104_);
v___x_106_ = lean_unsigned_to_nat(0u);
v___x_107_ = lean_nat_dec_eq(v___x_105_, v___x_106_);
if (v___x_107_ == 0)
{
lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_108_ = l_Lake_lowerHexUInt64(v_hash_103_);
v___x_109_ = ((lean_object*)(l_Lake_artifactPath___closed__0));
v___x_110_ = lean_string_append(v___x_108_, v___x_109_);
v___x_111_ = lean_string_append(v___x_110_, v_ext_104_);
return v___x_111_;
}
else
{
lean_object* v___x_112_; 
v___x_112_ = l_Lake_lowerHexUInt64(v_hash_103_);
return v___x_112_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_relPath___boxed(lean_object* v_self_113_){
_start:
{
lean_object* v_res_114_; 
v_res_114_ = l_Lake_ArtifactDescr_relPath(v_self_113_);
lean_dec_ref(v_self_113_);
return v_res_114_;
}
}
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_instToString___lam__0(lean_object* v_x_115_){
_start:
{
uint64_t v_hash_116_; lean_object* v_ext_117_; lean_object* v___x_118_; lean_object* v___x_119_; uint8_t v___x_120_; 
v_hash_116_ = lean_ctor_get_uint64(v_x_115_, sizeof(void*)*1);
v_ext_117_ = lean_ctor_get(v_x_115_, 0);
v___x_118_ = lean_string_utf8_byte_size(v_ext_117_);
v___x_119_ = lean_unsigned_to_nat(0u);
v___x_120_ = lean_nat_dec_eq(v___x_118_, v___x_119_);
if (v___x_120_ == 0)
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_121_ = l_Lake_lowerHexUInt64(v_hash_116_);
v___x_122_ = ((lean_object*)(l_Lake_artifactPath___closed__0));
v___x_123_ = lean_string_append(v___x_121_, v___x_122_);
v___x_124_ = lean_string_append(v___x_123_, v_ext_117_);
return v___x_124_;
}
else
{
lean_object* v___x_125_; 
v___x_125_ = l_Lake_lowerHexUInt64(v_hash_116_);
return v___x_125_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_instToString___lam__0___boxed(lean_object* v_x_126_){
_start:
{
lean_object* v_res_127_; 
v_res_127_ = l_Lake_ArtifactDescr_instToString___lam__0(v_x_126_);
lean_dec_ref(v_x_126_);
return v_res_127_;
}
}
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_instToJson___lam__0(lean_object* v_x_130_){
_start:
{
uint64_t v_hash_131_; lean_object* v_ext_132_; lean_object* v___x_133_; lean_object* v___x_134_; uint8_t v___x_135_; 
v_hash_131_ = lean_ctor_get_uint64(v_x_130_, sizeof(void*)*1);
v_ext_132_ = lean_ctor_get(v_x_130_, 0);
v___x_133_ = lean_string_utf8_byte_size(v_ext_132_);
v___x_134_ = lean_unsigned_to_nat(0u);
v___x_135_ = lean_nat_dec_eq(v___x_133_, v___x_134_);
if (v___x_135_ == 0)
{
lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_136_ = l_Lake_lowerHexUInt64(v_hash_131_);
v___x_137_ = ((lean_object*)(l_Lake_artifactPath___closed__0));
v___x_138_ = lean_string_append(v___x_136_, v___x_137_);
v___x_139_ = lean_string_append(v___x_138_, v_ext_132_);
v___x_140_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_140_, 0, v___x_139_);
return v___x_140_;
}
else
{
lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_141_ = l_Lake_lowerHexUInt64(v_hash_131_);
v___x_142_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
return v___x_142_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_instToJson___lam__0___boxed(lean_object* v_x_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l_Lake_ArtifactDescr_instToJson___lam__0(v_x_143_);
lean_dec_ref(v_x_143_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ArtifactDescr_ofFilePath_x3f_spec__0___redArg(lean_object* v___x_147_, lean_object* v_s_148_, lean_object* v_a_149_, lean_object* v_b_150_){
_start:
{
uint8_t v_decide_151_; 
v_decide_151_ = lean_nat_dec_eq(v_a_149_, v___x_147_);
if (v_decide_151_ == 0)
{
uint32_t v___x_152_; uint32_t v___x_153_; uint8_t v___x_154_; 
v___x_152_ = lean_string_utf8_get_fast(v_s_148_, v_a_149_);
v___x_153_ = 46;
v___x_154_ = lean_uint32_dec_eq(v___x_152_, v___x_153_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; lean_object* v___x_156_; 
v___x_155_ = lean_box(0);
v___x_156_ = lean_string_utf8_next_fast(v_s_148_, v_a_149_);
lean_dec(v_a_149_);
v_a_149_ = v___x_156_;
v_b_150_ = v___x_155_;
goto _start;
}
else
{
lean_object* v___x_158_; 
v___x_158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_158_, 0, v_a_149_);
return v___x_158_;
}
}
else
{
lean_dec(v_a_149_);
lean_inc(v_b_150_);
return v_b_150_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ArtifactDescr_ofFilePath_x3f_spec__0___redArg___boxed(lean_object* v___x_159_, lean_object* v_s_160_, lean_object* v_a_161_, lean_object* v_b_162_){
_start:
{
lean_object* v_res_163_; 
v_res_163_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ArtifactDescr_ofFilePath_x3f_spec__0___redArg(v___x_159_, v_s_160_, v_a_161_, v_b_162_);
lean_dec(v_b_162_);
lean_dec_ref(v_s_160_);
lean_dec(v___x_159_);
return v_res_163_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_ArtifactDescr_ofFilePath_x3f(lean_object* v_path_168_){
_start:
{
lean_object* v___y_170_; lean_object* v_searcher_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
v_searcher_190_ = lean_unsigned_to_nat(0u);
v___x_191_ = lean_string_utf8_byte_size(v_path_168_);
v___x_192_ = lean_box(0);
v___x_193_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ArtifactDescr_ofFilePath_x3f_spec__0___redArg(v___x_191_, v_path_168_, v_searcher_190_, v___x_192_);
if (!lean_is_scalar(v___x_193_))
{
lean_object* v_val_194_; 
v_val_194_ = lean_ctor_get(v___x_193_, 0);
lean_inc(v_val_194_);
lean_dec_ref_known(v___x_193_, 1);
v___y_170_ = v_val_194_;
goto v___jp_169_;
}
else
{
v___y_170_ = v___x_191_;
goto v___jp_169_;
}
v___jp_169_:
{
lean_object* v___x_171_; uint8_t v_decide_172_; 
v___x_171_ = lean_string_utf8_byte_size(v_path_168_);
v_decide_172_ = lean_nat_dec_eq(v___y_170_, v___x_171_);
if (v_decide_172_ == 0)
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_173_ = lean_unsigned_to_nat(0u);
v___x_174_ = lean_string_utf8_extract_fast(v_path_168_, v___x_173_, v___y_170_);
v___x_175_ = l_Lake_Hash_ofHex_x3f(v___x_174_);
lean_dec_ref(v___x_174_);
if (lean_obj_tag(v___x_175_) == 1)
{
lean_object* v_val_176_; lean_object* v___x_177_; lean_object* v_ext_178_; lean_object* v___x_179_; uint64_t v___x_180_; uint8_t v_tag_181_; 
v_val_176_ = lean_ctor_get(v___x_175_, 0);
lean_inc(v_val_176_);
lean_dec_ref_known(v___x_175_, 1);
v___x_177_ = lean_string_utf8_next_fast(v_path_168_, v___y_170_);
lean_dec(v___y_170_);
v_ext_178_ = lean_string_utf8_extract_fast(v_path_168_, v___x_177_, v___x_171_);
v___x_179_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_179_, 0, v_ext_178_);
v___x_180_ = lean_unbox_uint64(v_val_176_);
lean_dec(v_val_176_);
lean_ctor_set_uint64(v___x_179_, sizeof(void*)*1, v___x_180_);
v_tag_181_ = 1;
struct lean_results_1 _res = {v___x_179_, v_tag_181_};
return _res;
}
else
{
lean_object* v___x_182_; 
lean_dec(v___x_175_);
lean_dec(v___y_170_);
v___x_182_ = ((lean_object*)(l_Lake_ArtifactDescr_ofFilePath_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_182_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_182_);
lean_dec_ref(v___x_182_);
return _res;
}
}
else
{
lean_object* v___x_183_; 
lean_dec(v___y_170_);
v___x_183_ = l_Lake_Hash_ofHex_x3f(v_path_168_);
if (lean_obj_tag(v___x_183_) == 1)
{
lean_object* v_val_184_; lean_object* v___x_185_; lean_object* v___x_186_; uint64_t v___x_187_; uint8_t v_tag_188_; 
v_val_184_ = lean_ctor_get(v___x_183_, 0);
lean_inc(v_val_184_);
lean_dec_ref_known(v___x_183_, 1);
v___x_185_ = ((lean_object*)(l_Lake_ArtifactDescr_ofFilePath_x3f___closed__2));
v___x_186_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_186_, 0, v___x_185_);
v___x_187_ = lean_unbox_uint64(v_val_184_);
lean_dec(v_val_184_);
lean_ctor_set_uint64(v___x_186_, sizeof(void*)*1, v___x_187_);
v_tag_188_ = 1;
struct lean_results_1 _res = {v___x_186_, v_tag_188_};
return _res;
}
else
{
lean_object* v___x_189_; 
lean_dec(v___x_183_);
v___x_189_ = ((lean_object*)(l_Lake_ArtifactDescr_ofFilePath_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_189_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_189_);
lean_dec_ref(v___x_189_);
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_ofFilePath_x3f___boxed(lean_object* v_path_195_){
_start:
{
lean_object* v_res_196_; 
{
struct lean_results_1 _res = l_Lake_ArtifactDescr_ofFilePath_x3f(v_path_195_);
v_res_196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_196_, 0, _res.v0);
}
lean_dec_ref(v_path_195_);
return v_res_196_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ArtifactDescr_ofFilePath_x3f_spec__0(lean_object* v___x_197_, lean_object* v___x_198_, lean_object* v_s_199_, lean_object* v_inst_200_, lean_object* v_R_201_, lean_object* v_a_202_, lean_object* v_b_203_, lean_object* v_c_204_){
_start:
{
lean_object* v___x_205_; 
v___x_205_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ArtifactDescr_ofFilePath_x3f_spec__0___redArg(v___x_197_, v_s_199_, v_a_202_, v_b_203_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_ArtifactDescr_ofFilePath_x3f_spec__0___boxed(lean_object* v___x_206_, lean_object* v___x_207_, lean_object* v_s_208_, lean_object* v_inst_209_, lean_object* v_R_210_, lean_object* v_a_211_, lean_object* v_b_212_, lean_object* v_c_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l_WellFounded_opaqueFix_u2083___at___00Lake_ArtifactDescr_ofFilePath_x3f_spec__0(v___x_206_, v___x_207_, v_s_208_, v_inst_209_, v_R_210_, v_a_211_, v_b_212_, v_c_213_);
lean_dec(v_b_212_);
lean_dec_ref(v_s_208_);
lean_dec_ref(v___x_207_);
lean_dec(v___x_206_);
return v_res_214_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_ArtifactDescr_fromJson_x3f(lean_object* v_data_216_){
_start:
{
lean_object* v___y_217_; uint8_t v___y_218_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_data_216_);
v___y_217_ = _res.v0;
v___y_218_ = _res.v1;
}
if (v___y_218_ == 0)
{
lean_object* v___x_219_; lean_object* v___x_220_; uint8_t v_tag_221_; 
v___x_219_ = ((lean_object*)(l_Lake_ArtifactDescr_fromJson_x3f___closed__0));
v___x_220_ = lean_string_append(v___x_219_, v___y_217_);
lean_dec(v___y_217_);
v_tag_221_ = 0;
struct lean_results_1 _res = {v___x_220_, v_tag_221_};
return _res;
}
else
{
lean_object* v___y_222_; uint8_t v___y_223_; 
{
struct lean_results_1 _res = l_Lake_ArtifactDescr_ofFilePath_x3f(v___y_217_);
v___y_222_ = _res.v0;
v___y_223_ = _res.v1;
}
lean_dec(v___y_217_);
struct lean_results_1 _res = {v___y_222_, v___y_223_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_ArtifactDescr_fromJson_x3f___boxed(lean_object* v_data_224_){
_start:
{
lean_object* v_res_225_; 
{
struct lean_results_1 _res = l_Lake_ArtifactDescr_fromJson_x3f(v_data_224_);
v_res_225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_225_, 0, _res.v0);
}
lean_dec(v_data_224_);
return v_res_225_;
}
}
static lean_object* _init_l_Lake_instInhabitedArtifact_default___closed__0(void){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_228_ = lean_unsigned_to_nat(0u);
v___x_229_ = lean_nat_to_int(v___x_228_);
return v___x_229_;
}
}
static lean_object* _init_l_Lake_instInhabitedArtifact_default___closed__1(void){
_start:
{
uint32_t v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_230_ = 0;
v___x_231_ = lean_obj_once(&l_Lake_instInhabitedArtifact_default___closed__0, &l_Lake_instInhabitedArtifact_default___closed__0_once, _init_l_Lake_instInhabitedArtifact_default___closed__0);
v___x_232_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_232_, 0, v___x_231_);
lean_ctor_set_uint32(v___x_232_, sizeof(void*)*1, v___x_230_);
return v___x_232_;
}
}
static lean_object* _init_l_Lake_instInhabitedArtifact_default___closed__2(void){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_233_ = lean_obj_once(&l_Lake_instInhabitedArtifact_default___closed__1, &l_Lake_instInhabitedArtifact_default___closed__1_once, _init_l_Lake_instInhabitedArtifact_default___closed__1);
v___x_234_ = ((lean_object*)(l_Lake_ArtifactDescr_ofFilePath_x3f___closed__2));
v___x_235_ = l_Lake_instInhabitedArtifactDescr_default;
v___x_236_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_236_, 0, v___x_235_);
lean_ctor_set(v___x_236_, 1, v___x_234_);
lean_ctor_set(v___x_236_, 2, v___x_234_);
lean_ctor_set(v___x_236_, 3, v___x_233_);
return v___x_236_;
}
}
static lean_object* _init_l_Lake_instInhabitedArtifact_default(void){
_start:
{
lean_object* v___x_237_; 
v___x_237_ = lean_obj_once(&l_Lake_instInhabitedArtifact_default___closed__2, &l_Lake_instInhabitedArtifact_default___closed__2_once, _init_l_Lake_instInhabitedArtifact_default___closed__2);
return v___x_237_;
}
}
static lean_object* _init_l_Lake_instInhabitedArtifact(void){
_start:
{
lean_object* v___x_238_; 
v___x_238_ = l_Lake_instInhabitedArtifact_default;
return v___x_238_;
}
}
static lean_object* _init_l_Lake_instReprArtifact_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_248_ = lean_unsigned_to_nat(9u);
v___x_249_ = lean_nat_to_int(v___x_248_);
return v___x_249_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprArtifact_repr___redArg(lean_object* v_x_262_){
_start:
{
lean_object* v_descr_263_; lean_object* v_path_264_; lean_object* v_name_265_; lean_object* v_mtime_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; uint8_t v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
v_descr_263_ = lean_ctor_get(v_x_262_, 0);
lean_inc_ref(v_descr_263_);
v_path_264_ = lean_ctor_get(v_x_262_, 1);
lean_inc_ref(v_path_264_);
v_name_265_ = lean_ctor_get(v_x_262_, 2);
lean_inc_ref(v_name_265_);
v_mtime_266_ = lean_ctor_get(v_x_262_, 3);
lean_inc_ref(v_mtime_266_);
lean_dec_ref(v_x_262_);
v___x_267_ = ((lean_object*)(l_Lake_instReprArtifactDescr_repr___redArg___closed__5));
v___x_268_ = ((lean_object*)(l_Lake_instReprArtifact_repr___redArg___closed__3));
v___x_269_ = lean_obj_once(&l_Lake_instReprArtifact_repr___redArg___closed__4, &l_Lake_instReprArtifact_repr___redArg___closed__4_once, _init_l_Lake_instReprArtifact_repr___redArg___closed__4);
v___x_270_ = lean_unsigned_to_nat(0u);
v___x_271_ = l_Lake_instReprArtifactDescr_repr___redArg(v_descr_263_);
v___x_272_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_272_, 0, v___x_269_);
lean_ctor_set(v___x_272_, 1, v___x_271_);
v___x_273_ = 0;
v___x_274_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_274_, 0, v___x_272_);
lean_ctor_set_uint8(v___x_274_, sizeof(void*)*1, v___x_273_);
v___x_275_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_275_, 0, v___x_268_);
lean_ctor_set(v___x_275_, 1, v___x_274_);
v___x_276_ = ((lean_object*)(l_Lake_instReprArtifactDescr_repr___redArg___closed__9));
v___x_277_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_277_, 0, v___x_275_);
lean_ctor_set(v___x_277_, 1, v___x_276_);
v___x_278_ = lean_box(1);
v___x_279_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_279_, 0, v___x_277_);
lean_ctor_set(v___x_279_, 1, v___x_278_);
v___x_280_ = ((lean_object*)(l_Lake_instReprArtifact_repr___redArg___closed__6));
v___x_281_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_281_, 0, v___x_279_);
lean_ctor_set(v___x_281_, 1, v___x_280_);
v___x_282_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_282_, 0, v___x_281_);
lean_ctor_set(v___x_282_, 1, v___x_267_);
v___x_283_ = lean_obj_once(&l_Lake_instReprArtifactDescr_repr___redArg___closed__7, &l_Lake_instReprArtifactDescr_repr___redArg___closed__7_once, _init_l_Lake_instReprArtifactDescr_repr___redArg___closed__7);
v___x_284_ = ((lean_object*)(l_Lake_instReprArtifact_repr___redArg___closed__8));
v___x_285_ = l_String_quote(v_path_264_);
v___x_286_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_286_, 0, v___x_285_);
v___x_287_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_287_, 0, v___x_284_);
lean_ctor_set(v___x_287_, 1, v___x_286_);
v___x_288_ = l_Repr_addAppParen(v___x_287_, v___x_270_);
v___x_289_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_289_, 0, v___x_283_);
lean_ctor_set(v___x_289_, 1, v___x_288_);
v___x_290_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_290_, 0, v___x_289_);
lean_ctor_set_uint8(v___x_290_, sizeof(void*)*1, v___x_273_);
v___x_291_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_291_, 0, v___x_282_);
lean_ctor_set(v___x_291_, 1, v___x_290_);
v___x_292_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_292_, 0, v___x_291_);
lean_ctor_set(v___x_292_, 1, v___x_276_);
v___x_293_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_293_, 0, v___x_292_);
lean_ctor_set(v___x_293_, 1, v___x_278_);
v___x_294_ = ((lean_object*)(l_Lake_instReprArtifact_repr___redArg___closed__10));
v___x_295_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_295_, 0, v___x_293_);
lean_ctor_set(v___x_295_, 1, v___x_294_);
v___x_296_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_296_, 0, v___x_295_);
lean_ctor_set(v___x_296_, 1, v___x_267_);
v___x_297_ = l_String_quote(v_name_265_);
v___x_298_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_298_, 0, v___x_297_);
v___x_299_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_299_, 0, v___x_283_);
lean_ctor_set(v___x_299_, 1, v___x_298_);
v___x_300_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_300_, 0, v___x_299_);
lean_ctor_set_uint8(v___x_300_, sizeof(void*)*1, v___x_273_);
v___x_301_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_301_, 0, v___x_296_);
lean_ctor_set(v___x_301_, 1, v___x_300_);
v___x_302_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_302_, 0, v___x_301_);
lean_ctor_set(v___x_302_, 1, v___x_276_);
v___x_303_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_303_, 0, v___x_302_);
lean_ctor_set(v___x_303_, 1, v___x_278_);
v___x_304_ = ((lean_object*)(l_Lake_instReprArtifact_repr___redArg___closed__12));
v___x_305_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_303_);
lean_ctor_set(v___x_305_, 1, v___x_304_);
v___x_306_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_306_, 0, v___x_305_);
lean_ctor_set(v___x_306_, 1, v___x_267_);
v___x_307_ = l_IO_FS_instReprSystemTime_repr___redArg(v_mtime_266_);
lean_dec_ref(v_mtime_266_);
v___x_308_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_308_, 0, v___x_269_);
lean_ctor_set(v___x_308_, 1, v___x_307_);
v___x_309_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_309_, 0, v___x_308_);
lean_ctor_set_uint8(v___x_309_, sizeof(void*)*1, v___x_273_);
v___x_310_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_310_, 0, v___x_306_);
lean_ctor_set(v___x_310_, 1, v___x_309_);
v___x_311_ = lean_obj_once(&l_Lake_instReprArtifactDescr_repr___redArg___closed__15, &l_Lake_instReprArtifactDescr_repr___redArg___closed__15_once, _init_l_Lake_instReprArtifactDescr_repr___redArg___closed__15);
v___x_312_ = ((lean_object*)(l_Lake_instReprArtifactDescr_repr___redArg___closed__16));
v___x_313_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_313_, 0, v___x_312_);
lean_ctor_set(v___x_313_, 1, v___x_310_);
v___x_314_ = ((lean_object*)(l_Lake_instReprArtifactDescr_repr___redArg___closed__17));
v___x_315_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_315_, 0, v___x_313_);
lean_ctor_set(v___x_315_, 1, v___x_314_);
v___x_316_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_316_, 0, v___x_311_);
lean_ctor_set(v___x_316_, 1, v___x_315_);
v___x_317_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_317_, 0, v___x_316_);
lean_ctor_set_uint8(v___x_317_, sizeof(void*)*1, v___x_273_);
return v___x_317_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprArtifact_repr(lean_object* v_x_318_, lean_object* v_prec_319_){
_start:
{
lean_object* v___x_320_; 
v___x_320_ = l_Lake_instReprArtifact_repr___redArg(v_x_318_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprArtifact_repr___boxed(lean_object* v_x_321_, lean_object* v_prec_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l_Lake_instReprArtifact_repr(v_x_321_, v_prec_322_);
lean_dec(v_prec_322_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Lake_Artifact_withName(lean_object* v_name_326_, lean_object* v_self_327_){
_start:
{
lean_object* v_descr_328_; lean_object* v_path_329_; lean_object* v_mtime_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_337_; 
v_descr_328_ = lean_ctor_get(v_self_327_, 0);
v_path_329_ = lean_ctor_get(v_self_327_, 1);
v_mtime_330_ = lean_ctor_get(v_self_327_, 3);
v_isSharedCheck_337_ = !lean_is_exclusive(v_self_327_);
if (v_isSharedCheck_337_ == 0)
{
lean_object* v_unused_338_; 
v_unused_338_ = lean_ctor_get(v_self_327_, 2);
lean_dec(v_unused_338_);
v___x_332_ = v_self_327_;
v_isShared_333_ = v_isSharedCheck_337_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_mtime_330_);
lean_inc(v_path_329_);
lean_inc(v_descr_328_);
lean_dec(v_self_327_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_337_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___x_335_; 
if (v_isShared_333_ == 0)
{
lean_ctor_set(v___x_332_, 2, v_name_326_);
v___x_335_ = v___x_332_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v_descr_328_);
lean_ctor_set(v_reuseFailAlloc_336_, 1, v_path_329_);
lean_ctor_set(v_reuseFailAlloc_336_, 2, v_name_326_);
lean_ctor_set(v_reuseFailAlloc_336_, 3, v_mtime_330_);
v___x_335_ = v_reuseFailAlloc_336_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
return v___x_335_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Artifact_useLocalFile(lean_object* v_path_339_, lean_object* v_self_340_){
_start:
{
lean_object* v_descr_341_; lean_object* v_mtime_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_349_; 
v_descr_341_ = lean_ctor_get(v_self_340_, 0);
v_mtime_342_ = lean_ctor_get(v_self_340_, 3);
v_isSharedCheck_349_ = !lean_is_exclusive(v_self_340_);
if (v_isSharedCheck_349_ == 0)
{
lean_object* v_unused_350_; lean_object* v_unused_351_; 
v_unused_350_ = lean_ctor_get(v_self_340_, 2);
lean_dec(v_unused_350_);
v_unused_351_ = lean_ctor_get(v_self_340_, 1);
lean_dec(v_unused_351_);
v___x_344_ = v_self_340_;
v_isShared_345_ = v_isSharedCheck_349_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_mtime_342_);
lean_inc(v_descr_341_);
lean_dec(v_self_340_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_349_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v___x_347_; 
lean_inc_ref(v_path_339_);
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 2, v_path_339_);
lean_ctor_set(v___x_344_, 1, v_path_339_);
v___x_347_ = v___x_344_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v_descr_341_);
lean_ctor_set(v_reuseFailAlloc_348_, 1, v_path_339_);
lean_ctor_set(v_reuseFailAlloc_348_, 2, v_path_339_);
lean_ctor_set(v_reuseFailAlloc_348_, 3, v_mtime_342_);
v___x_347_ = v_reuseFailAlloc_348_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
return v___x_347_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Artifact_trace(lean_object* v_self_352_){
_start:
{
lean_object* v_descr_353_; lean_object* v_name_354_; lean_object* v_mtime_355_; uint64_t v_hash_356_; lean_object* v___x_357_; lean_object* v___x_358_; 
v_descr_353_ = lean_ctor_get(v_self_352_, 0);
v_name_354_ = lean_ctor_get(v_self_352_, 2);
v_mtime_355_ = lean_ctor_get(v_self_352_, 3);
v_hash_356_ = lean_ctor_get_uint64(v_descr_353_, sizeof(void*)*1);
v___x_357_ = lean_box(0);
lean_inc_ref(v_mtime_355_);
lean_inc_ref(v_name_354_);
v___x_358_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_358_, 0, v_name_354_);
lean_ctor_set(v___x_358_, 1, v___x_357_);
lean_ctor_set(v___x_358_, 2, v_mtime_355_);
lean_ctor_set_uint64(v___x_358_, sizeof(void*)*3, v_hash_356_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l_Lake_Artifact_trace___boxed(lean_object* v_self_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l_Lake_Artifact_trace(v_self_359_);
lean_dec_ref(v_self_359_);
return v_res_360_;
}
}
lean_object* runtime_initialize_Lake_Build_Trace(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Config_Artifact(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Build_Trace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_instInhabitedArtifactDescr_default = _init_l_Lake_instInhabitedArtifactDescr_default();
lean_mark_persistent(l_Lake_instInhabitedArtifactDescr_default);
l_Lake_instInhabitedArtifactDescr = _init_l_Lake_instInhabitedArtifactDescr();
lean_mark_persistent(l_Lake_instInhabitedArtifactDescr);
l_Lake_instInhabitedArtifact_default = _init_l_Lake_instInhabitedArtifact_default();
lean_mark_persistent(l_Lake_instInhabitedArtifact_default);
l_Lake_instInhabitedArtifact = _init_l_Lake_instInhabitedArtifact();
lean_mark_persistent(l_Lake_instInhabitedArtifact);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Config_Artifact(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Build_Trace(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Config_Artifact(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Build_Trace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Artifact(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Config_Artifact(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Config_Artifact(builtin);
}
#ifdef __cplusplus
}
#endif
