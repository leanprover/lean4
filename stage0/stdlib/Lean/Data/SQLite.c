// Lean compiler output
// Module: Lean.Data.SQLite
// Imports: public import Init.System.IO public import Init.Data.ByteArray.Basic public import Init.Data.SInt.Basic public import Init.Data.Float public import Init.While import Init.Data.Range import Init.Data.String.Basic import Init.Data.String.Csimp import Init.System.Uri import Init.Data.ToString.Macro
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
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint64_t lean_int64_of_nat(lean_object*);
lean_object* l_System_Uri_pathToUri(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t l_System_FilePath_isAbsolute(lean_object*);
lean_object* lean_io_current_dir();
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint8_t lean_uint64_to_uint8(uint64_t);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint8_t lean_int64_dec_eq(uint64_t, uint64_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint32_t lean_uint32_of_nat(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint32_t lean_uint32_lor(uint32_t, uint32_t);
lean_object* l_instMonadEIO___redArg();
lean_object* lean_array_get_size(lean_object*);
lean_object* l___private_Init_While_0__repeatM_erased___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_int64_to_int_sint(uint64_t);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint64_t lean_int64_neg(uint64_t);
uint32_t lean_uint32_land(uint32_t, uint32_t);
lean_object* lean_byte_array_size(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_locked;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_interrupt;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_ioErr;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_corrupt;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_tooBig;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_full;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_cantOpen;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_notADb;
LEAN_EXPORT lean_object* l_Lean_SQLite_errorCode_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_errorCode_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_SQLite_isErrorCode_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_SQLite_isErrorCode_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_SQLite_isErrorCode(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_isErrorCode___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_SQLite_isCorruptionError(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_isCorruptionError___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ConnectionImpl;
LEAN_EXPORT lean_object* l_Lean_SQLite_StatementImpl;
LEAN_EXPORT uint32_t l_Lean_SQLite_OpenFlags_readOnly;
LEAN_EXPORT uint32_t l_Lean_SQLite_OpenFlags_readWrite;
LEAN_EXPORT uint32_t l_Lean_SQLite_OpenFlags_create;
lean_object* lean_sqlite_open(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_openRaw___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_set_temp_directory(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_setTempDirectory___boxed(lean_object*, lean_object*);
lean_object* lean_sqlite_close(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_close___boxed(lean_object*, lean_object*);
lean_object* lean_sqlite_exec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_exec___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_prepare(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_prepare___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_busy_timeout(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_setBusyTimeout___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lean_SQLite_Limit_length;
uint32_t lean_sqlite_limit(lean_object*, uint32_t, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_setLimit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_interrupt(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_interrupt___boxed(lean_object*, lean_object*);
uint32_t lean_sqlite_error_code(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_errorCode___boxed(lean_object*, lean_object*);
uint64_t lean_sqlite_changes(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_changes___boxed(lean_object*, lean_object*);
uint64_t lean_sqlite_last_insert_rowid(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_lastInsertRowid___boxed(lean_object*, lean_object*);
uint8_t lean_sqlite_get_autocommit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_isAutocommit___boxed(lean_object*, lean_object*);
lean_object* lean_sqlite_bind_int64(lean_object*, uint32_t, uint64_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindInt64___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_bind_double(lean_object*, uint32_t, double);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindFloat___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_bind_text(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindText___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_bind_blob(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindBlob___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_bind_null(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindNull___boxed(lean_object*, lean_object*, lean_object*);
uint8_t lean_sqlite_stmt_readonly(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_isReadOnly___boxed(lean_object*, lean_object*);
lean_object* lean_sqlite_step(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_step___boxed(lean_object*, lean_object*);
lean_object* lean_sqlite_reset(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_reset___boxed(lean_object*, lean_object*);
uint8_t lean_sqlite_column_type(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_SQLite_0__Lean_SQLite_Statement_columnTypeRaw___boxed(lean_object*, lean_object*, lean_object*);
uint64_t lean_sqlite_column_int64(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnInt64___boxed(lean_object*, lean_object*, lean_object*);
double lean_sqlite_column_double(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnFloat___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_column_text(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnText___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_column_blob(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnBlob___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_SQLite_nullInt64___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SQLite_nullInt64___closed__0;
static lean_once_cell_t l_Lean_SQLite_nullInt64___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_SQLite_nullInt64___closed__1;
static lean_once_cell_t l_Lean_SQLite_nullInt64___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_SQLite_nullInt64___closed__2;
LEAN_EXPORT uint64_t l_Lean_SQLite_nullInt64;
LEAN_EXPORT lean_object* l_Lean_SQLite_pushInt64(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_pushInt64___boxed(lean_object*, lean_object*);
lean_object* lean_sqlite_run_int64_rows(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_SQLite_0__Lean_SQLite_Statement_runInt64RowsRaw___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_SQLite_Statement_runInt64Rows___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = " bytes are not rows of "};
static const lean_object* l_Lean_SQLite_Statement_runInt64Rows___closed__0 = (const lean_object*)&l_Lean_SQLite_Statement_runInt64Rows___closed__0_value;
static const lean_string_object l_Lean_SQLite_Statement_runInt64Rows___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = " 64-bit integers"};
static const lean_object* l_Lean_SQLite_Statement_runInt64Rows___closed__1 = (const lean_object*)&l_Lean_SQLite_Statement_runInt64Rows___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_runInt64Rows(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_runInt64Rows___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_step_int64_rows(lean_object*, uint32_t, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_stepInt64Rows___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_SQLite_Statement_columnIsNull(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnIsNull___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnInt64_x3f(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnInt64_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnText_x3f(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnText_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnNat(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnNat___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_SQLite_Statement_columnBool___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_SQLite_Statement_columnBool___closed__0;
LEAN_EXPORT uint8_t l_Lean_SQLite_Statement_columnBool(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnBool___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_SQLite_instResultColumnInt64___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_Statement_columnInt64___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instResultColumnInt64___closed__0 = (const lean_object*)&l_Lean_SQLite_instResultColumnInt64___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instResultColumnInt64 = (const lean_object*)&l_Lean_SQLite_instResultColumnInt64___closed__0_value;
static const lean_closure_object l_Lean_SQLite_instResultColumnNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_Statement_columnNat___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instResultColumnNat___closed__0 = (const lean_object*)&l_Lean_SQLite_instResultColumnNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instResultColumnNat = (const lean_object*)&l_Lean_SQLite_instResultColumnNat___closed__0_value;
static const lean_closure_object l_Lean_SQLite_instResultColumnBool___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_Statement_columnBool___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instResultColumnBool___closed__0 = (const lean_object*)&l_Lean_SQLite_instResultColumnBool___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instResultColumnBool = (const lean_object*)&l_Lean_SQLite_instResultColumnBool___closed__0_value;
static const lean_closure_object l_Lean_SQLite_instResultColumnFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_Statement_columnFloat___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instResultColumnFloat___closed__0 = (const lean_object*)&l_Lean_SQLite_instResultColumnFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instResultColumnFloat = (const lean_object*)&l_Lean_SQLite_instResultColumnFloat___closed__0_value;
static const lean_closure_object l_Lean_SQLite_instResultColumnString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_Statement_columnText___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instResultColumnString___closed__0 = (const lean_object*)&l_Lean_SQLite_instResultColumnString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instResultColumnString = (const lean_object*)&l_Lean_SQLite_instResultColumnString___closed__0_value;
static const lean_closure_object l_Lean_SQLite_instResultColumnByteArray___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_Statement_columnBlob___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instResultColumnByteArray___closed__0 = (const lean_object*)&l_Lean_SQLite_instResultColumnByteArray___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instResultColumnByteArray = (const lean_object*)&l_Lean_SQLite_instResultColumnByteArray___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption___redArg___lam__0(lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowOfResultColumn___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowOfResultColumn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row___redArg(lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row(lean_object*, lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_null_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_null_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_int_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_int_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_float_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_float_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_text_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_text_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_blob_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_blob_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instInhabitedValue_default;
LEAN_EXPORT lean_object* l_Lean_SQLite_instInhabitedValue;
LEAN_EXPORT lean_object* l_Lean_SQLite_instCoeStringValue___lam__0(lean_object*);
static const lean_closure_object l_Lean_SQLite_instCoeStringValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_instCoeStringValue___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instCoeStringValue___closed__0 = (const lean_object*)&l_Lean_SQLite_instCoeStringValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instCoeStringValue = (const lean_object*)&l_Lean_SQLite_instCoeStringValue___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_instCoeInt64Value___lam__0(uint64_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_instCoeInt64Value___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_SQLite_instCoeInt64Value___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_instCoeInt64Value___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instCoeInt64Value___closed__0 = (const lean_object*)&l_Lean_SQLite_instCoeInt64Value___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instCoeInt64Value = (const lean_object*)&l_Lean_SQLite_instCoeInt64Value___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofNat___boxed(lean_object*);
static lean_once_cell_t l_Lean_SQLite_Value_ofBool___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SQLite_Value_ofBool___closed__0;
static lean_once_cell_t l_Lean_SQLite_Value_ofBool___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_SQLite_Value_ofBool___closed__1;
static lean_once_cell_t l_Lean_SQLite_Value_ofBool___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SQLite_Value_ofBool___closed__2;
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofBool(uint8_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofBool___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofOption___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofOption(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bind(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindAll(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindAll___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_SQLite_Statement_forEachRow___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SQLite_Statement_forEachRow___closed__0;
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_SQLite_Statement_firstRow_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_SQLite_Statement_firstRow_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_SQLite_Statement_firstRow_x3f___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_SQLite_0__Lean_SQLite_fileUri___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "\?immutable=1"};
static const lean_object* l___private_Lean_Data_SQLite_0__Lean_SQLite_fileUri___closed__0 = (const lean_object*)&l___private_Lean_Data_SQLite_0__Lean_SQLite_fileUri___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_SQLite_0__Lean_SQLite_fileUri(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_SQLite_0__Lean_SQLite_fileUri___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_open(lean_object*, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_open___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_run(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_queryInt64_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_queryInt64_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ROLLBACK"};
static const lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__0 = (const lean_object*)&l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__0_value;
static const lean_string_object l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "BEGIN IMMEDIATE"};
static const lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__1 = (const lean_object*)&l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__1_value;
static const lean_string_object l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "COMMIT"};
static const lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__2 = (const lean_object*)&l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_SQLite_Connection_withReadTransaction___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "BEGIN"};
static const lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___closed__0 = (const lean_object*)&l_Lean_SQLite_Connection_withReadTransaction___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_error;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_busy;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_constraint;
lean_object* lean_sqlite_clear_bindings(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_clearBindings___boxed(lean_object*, lean_object*);
uint32_t lean_sqlite_column_count(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnCount___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_SQLite_instInhabitedColumnType_default;
LEAN_EXPORT uint8_t l_Lean_SQLite_instInhabitedColumnType;
LEAN_EXPORT uint8_t l_Lean_SQLite_instBEqColumnType_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_instBEqColumnType_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_SQLite_instBEqColumnType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_instBEqColumnType_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instBEqColumnType___closed__0 = (const lean_object*)&l_Lean_SQLite_instBEqColumnType___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instBEqColumnType = (const lean_object*)&l_Lean_SQLite_instBEqColumnType___closed__0_value;
static const lean_string_object l_Lean_SQLite_instReprColumnType_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.SQLite.ColumnType.integer"};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__0 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__0_value;
static const lean_ctor_object l_Lean_SQLite_instReprColumnType_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__0_value)}};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__1 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__1_value;
static const lean_string_object l_Lean_SQLite_instReprColumnType_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.SQLite.ColumnType.float"};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__2 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__2_value;
static const lean_ctor_object l_Lean_SQLite_instReprColumnType_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__2_value)}};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__3 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__3_value;
static const lean_string_object l_Lean_SQLite_instReprColumnType_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.SQLite.ColumnType.text"};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__4 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__4_value;
static const lean_ctor_object l_Lean_SQLite_instReprColumnType_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__4_value)}};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__5 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__5_value;
static const lean_string_object l_Lean_SQLite_instReprColumnType_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.SQLite.ColumnType.blob"};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__6 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__6_value;
static const lean_ctor_object l_Lean_SQLite_instReprColumnType_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__6_value)}};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__7 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__7_value;
static const lean_string_object l_Lean_SQLite_instReprColumnType_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.SQLite.ColumnType.null"};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__8 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__8_value;
static const lean_ctor_object l_Lean_SQLite_instReprColumnType_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__8_value)}};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__9 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__9_value;
static lean_once_cell_t l_Lean_SQLite_instReprColumnType_repr___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__10;
static lean_once_cell_t l_Lean_SQLite_instReprColumnType_repr___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__11;
LEAN_EXPORT lean_object* l_Lean_SQLite_instReprColumnType_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instReprColumnType_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_SQLite_instReprColumnType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_instReprColumnType_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instReprColumnType___closed__0 = (const lean_object*)&l_Lean_SQLite_instReprColumnType___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instReprColumnType = (const lean_object*)&l_Lean_SQLite_instReprColumnType___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_SQLite_Statement_columnType(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnType___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_SQLite_Connection_openMemory___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ":memory:"};
static const lean_object* l_Lean_SQLite_Connection_openMemory___closed__0 = (const lean_object*)&l_Lean_SQLite_Connection_openMemory___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_openMemory();
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_openMemory___boxed(lean_object*);
static uint32_t _init_l_Lean_SQLite_ResultCode_locked(void){
_start:
{
uint32_t v___x_1_; 
v___x_1_ = 6;
return v___x_1_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_interrupt(void){
_start:
{
uint32_t v___x_2_; 
v___x_2_ = 9;
return v___x_2_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_ioErr(void){
_start:
{
uint32_t v___x_3_; 
v___x_3_ = 10;
return v___x_3_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_corrupt(void){
_start:
{
uint32_t v___x_4_; 
v___x_4_ = 11;
return v___x_4_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_tooBig(void){
_start:
{
uint32_t v___x_5_; 
v___x_5_ = 18;
return v___x_5_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_full(void){
_start:
{
uint32_t v___x_6_; 
v___x_6_ = 13;
return v___x_6_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_cantOpen(void){
_start:
{
uint32_t v___x_7_; 
v___x_7_ = 14;
return v___x_7_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_notADb(void){
_start:
{
uint32_t v___x_8_; 
v___x_8_ = 26;
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_errorCode_x3f(lean_object* v_x_9_){
_start:
{
if (lean_obj_tag(v_x_9_) == 1)
{
uint32_t v_osCode_10_; uint32_t v___x_11_; uint32_t v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v_osCode_10_ = lean_ctor_get_uint32(v_x_9_, sizeof(void*)*1);
v___x_11_ = 255;
v___x_12_ = lean_uint32_land(v_osCode_10_, v___x_11_);
v___x_13_ = lean_box_uint32(v___x_12_);
v___x_14_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_14_, 0, v___x_13_);
return v___x_14_;
}
else
{
lean_object* v___x_15_; 
v___x_15_ = lean_box(0);
return v___x_15_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_errorCode_x3f___boxed(lean_object* v_x_16_){
_start:
{
lean_object* v_res_17_; 
v_res_17_ = l_Lean_SQLite_errorCode_x3f(v_x_16_);
lean_dec(v_x_16_);
return v_res_17_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_SQLite_isErrorCode_spec__0(lean_object* v_x_18_, lean_object* v_x_19_){
_start:
{
if (lean_obj_tag(v_x_18_) == 0)
{
if (lean_obj_tag(v_x_19_) == 0)
{
uint8_t v___x_20_; 
v___x_20_ = 1;
return v___x_20_;
}
else
{
uint8_t v___x_21_; 
v___x_21_ = 0;
return v___x_21_;
}
}
else
{
if (lean_obj_tag(v_x_19_) == 0)
{
uint8_t v___x_22_; 
v___x_22_ = 0;
return v___x_22_;
}
else
{
lean_object* v_val_23_; lean_object* v_val_24_; uint32_t v___x_25_; uint32_t v___x_26_; uint8_t v___x_27_; 
v_val_23_ = lean_ctor_get(v_x_18_, 0);
v_val_24_ = lean_ctor_get(v_x_19_, 0);
v___x_25_ = lean_unbox_uint32(v_val_23_);
v___x_26_ = lean_unbox_uint32(v_val_24_);
v___x_27_ = lean_uint32_dec_eq(v___x_25_, v___x_26_);
return v___x_27_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_SQLite_isErrorCode_spec__0___boxed(lean_object* v_x_28_, lean_object* v_x_29_){
_start:
{
uint8_t v_res_30_; lean_object* v_r_31_; 
v_res_30_ = l_instBEqOption_beq___at___00Lean_SQLite_isErrorCode_spec__0(v_x_28_, v_x_29_);
lean_dec(v_x_29_);
lean_dec(v_x_28_);
v_r_31_ = lean_box(v_res_30_);
return v_r_31_;
}
}
LEAN_EXPORT uint8_t l_Lean_SQLite_isErrorCode(lean_object* v_e_32_, uint32_t v_code_33_){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; uint8_t v___x_37_; 
v___x_34_ = l_Lean_SQLite_errorCode_x3f(v_e_32_);
v___x_35_ = lean_box_uint32(v_code_33_);
v___x_36_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_36_, 0, v___x_35_);
v___x_37_ = l_instBEqOption_beq___at___00Lean_SQLite_isErrorCode_spec__0(v___x_34_, v___x_36_);
lean_dec_ref_known(v___x_36_, 1);
lean_dec(v___x_34_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_isErrorCode___boxed(lean_object* v_e_38_, lean_object* v_code_39_){
_start:
{
uint32_t v_code_boxed_40_; uint8_t v_res_41_; lean_object* v_r_42_; 
v_code_boxed_40_ = lean_unbox_uint32(v_code_39_);
lean_dec(v_code_39_);
v_res_41_ = l_Lean_SQLite_isErrorCode(v_e_38_, v_code_boxed_40_);
lean_dec(v_e_38_);
v_r_42_ = lean_box(v_res_41_);
return v_r_42_;
}
}
LEAN_EXPORT uint8_t l_Lean_SQLite_isCorruptionError(lean_object* v_e_43_){
_start:
{
uint32_t v___x_44_; uint8_t v___x_45_; 
v___x_44_ = 11;
v___x_45_ = l_Lean_SQLite_isErrorCode(v_e_43_, v___x_44_);
if (v___x_45_ == 0)
{
uint32_t v___x_46_; uint8_t v___x_47_; 
v___x_46_ = 26;
v___x_47_ = l_Lean_SQLite_isErrorCode(v_e_43_, v___x_46_);
return v___x_47_;
}
else
{
return v___x_45_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_isCorruptionError___boxed(lean_object* v_e_48_){
_start:
{
uint8_t v_res_49_; lean_object* v_r_50_; 
v_res_49_ = l_Lean_SQLite_isCorruptionError(v_e_48_);
lean_dec(v_e_48_);
v_r_50_ = lean_box(v_res_49_);
return v_r_50_;
}
}
static lean_object* _init_l_Lean_SQLite_ConnectionImpl(void){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = lean_box(0);
return v___x_51_;
}
}
static lean_object* _init_l_Lean_SQLite_StatementImpl(void){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = lean_box(0);
return v___x_52_;
}
}
static uint32_t _init_l_Lean_SQLite_OpenFlags_readOnly(void){
_start:
{
uint32_t v___x_53_; 
v___x_53_ = 1;
return v___x_53_;
}
}
static uint32_t _init_l_Lean_SQLite_OpenFlags_readWrite(void){
_start:
{
uint32_t v___x_54_; 
v___x_54_ = 2;
return v___x_54_;
}
}
static uint32_t _init_l_Lean_SQLite_OpenFlags_create(void){
_start:
{
uint32_t v___x_55_; 
v___x_55_ = 4;
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_openRaw___boxed(lean_object* v_uri_59_, lean_object* v_flags_60_, lean_object* v_a_00___x40___internal___hyg_61_){
_start:
{
uint32_t v_flags_boxed_62_; lean_object* v_res_63_; 
v_flags_boxed_62_ = lean_unbox_uint32(v_flags_60_);
lean_dec(v_flags_60_);
v_res_63_ = lean_sqlite_open(v_uri_59_, v_flags_boxed_62_);
lean_dec_ref(v_uri_59_);
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_setTempDirectory___boxed(lean_object* v_dir_66_, lean_object* v_a_00___x40___internal___hyg_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = lean_sqlite_set_temp_directory(v_dir_66_);
lean_dec_ref(v_dir_66_);
return v_res_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_close___boxed(lean_object* v_db_71_, lean_object* v_a_00___x40___internal___hyg_72_){
_start:
{
lean_object* v_res_73_; 
v_res_73_ = lean_sqlite_close(v_db_71_);
lean_dec(v_db_71_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_exec___boxed(lean_object* v_db_77_, lean_object* v_sql_78_, lean_object* v_a_00___x40___internal___hyg_79_){
_start:
{
lean_object* v_res_80_; 
v_res_80_ = lean_sqlite_exec(v_db_77_, v_sql_78_);
lean_dec_ref(v_sql_78_);
lean_dec(v_db_77_);
return v_res_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_prepare___boxed(lean_object* v_db_85_, lean_object* v_sql_86_, lean_object* v_isPersistent_87_, lean_object* v_a_00___x40___internal___hyg_88_){
_start:
{
uint8_t v_isPersistent_boxed_89_; lean_object* v_res_90_; 
v_isPersistent_boxed_89_ = lean_unbox(v_isPersistent_87_);
v_res_90_ = lean_sqlite_prepare(v_db_85_, v_sql_86_, v_isPersistent_boxed_89_);
lean_dec_ref(v_sql_86_);
lean_dec(v_db_85_);
return v_res_90_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_setBusyTimeout___boxed(lean_object* v_db_94_, lean_object* v_ms_95_, lean_object* v_a_00___x40___internal___hyg_96_){
_start:
{
uint32_t v_ms_boxed_97_; lean_object* v_res_98_; 
v_ms_boxed_97_ = lean_unbox_uint32(v_ms_95_);
lean_dec(v_ms_95_);
v_res_98_ = lean_sqlite_busy_timeout(v_db_94_, v_ms_boxed_97_);
lean_dec(v_db_94_);
return v_res_98_;
}
}
static uint32_t _init_l_Lean_SQLite_Limit_length(void){
_start:
{
uint32_t v___x_99_; 
v___x_99_ = 0;
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_setLimit___boxed(lean_object* v_db_104_, lean_object* v_id_105_, lean_object* v_value_106_, lean_object* v_a_00___x40___internal___hyg_107_){
_start:
{
uint32_t v_id_boxed_108_; uint32_t v_value_boxed_109_; uint32_t v_res_110_; lean_object* v_r_111_; 
v_id_boxed_108_ = lean_unbox_uint32(v_id_105_);
lean_dec(v_id_105_);
v_value_boxed_109_ = lean_unbox_uint32(v_value_106_);
lean_dec(v_value_106_);
v_res_110_ = lean_sqlite_limit(v_db_104_, v_id_boxed_108_, v_value_boxed_109_);
lean_dec(v_db_104_);
v_r_111_ = lean_box_uint32(v_res_110_);
return v_r_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_interrupt___boxed(lean_object* v_db_114_, lean_object* v_a_00___x40___internal___hyg_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = lean_sqlite_interrupt(v_db_114_);
lean_dec(v_db_114_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_errorCode___boxed(lean_object* v_db_119_, lean_object* v_a_00___x40___internal___hyg_120_){
_start:
{
uint32_t v_res_121_; lean_object* v_r_122_; 
v_res_121_ = lean_sqlite_error_code(v_db_119_);
lean_dec(v_db_119_);
v_r_122_ = lean_box_uint32(v_res_121_);
return v_r_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_changes___boxed(lean_object* v_db_125_, lean_object* v_a_00___x40___internal___hyg_126_){
_start:
{
uint64_t v_res_127_; lean_object* v_r_128_; 
v_res_127_ = lean_sqlite_changes(v_db_125_);
lean_dec(v_db_125_);
v_r_128_ = lean_box_uint64(v_res_127_);
return v_r_128_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_lastInsertRowid___boxed(lean_object* v_db_131_, lean_object* v_a_00___x40___internal___hyg_132_){
_start:
{
uint64_t v_res_133_; lean_object* v_r_134_; 
v_res_133_ = lean_sqlite_last_insert_rowid(v_db_131_);
lean_dec(v_db_131_);
v_r_134_ = lean_box_uint64(v_res_133_);
return v_r_134_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_isAutocommit___boxed(lean_object* v_db_137_, lean_object* v_a_00___x40___internal___hyg_138_){
_start:
{
uint8_t v_res_139_; lean_object* v_r_140_; 
v_res_139_ = lean_sqlite_get_autocommit(v_db_137_);
lean_dec(v_db_137_);
v_r_140_ = lean_box(v_res_139_);
return v_r_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindInt64___boxed(lean_object* v_stmt_145_, lean_object* v_idx_146_, lean_object* v_v_147_, lean_object* v_a_00___x40___internal___hyg_148_){
_start:
{
uint32_t v_idx_boxed_149_; uint64_t v_v_boxed_150_; lean_object* v_res_151_; 
v_idx_boxed_149_ = lean_unbox_uint32(v_idx_146_);
lean_dec(v_idx_146_);
v_v_boxed_150_ = lean_unbox_uint64(v_v_147_);
lean_dec_ref(v_v_147_);
v_res_151_ = lean_sqlite_bind_int64(v_stmt_145_, v_idx_boxed_149_, v_v_boxed_150_);
lean_dec(v_stmt_145_);
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindFloat___boxed(lean_object* v_stmt_156_, lean_object* v_idx_157_, lean_object* v_v_158_, lean_object* v_a_00___x40___internal___hyg_159_){
_start:
{
uint32_t v_idx_boxed_160_; double v_v_boxed_161_; lean_object* v_res_162_; 
v_idx_boxed_160_ = lean_unbox_uint32(v_idx_157_);
lean_dec(v_idx_157_);
v_v_boxed_161_ = lean_unbox_float(v_v_158_);
lean_dec_ref(v_v_158_);
v_res_162_ = lean_sqlite_bind_double(v_stmt_156_, v_idx_boxed_160_, v_v_boxed_161_);
lean_dec(v_stmt_156_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindText___boxed(lean_object* v_stmt_167_, lean_object* v_idx_168_, lean_object* v_v_169_, lean_object* v_a_00___x40___internal___hyg_170_){
_start:
{
uint32_t v_idx_boxed_171_; lean_object* v_res_172_; 
v_idx_boxed_171_ = lean_unbox_uint32(v_idx_168_);
lean_dec(v_idx_168_);
v_res_172_ = lean_sqlite_bind_text(v_stmt_167_, v_idx_boxed_171_, v_v_169_);
lean_dec_ref(v_v_169_);
lean_dec(v_stmt_167_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindBlob___boxed(lean_object* v_stmt_177_, lean_object* v_idx_178_, lean_object* v_v_179_, lean_object* v_a_00___x40___internal___hyg_180_){
_start:
{
uint32_t v_idx_boxed_181_; lean_object* v_res_182_; 
v_idx_boxed_181_ = lean_unbox_uint32(v_idx_178_);
lean_dec(v_idx_178_);
v_res_182_ = lean_sqlite_bind_blob(v_stmt_177_, v_idx_boxed_181_, v_v_179_);
lean_dec_ref(v_v_179_);
lean_dec(v_stmt_177_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindNull___boxed(lean_object* v_stmt_186_, lean_object* v_idx_187_, lean_object* v_a_00___x40___internal___hyg_188_){
_start:
{
uint32_t v_idx_boxed_189_; lean_object* v_res_190_; 
v_idx_boxed_189_ = lean_unbox_uint32(v_idx_187_);
lean_dec(v_idx_187_);
v_res_190_ = lean_sqlite_bind_null(v_stmt_186_, v_idx_boxed_189_);
lean_dec(v_stmt_186_);
return v_res_190_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_isReadOnly___boxed(lean_object* v_stmt_193_, lean_object* v_a_00___x40___internal___hyg_194_){
_start:
{
uint8_t v_res_195_; lean_object* v_r_196_; 
v_res_195_ = lean_sqlite_stmt_readonly(v_stmt_193_);
lean_dec(v_stmt_193_);
v_r_196_ = lean_box(v_res_195_);
return v_r_196_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_step___boxed(lean_object* v_stmt_199_, lean_object* v_a_00___x40___internal___hyg_200_){
_start:
{
lean_object* v_res_201_; 
v_res_201_ = lean_sqlite_step(v_stmt_199_);
lean_dec(v_stmt_199_);
return v_res_201_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_reset___boxed(lean_object* v_stmt_204_, lean_object* v_a_00___x40___internal___hyg_205_){
_start:
{
lean_object* v_res_206_; 
v_res_206_ = lean_sqlite_reset(v_stmt_204_);
lean_dec(v_stmt_204_);
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_SQLite_0__Lean_SQLite_Statement_columnTypeRaw___boxed(lean_object* v_stmt_210_, lean_object* v_idx_211_, lean_object* v_a_00___x40___internal___hyg_212_){
_start:
{
uint32_t v_idx_boxed_213_; uint8_t v_res_214_; lean_object* v_r_215_; 
v_idx_boxed_213_ = lean_unbox_uint32(v_idx_211_);
lean_dec(v_idx_211_);
v_res_214_ = lean_sqlite_column_type(v_stmt_210_, v_idx_boxed_213_);
lean_dec(v_stmt_210_);
v_r_215_ = lean_box(v_res_214_);
return v_r_215_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnInt64___boxed(lean_object* v_stmt_219_, lean_object* v_idx_220_, lean_object* v_a_00___x40___internal___hyg_221_){
_start:
{
uint32_t v_idx_boxed_222_; uint64_t v_res_223_; lean_object* v_r_224_; 
v_idx_boxed_222_ = lean_unbox_uint32(v_idx_220_);
lean_dec(v_idx_220_);
v_res_223_ = lean_sqlite_column_int64(v_stmt_219_, v_idx_boxed_222_);
lean_dec(v_stmt_219_);
v_r_224_ = lean_box_uint64(v_res_223_);
return v_r_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnFloat___boxed(lean_object* v_stmt_228_, lean_object* v_idx_229_, lean_object* v_a_00___x40___internal___hyg_230_){
_start:
{
uint32_t v_idx_boxed_231_; double v_res_232_; lean_object* v_r_233_; 
v_idx_boxed_231_ = lean_unbox_uint32(v_idx_229_);
lean_dec(v_idx_229_);
v_res_232_ = lean_sqlite_column_double(v_stmt_228_, v_idx_boxed_231_);
lean_dec(v_stmt_228_);
v_r_233_ = lean_box_float(v_res_232_);
return v_r_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnText___boxed(lean_object* v_stmt_237_, lean_object* v_idx_238_, lean_object* v_a_00___x40___internal___hyg_239_){
_start:
{
uint32_t v_idx_boxed_240_; lean_object* v_res_241_; 
v_idx_boxed_240_ = lean_unbox_uint32(v_idx_238_);
lean_dec(v_idx_238_);
v_res_241_ = lean_sqlite_column_text(v_stmt_237_, v_idx_boxed_240_);
lean_dec(v_stmt_237_);
return v_res_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnBlob___boxed(lean_object* v_stmt_245_, lean_object* v_idx_246_, lean_object* v_a_00___x40___internal___hyg_247_){
_start:
{
uint32_t v_idx_boxed_248_; lean_object* v_res_249_; 
v_idx_boxed_248_ = lean_unbox_uint32(v_idx_246_);
lean_dec(v_idx_246_);
v_res_249_ = lean_sqlite_column_blob(v_stmt_245_, v_idx_boxed_248_);
lean_dec(v_stmt_245_);
return v_res_249_;
}
}
static lean_object* _init_l_Lean_SQLite_nullInt64___closed__0(void){
_start:
{
lean_object* v___x_250_; 
v___x_250_ = lean_uint64_to_nat(9223372036854775808ULL);
return v___x_250_;
}
}
static uint64_t _init_l_Lean_SQLite_nullInt64___closed__1(void){
_start:
{
lean_object* v___x_251_; uint64_t v___x_252_; 
v___x_251_ = lean_obj_once(&l_Lean_SQLite_nullInt64___closed__0, &l_Lean_SQLite_nullInt64___closed__0_once, _init_l_Lean_SQLite_nullInt64___closed__0);
v___x_252_ = lean_int64_of_nat(v___x_251_);
return v___x_252_;
}
}
static uint64_t _init_l_Lean_SQLite_nullInt64___closed__2(void){
_start:
{
uint64_t v___x_253_; uint64_t v___x_254_; 
v___x_253_ = lean_uint64_once(&l_Lean_SQLite_nullInt64___closed__1, &l_Lean_SQLite_nullInt64___closed__1_once, _init_l_Lean_SQLite_nullInt64___closed__1);
v___x_254_ = lean_int64_neg(v___x_253_);
return v___x_254_;
}
}
static uint64_t _init_l_Lean_SQLite_nullInt64(void){
_start:
{
uint64_t v___x_255_; 
v___x_255_ = lean_uint64_once(&l_Lean_SQLite_nullInt64___closed__2, &l_Lean_SQLite_nullInt64___closed__2_once, _init_l_Lean_SQLite_nullInt64___closed__2);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_pushInt64(lean_object* v_rows_256_, uint64_t v_value_257_){
_start:
{
uint8_t v___x_258_; lean_object* v___x_259_; uint64_t v___x_260_; uint64_t v___x_261_; uint8_t v___x_262_; lean_object* v___x_263_; uint64_t v___x_264_; uint64_t v___x_265_; uint8_t v___x_266_; lean_object* v___x_267_; uint64_t v___x_268_; uint64_t v___x_269_; uint8_t v___x_270_; lean_object* v___x_271_; uint64_t v___x_272_; uint64_t v___x_273_; uint8_t v___x_274_; lean_object* v___x_275_; uint64_t v___x_276_; uint64_t v___x_277_; uint8_t v___x_278_; lean_object* v___x_279_; uint64_t v___x_280_; uint64_t v___x_281_; uint8_t v___x_282_; lean_object* v___x_283_; uint64_t v___x_284_; uint64_t v___x_285_; uint8_t v___x_286_; lean_object* v___x_287_; 
v___x_258_ = lean_uint64_to_uint8(v_value_257_);
v___x_259_ = lean_byte_array_push(v_rows_256_, v___x_258_);
v___x_260_ = 8ULL;
v___x_261_ = lean_uint64_shift_right(v_value_257_, v___x_260_);
v___x_262_ = lean_uint64_to_uint8(v___x_261_);
v___x_263_ = lean_byte_array_push(v___x_259_, v___x_262_);
v___x_264_ = 16ULL;
v___x_265_ = lean_uint64_shift_right(v_value_257_, v___x_264_);
v___x_266_ = lean_uint64_to_uint8(v___x_265_);
v___x_267_ = lean_byte_array_push(v___x_263_, v___x_266_);
v___x_268_ = 24ULL;
v___x_269_ = lean_uint64_shift_right(v_value_257_, v___x_268_);
v___x_270_ = lean_uint64_to_uint8(v___x_269_);
v___x_271_ = lean_byte_array_push(v___x_267_, v___x_270_);
v___x_272_ = 32ULL;
v___x_273_ = lean_uint64_shift_right(v_value_257_, v___x_272_);
v___x_274_ = lean_uint64_to_uint8(v___x_273_);
v___x_275_ = lean_byte_array_push(v___x_271_, v___x_274_);
v___x_276_ = 40ULL;
v___x_277_ = lean_uint64_shift_right(v_value_257_, v___x_276_);
v___x_278_ = lean_uint64_to_uint8(v___x_277_);
v___x_279_ = lean_byte_array_push(v___x_275_, v___x_278_);
v___x_280_ = 48ULL;
v___x_281_ = lean_uint64_shift_right(v_value_257_, v___x_280_);
v___x_282_ = lean_uint64_to_uint8(v___x_281_);
v___x_283_ = lean_byte_array_push(v___x_279_, v___x_282_);
v___x_284_ = 56ULL;
v___x_285_ = lean_uint64_shift_right(v_value_257_, v___x_284_);
v___x_286_ = lean_uint64_to_uint8(v___x_285_);
v___x_287_ = lean_byte_array_push(v___x_283_, v___x_286_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_pushInt64___boxed(lean_object* v_rows_288_, lean_object* v_value_289_){
_start:
{
uint64_t v_value_boxed_290_; lean_object* v_res_291_; 
v_value_boxed_290_ = lean_unbox_uint64(v_value_289_);
lean_dec_ref(v_value_289_);
v_res_291_ = l_Lean_SQLite_pushInt64(v_rows_288_, v_value_boxed_290_);
return v_res_291_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_SQLite_0__Lean_SQLite_Statement_runInt64RowsRaw___boxed(lean_object* v_stmt_296_, lean_object* v_ncols_297_, lean_object* v_rows_298_, lean_object* v_a_00___x40___internal___hyg_299_){
_start:
{
uint32_t v_ncols_boxed_300_; lean_object* v_res_301_; 
v_ncols_boxed_300_ = lean_unbox_uint32(v_ncols_297_);
lean_dec(v_ncols_297_);
v_res_301_ = lean_sqlite_run_int64_rows(v_stmt_296_, v_ncols_boxed_300_, v_rows_298_);
lean_dec_ref(v_rows_298_);
lean_dec(v_stmt_296_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_runInt64Rows(lean_object* v_stmt_304_, uint32_t v_ncols_305_, lean_object* v_rows_306_){
_start:
{
uint32_t v___x_320_; uint8_t v___x_321_; 
v___x_320_ = 0;
v___x_321_ = lean_uint32_dec_eq(v_ncols_305_, v___x_320_);
if (v___x_321_ == 0)
{
lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v___x_322_ = lean_byte_array_size(v_rows_306_);
v___x_323_ = lean_unsigned_to_nat(8u);
v___x_324_ = lean_uint32_to_nat(v_ncols_305_);
v___x_325_ = lean_nat_mul(v___x_323_, v___x_324_);
lean_dec(v___x_324_);
v___x_326_ = lean_nat_mod(v___x_322_, v___x_325_);
lean_dec(v___x_325_);
v___x_327_ = lean_unsigned_to_nat(0u);
v___x_328_ = lean_nat_dec_eq(v___x_326_, v___x_327_);
lean_dec(v___x_326_);
if (v___x_328_ == 0)
{
goto v___jp_308_;
}
else
{
lean_object* v___x_329_; 
v___x_329_ = lean_sqlite_run_int64_rows(v_stmt_304_, v_ncols_305_, v_rows_306_);
return v___x_329_;
}
}
else
{
goto v___jp_308_;
}
v___jp_308_:
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_309_ = lean_byte_array_size(v_rows_306_);
v___x_310_ = l_Nat_reprFast(v___x_309_);
v___x_311_ = ((lean_object*)(l_Lean_SQLite_Statement_runInt64Rows___closed__0));
v___x_312_ = lean_string_append(v___x_310_, v___x_311_);
v___x_313_ = lean_uint32_to_nat(v_ncols_305_);
v___x_314_ = l_Nat_reprFast(v___x_313_);
lean_dec(v___x_313_);
v___x_315_ = lean_string_append(v___x_312_, v___x_314_);
lean_dec_ref(v___x_314_);
v___x_316_ = ((lean_object*)(l_Lean_SQLite_Statement_runInt64Rows___closed__1));
v___x_317_ = lean_string_append(v___x_315_, v___x_316_);
v___x_318_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
v___x_319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_319_, 0, v___x_318_);
return v___x_319_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_runInt64Rows___boxed(lean_object* v_stmt_330_, lean_object* v_ncols_331_, lean_object* v_rows_332_, lean_object* v_a_333_){
_start:
{
uint32_t v_ncols_boxed_334_; lean_object* v_res_335_; 
v_ncols_boxed_334_ = lean_unbox_uint32(v_ncols_331_);
lean_dec(v_ncols_331_);
v_res_335_ = l_Lean_SQLite_Statement_runInt64Rows(v_stmt_330_, v_ncols_boxed_334_, v_rows_332_);
lean_dec_ref(v_rows_332_);
lean_dec(v_stmt_330_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_stepInt64Rows___boxed(lean_object* v_stmt_340_, lean_object* v_ncols_341_, lean_object* v_maxRows_342_, lean_object* v_a_00___x40___internal___hyg_343_){
_start:
{
uint32_t v_ncols_boxed_344_; uint32_t v_maxRows_boxed_345_; lean_object* v_res_346_; 
v_ncols_boxed_344_ = lean_unbox_uint32(v_ncols_341_);
lean_dec(v_ncols_341_);
v_maxRows_boxed_345_ = lean_unbox_uint32(v_maxRows_342_);
lean_dec(v_maxRows_342_);
v_res_346_ = lean_sqlite_step_int64_rows(v_stmt_340_, v_ncols_boxed_344_, v_maxRows_boxed_345_);
lean_dec(v_stmt_340_);
return v_res_346_;
}
}
LEAN_EXPORT uint8_t l_Lean_SQLite_Statement_columnIsNull(lean_object* v_stmt_347_, uint32_t v_idx_348_){
_start:
{
uint8_t v___x_350_; uint8_t v___x_351_; uint8_t v___x_352_; 
v___x_350_ = lean_sqlite_column_type(v_stmt_347_, v_idx_348_);
v___x_351_ = 5;
v___x_352_ = lean_uint8_dec_eq(v___x_350_, v___x_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnIsNull___boxed(lean_object* v_stmt_353_, lean_object* v_idx_354_, lean_object* v_a_355_){
_start:
{
uint32_t v_idx_boxed_356_; uint8_t v_res_357_; lean_object* v_r_358_; 
v_idx_boxed_356_ = lean_unbox_uint32(v_idx_354_);
lean_dec(v_idx_354_);
v_res_357_ = l_Lean_SQLite_Statement_columnIsNull(v_stmt_353_, v_idx_boxed_356_);
lean_dec(v_stmt_353_);
v_r_358_ = lean_box(v_res_357_);
return v_r_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnInt64_x3f(lean_object* v_stmt_359_, uint32_t v_idx_360_){
_start:
{
uint8_t v___x_362_; 
v___x_362_ = l_Lean_SQLite_Statement_columnIsNull(v_stmt_359_, v_idx_360_);
if (v___x_362_ == 0)
{
uint64_t v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_363_ = lean_sqlite_column_int64(v_stmt_359_, v_idx_360_);
v___x_364_ = lean_box_uint64(v___x_363_);
v___x_365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_365_, 0, v___x_364_);
return v___x_365_;
}
else
{
lean_object* v___x_366_; 
v___x_366_ = lean_box(0);
return v___x_366_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnInt64_x3f___boxed(lean_object* v_stmt_367_, lean_object* v_idx_368_, lean_object* v_a_369_){
_start:
{
uint32_t v_idx_boxed_370_; lean_object* v_res_371_; 
v_idx_boxed_370_ = lean_unbox_uint32(v_idx_368_);
lean_dec(v_idx_368_);
v_res_371_ = l_Lean_SQLite_Statement_columnInt64_x3f(v_stmt_367_, v_idx_boxed_370_);
lean_dec(v_stmt_367_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnText_x3f(lean_object* v_stmt_372_, uint32_t v_idx_373_){
_start:
{
uint8_t v___x_375_; 
v___x_375_ = l_Lean_SQLite_Statement_columnIsNull(v_stmt_372_, v_idx_373_);
if (v___x_375_ == 0)
{
lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_376_ = lean_sqlite_column_text(v_stmt_372_, v_idx_373_);
v___x_377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_377_, 0, v___x_376_);
return v___x_377_;
}
else
{
lean_object* v___x_378_; 
v___x_378_ = lean_box(0);
return v___x_378_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnText_x3f___boxed(lean_object* v_stmt_379_, lean_object* v_idx_380_, lean_object* v_a_381_){
_start:
{
uint32_t v_idx_boxed_382_; lean_object* v_res_383_; 
v_idx_boxed_382_ = lean_unbox_uint32(v_idx_380_);
lean_dec(v_idx_380_);
v_res_383_ = l_Lean_SQLite_Statement_columnText_x3f(v_stmt_379_, v_idx_boxed_382_);
lean_dec(v_stmt_379_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnNat(lean_object* v_stmt_384_, uint32_t v_idx_385_){
_start:
{
uint64_t v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_387_ = lean_sqlite_column_int64(v_stmt_384_, v_idx_385_);
v___x_388_ = lean_int64_to_int_sint(v___x_387_);
v___x_389_ = l_Int_toNat(v___x_388_);
lean_dec(v___x_388_);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnNat___boxed(lean_object* v_stmt_390_, lean_object* v_idx_391_, lean_object* v_a_392_){
_start:
{
uint32_t v_idx_boxed_393_; lean_object* v_res_394_; 
v_idx_boxed_393_ = lean_unbox_uint32(v_idx_391_);
lean_dec(v_idx_391_);
v_res_394_ = l_Lean_SQLite_Statement_columnNat(v_stmt_390_, v_idx_boxed_393_);
lean_dec(v_stmt_390_);
return v_res_394_;
}
}
static uint64_t _init_l_Lean_SQLite_Statement_columnBool___closed__0(void){
_start:
{
lean_object* v___x_395_; uint64_t v___x_396_; 
v___x_395_ = lean_unsigned_to_nat(0u);
v___x_396_ = lean_int64_of_nat(v___x_395_);
return v___x_396_;
}
}
LEAN_EXPORT uint8_t l_Lean_SQLite_Statement_columnBool(lean_object* v_stmt_397_, uint32_t v_idx_398_){
_start:
{
uint64_t v___x_400_; uint64_t v___x_401_; uint8_t v___x_402_; 
v___x_400_ = lean_sqlite_column_int64(v_stmt_397_, v_idx_398_);
v___x_401_ = lean_uint64_once(&l_Lean_SQLite_Statement_columnBool___closed__0, &l_Lean_SQLite_Statement_columnBool___closed__0_once, _init_l_Lean_SQLite_Statement_columnBool___closed__0);
v___x_402_ = lean_int64_dec_eq(v___x_400_, v___x_401_);
if (v___x_402_ == 0)
{
uint8_t v___x_403_; 
v___x_403_ = 1;
return v___x_403_;
}
else
{
uint8_t v___x_404_; 
v___x_404_ = 0;
return v___x_404_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnBool___boxed(lean_object* v_stmt_405_, lean_object* v_idx_406_, lean_object* v_a_407_){
_start:
{
uint32_t v_idx_boxed_408_; uint8_t v_res_409_; lean_object* v_r_410_; 
v_idx_boxed_408_ = lean_unbox_uint32(v_idx_406_);
lean_dec(v_idx_406_);
v_res_409_ = l_Lean_SQLite_Statement_columnBool(v_stmt_405_, v_idx_boxed_408_);
lean_dec(v_stmt_405_);
v_r_410_ = lean_box(v_res_409_);
return v_r_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption___redArg___lam__0(lean_object* v_inst_423_, lean_object* v_stmt_424_, uint32_t v_idx_425_){
_start:
{
uint8_t v___x_427_; 
v___x_427_ = l_Lean_SQLite_Statement_columnIsNull(v_stmt_424_, v_idx_425_);
if (v___x_427_ == 0)
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_428_ = lean_box_uint32(v_idx_425_);
v___x_429_ = lean_apply_3(v_inst_423_, v_stmt_424_, v___x_428_, lean_box(0));
v___x_430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_430_, 0, v___x_429_);
return v___x_430_;
}
else
{
lean_object* v___x_431_; 
lean_dec(v_stmt_424_);
lean_dec_ref(v_inst_423_);
v___x_431_ = lean_box(0);
return v___x_431_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption___redArg___lam__0___boxed(lean_object* v_inst_432_, lean_object* v_stmt_433_, lean_object* v_idx_434_, lean_object* v___y_435_){
_start:
{
uint32_t v_idx_boxed_436_; lean_object* v_res_437_; 
v_idx_boxed_436_ = lean_unbox_uint32(v_idx_434_);
lean_dec(v_idx_434_);
v_res_437_ = l_Lean_SQLite_instResultColumnOption___redArg___lam__0(v_inst_432_, v_stmt_433_, v_idx_boxed_436_);
return v_res_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption___redArg(lean_object* v_inst_438_){
_start:
{
lean_object* v___f_439_; 
v___f_439_ = lean_alloc_closure((void*)(l_Lean_SQLite_instResultColumnOption___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_439_, 0, v_inst_438_);
return v___f_439_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption(lean_object* v_Column_440_, lean_object* v_inst_441_){
_start:
{
lean_object* v___f_442_; 
v___f_442_ = lean_alloc_closure((void*)(l_Lean_SQLite_instResultColumnOption___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_442_, 0, v_inst_441_);
return v___f_442_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowOfResultColumn___redArg(lean_object* v_inst_443_){
_start:
{
lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_444_ = lean_unsigned_to_nat(1u);
v___x_445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_445_, 0, v___x_444_);
lean_ctor_set(v___x_445_, 1, v_inst_443_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowOfResultColumn(lean_object* v_Column_446_, lean_object* v_inst_447_){
_start:
{
lean_object* v___x_448_; 
v___x_448_ = l_Lean_SQLite_instRowOfResultColumn___redArg(v_inst_447_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd___redArg___lam__0(lean_object* v_read_449_, lean_object* v_width_450_, lean_object* v_read_451_, lean_object* v_stmt_452_, uint32_t v_idx_453_){
_start:
{
lean_object* v___x_455_; lean_object* v___x_456_; uint32_t v___x_457_; uint32_t v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
v___x_455_ = lean_box_uint32(v_idx_453_);
lean_inc(v_stmt_452_);
v___x_456_ = lean_apply_3(v_read_449_, v_stmt_452_, v___x_455_, lean_box(0));
v___x_457_ = lean_uint32_of_nat(v_width_450_);
v___x_458_ = lean_uint32_add(v_idx_453_, v___x_457_);
v___x_459_ = lean_box_uint32(v___x_458_);
v___x_460_ = lean_apply_3(v_read_451_, v_stmt_452_, v___x_459_, lean_box(0));
v___x_461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_461_, 0, v___x_456_);
lean_ctor_set(v___x_461_, 1, v___x_460_);
return v___x_461_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd___redArg___lam__0___boxed(lean_object* v_read_462_, lean_object* v_width_463_, lean_object* v_read_464_, lean_object* v_stmt_465_, lean_object* v_idx_466_, lean_object* v___y_467_){
_start:
{
uint32_t v_idx_boxed_468_; lean_object* v_res_469_; 
v_idx_boxed_468_ = lean_unbox_uint32(v_idx_466_);
lean_dec(v_idx_466_);
v_res_469_ = l_Lean_SQLite_instRowProd___redArg___lam__0(v_read_462_, v_width_463_, v_read_464_, v_stmt_465_, v_idx_boxed_468_);
lean_dec(v_width_463_);
return v_res_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd___redArg(lean_object* v_inst_470_, lean_object* v_inst_471_){
_start:
{
lean_object* v_width_472_; lean_object* v_read_473_; lean_object* v_width_474_; lean_object* v_read_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_484_; 
v_width_472_ = lean_ctor_get(v_inst_470_, 0);
lean_inc(v_width_472_);
v_read_473_ = lean_ctor_get(v_inst_470_, 1);
lean_inc_ref(v_read_473_);
lean_dec_ref(v_inst_470_);
v_width_474_ = lean_ctor_get(v_inst_471_, 0);
v_read_475_ = lean_ctor_get(v_inst_471_, 1);
v_isSharedCheck_484_ = !lean_is_exclusive(v_inst_471_);
if (v_isSharedCheck_484_ == 0)
{
v___x_477_ = v_inst_471_;
v_isShared_478_ = v_isSharedCheck_484_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_read_475_);
lean_inc(v_width_474_);
lean_dec(v_inst_471_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_484_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v___f_479_; lean_object* v___x_480_; lean_object* v___x_482_; 
lean_inc(v_width_472_);
v___f_479_ = lean_alloc_closure((void*)(l_Lean_SQLite_instRowProd___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_479_, 0, v_read_473_);
lean_closure_set(v___f_479_, 1, v_width_472_);
lean_closure_set(v___f_479_, 2, v_read_475_);
v___x_480_ = lean_nat_add(v_width_472_, v_width_474_);
lean_dec(v_width_474_);
lean_dec(v_width_472_);
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 1, v___f_479_);
lean_ctor_set(v___x_477_, 0, v___x_480_);
v___x_482_ = v___x_477_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_483_; 
v_reuseFailAlloc_483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_483_, 0, v___x_480_);
lean_ctor_set(v_reuseFailAlloc_483_, 1, v___f_479_);
v___x_482_ = v_reuseFailAlloc_483_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
return v___x_482_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd(lean_object* v_First_485_, lean_object* v_Rest_486_, lean_object* v_inst_487_, lean_object* v_inst_488_){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = l_Lean_SQLite_instRowProd___redArg(v_inst_487_, v_inst_488_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row___redArg(lean_object* v_stmt_490_, lean_object* v_inst_491_, uint32_t v_first_492_){
_start:
{
lean_object* v_read_494_; lean_object* v___x_495_; lean_object* v___x_496_; 
v_read_494_ = lean_ctor_get(v_inst_491_, 1);
lean_inc_ref(v_read_494_);
lean_dec_ref(v_inst_491_);
v___x_495_ = lean_box_uint32(v_first_492_);
v___x_496_ = lean_apply_3(v_read_494_, v_stmt_490_, v___x_495_, lean_box(0));
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row___redArg___boxed(lean_object* v_stmt_497_, lean_object* v_inst_498_, lean_object* v_first_499_, lean_object* v_a_500_){
_start:
{
uint32_t v_first_boxed_501_; lean_object* v_res_502_; 
v_first_boxed_501_ = lean_unbox_uint32(v_first_499_);
lean_dec(v_first_499_);
v_res_502_ = l_Lean_SQLite_Statement_row___redArg(v_stmt_497_, v_inst_498_, v_first_boxed_501_);
return v_res_502_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row(lean_object* v_stmt_503_, lean_object* v_Result_504_, lean_object* v_inst_505_, uint32_t v_first_506_){
_start:
{
lean_object* v_read_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v_read_508_ = lean_ctor_get(v_inst_505_, 1);
lean_inc_ref(v_read_508_);
lean_dec_ref(v_inst_505_);
v___x_509_ = lean_box_uint32(v_first_506_);
v___x_510_ = lean_apply_3(v_read_508_, v_stmt_503_, v___x_509_, lean_box(0));
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row___boxed(lean_object* v_stmt_511_, lean_object* v_Result_512_, lean_object* v_inst_513_, lean_object* v_first_514_, lean_object* v_a_515_){
_start:
{
uint32_t v_first_boxed_516_; lean_object* v_res_517_; 
v_first_boxed_516_ = lean_unbox_uint32(v_first_514_);
lean_dec(v_first_514_);
v_res_517_ = l_Lean_SQLite_Statement_row(v_stmt_511_, v_Result_512_, v_inst_513_, v_first_boxed_516_);
return v_res_517_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorIdx___impl(lean_object* v_x_518_){
_start:
{
lean_object* v___x_519_; 
v___x_519_ = lean_obj_tag_nat(v_x_518_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorIdx___impl___boxed(lean_object* v_x_520_){
_start:
{
lean_object* v_res_521_; 
v_res_521_ = l_Lean_SQLite_Value_ctorIdx___impl(v_x_520_);
lean_dec(v_x_520_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorElim___redArg(lean_object* v_t_522_, lean_object* v_k_523_){
_start:
{
switch(lean_obj_tag(v_t_522_))
{
case 0:
{
return v_k_523_;
}
case 1:
{
uint64_t v_v_524_; lean_object* v___x_525_; lean_object* v___x_526_; 
v_v_524_ = lean_ctor_get_uint64(v_t_522_, 0);
lean_dec_ref_known(v_t_522_, 0);
v___x_525_ = lean_box_uint64(v_v_524_);
v___x_526_ = lean_apply_1(v_k_523_, v___x_525_);
return v___x_526_;
}
case 2:
{
double v_v_527_; lean_object* v___x_528_; lean_object* v___x_529_; 
v_v_527_ = lean_ctor_get_float(v_t_522_, 0);
lean_dec_ref_known(v_t_522_, 0);
v___x_528_ = lean_box_float(v_v_527_);
v___x_529_ = lean_apply_1(v_k_523_, v___x_528_);
return v___x_529_;
}
default: 
{
lean_object* v_v_530_; lean_object* v___x_531_; 
v_v_530_ = lean_ctor_get(v_t_522_, 0);
lean_inc_ref(v_v_530_);
lean_dec(v_t_522_);
v___x_531_ = lean_apply_1(v_k_523_, v_v_530_);
return v___x_531_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorElim(lean_object* v_motive_532_, lean_object* v_ctorIdx_533_, lean_object* v_t_534_, lean_object* v_h_535_, lean_object* v_k_536_){
_start:
{
lean_object* v___x_537_; 
v___x_537_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_534_, v_k_536_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorElim___boxed(lean_object* v_motive_538_, lean_object* v_ctorIdx_539_, lean_object* v_t_540_, lean_object* v_h_541_, lean_object* v_k_542_){
_start:
{
lean_object* v_res_543_; 
v_res_543_ = l_Lean_SQLite_Value_ctorElim(v_motive_538_, v_ctorIdx_539_, v_t_540_, v_h_541_, v_k_542_);
lean_dec(v_ctorIdx_539_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_null_elim___redArg(lean_object* v_t_544_, lean_object* v_null_545_){
_start:
{
lean_object* v___x_546_; 
v___x_546_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_544_, v_null_545_);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_null_elim(lean_object* v_motive_547_, lean_object* v_t_548_, lean_object* v_h_549_, lean_object* v_null_550_){
_start:
{
lean_object* v___x_551_; 
v___x_551_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_548_, v_null_550_);
return v___x_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_int_elim___redArg(lean_object* v_t_552_, lean_object* v_int_553_){
_start:
{
lean_object* v___x_554_; 
v___x_554_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_552_, v_int_553_);
return v___x_554_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_int_elim(lean_object* v_motive_555_, lean_object* v_t_556_, lean_object* v_h_557_, lean_object* v_int_558_){
_start:
{
lean_object* v___x_559_; 
v___x_559_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_556_, v_int_558_);
return v___x_559_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_float_elim___redArg(lean_object* v_t_560_, lean_object* v_float_561_){
_start:
{
lean_object* v___x_562_; 
v___x_562_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_560_, v_float_561_);
return v___x_562_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_float_elim(lean_object* v_motive_563_, lean_object* v_t_564_, lean_object* v_h_565_, lean_object* v_float_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_564_, v_float_566_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_text_elim___redArg(lean_object* v_t_568_, lean_object* v_text_569_){
_start:
{
lean_object* v___x_570_; 
v___x_570_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_568_, v_text_569_);
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_text_elim(lean_object* v_motive_571_, lean_object* v_t_572_, lean_object* v_h_573_, lean_object* v_text_574_){
_start:
{
lean_object* v___x_575_; 
v___x_575_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_572_, v_text_574_);
return v___x_575_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_blob_elim___redArg(lean_object* v_t_576_, lean_object* v_blob_577_){
_start:
{
lean_object* v___x_578_; 
v___x_578_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_576_, v_blob_577_);
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_blob_elim(lean_object* v_motive_579_, lean_object* v_t_580_, lean_object* v_h_581_, lean_object* v_blob_582_){
_start:
{
lean_object* v___x_583_; 
v___x_583_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_580_, v_blob_582_);
return v___x_583_;
}
}
static lean_object* _init_l_Lean_SQLite_instInhabitedValue_default(void){
_start:
{
lean_object* v___x_584_; 
v___x_584_ = lean_box(0);
return v___x_584_;
}
}
static lean_object* _init_l_Lean_SQLite_instInhabitedValue(void){
_start:
{
lean_object* v___x_585_; 
v___x_585_ = lean_box(0);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instCoeStringValue___lam__0(lean_object* v_v_586_){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_587_, 0, v_v_586_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instCoeInt64Value___lam__0(uint64_t v_v_590_){
_start:
{
lean_object* v___x_591_; 
v___x_591_ = lean_alloc_ctor(1, 0, 8);
lean_ctor_set_uint64(v___x_591_, 0, v_v_590_);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instCoeInt64Value___lam__0___boxed(lean_object* v_v_592_){
_start:
{
uint64_t v_v_boxed_593_; lean_object* v_res_594_; 
v_v_boxed_593_ = lean_unbox_uint64(v_v_592_);
lean_dec_ref(v_v_592_);
v_res_594_ = l_Lean_SQLite_instCoeInt64Value___lam__0(v_v_boxed_593_);
return v_res_594_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofNat(lean_object* v_n_597_){
_start:
{
uint64_t v___x_598_; lean_object* v___x_599_; 
v___x_598_ = lean_int64_of_nat(v_n_597_);
v___x_599_ = lean_alloc_ctor(1, 0, 8);
lean_ctor_set_uint64(v___x_599_, 0, v___x_598_);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofNat___boxed(lean_object* v_n_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l_Lean_SQLite_Value_ofNat(v_n_600_);
lean_dec(v_n_600_);
return v_res_601_;
}
}
static lean_object* _init_l_Lean_SQLite_Value_ofBool___closed__0(void){
_start:
{
uint64_t v___x_602_; lean_object* v___x_603_; 
v___x_602_ = lean_uint64_once(&l_Lean_SQLite_Statement_columnBool___closed__0, &l_Lean_SQLite_Statement_columnBool___closed__0_once, _init_l_Lean_SQLite_Statement_columnBool___closed__0);
v___x_603_ = lean_alloc_ctor(1, 0, 8);
lean_ctor_set_uint64(v___x_603_, 0, v___x_602_);
return v___x_603_;
}
}
static uint64_t _init_l_Lean_SQLite_Value_ofBool___closed__1(void){
_start:
{
lean_object* v___x_604_; uint64_t v___x_605_; 
v___x_604_ = lean_unsigned_to_nat(1u);
v___x_605_ = lean_int64_of_nat(v___x_604_);
return v___x_605_;
}
}
static lean_object* _init_l_Lean_SQLite_Value_ofBool___closed__2(void){
_start:
{
uint64_t v___x_606_; lean_object* v___x_607_; 
v___x_606_ = lean_uint64_once(&l_Lean_SQLite_Value_ofBool___closed__1, &l_Lean_SQLite_Value_ofBool___closed__1_once, _init_l_Lean_SQLite_Value_ofBool___closed__1);
v___x_607_ = lean_alloc_ctor(1, 0, 8);
lean_ctor_set_uint64(v___x_607_, 0, v___x_606_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofBool(uint8_t v_b_608_){
_start:
{
if (v_b_608_ == 0)
{
lean_object* v___x_609_; 
v___x_609_ = lean_obj_once(&l_Lean_SQLite_Value_ofBool___closed__0, &l_Lean_SQLite_Value_ofBool___closed__0_once, _init_l_Lean_SQLite_Value_ofBool___closed__0);
return v___x_609_;
}
else
{
lean_object* v___x_610_; 
v___x_610_ = lean_obj_once(&l_Lean_SQLite_Value_ofBool___closed__2, &l_Lean_SQLite_Value_ofBool___closed__2_once, _init_l_Lean_SQLite_Value_ofBool___closed__2);
return v___x_610_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofBool___boxed(lean_object* v_b_611_){
_start:
{
uint8_t v_b_boxed_612_; lean_object* v_res_613_; 
v_b_boxed_612_ = lean_unbox(v_b_611_);
v_res_613_ = l_Lean_SQLite_Value_ofBool(v_b_boxed_612_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofOption___redArg(lean_object* v_f_614_, lean_object* v_x_615_){
_start:
{
if (lean_obj_tag(v_x_615_) == 0)
{
lean_object* v___x_616_; 
lean_dec_ref(v_f_614_);
v___x_616_ = lean_box(0);
return v___x_616_;
}
else
{
lean_object* v_val_617_; lean_object* v___x_618_; 
v_val_617_ = lean_ctor_get(v_x_615_, 0);
lean_inc(v_val_617_);
lean_dec_ref_known(v_x_615_, 1);
v___x_618_ = lean_apply_1(v_f_614_, v_val_617_);
return v___x_618_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofOption(lean_object* v_Inner_619_, lean_object* v_f_620_, lean_object* v_x_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l_Lean_SQLite_Value_ofOption___redArg(v_f_620_, v_x_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bind(lean_object* v_stmt_623_, uint32_t v_idx_624_, lean_object* v_x_625_){
_start:
{
switch(lean_obj_tag(v_x_625_))
{
case 0:
{
lean_object* v___x_627_; 
v___x_627_ = lean_sqlite_bind_null(v_stmt_623_, v_idx_624_);
return v___x_627_;
}
case 1:
{
uint64_t v_v_628_; lean_object* v___x_629_; 
v_v_628_ = lean_ctor_get_uint64(v_x_625_, 0);
v___x_629_ = lean_sqlite_bind_int64(v_stmt_623_, v_idx_624_, v_v_628_);
return v___x_629_;
}
case 2:
{
double v_v_630_; lean_object* v___x_631_; 
v_v_630_ = lean_ctor_get_float(v_x_625_, 0);
v___x_631_ = lean_sqlite_bind_double(v_stmt_623_, v_idx_624_, v_v_630_);
return v___x_631_;
}
case 3:
{
lean_object* v_v_632_; lean_object* v___x_633_; 
v_v_632_ = lean_ctor_get(v_x_625_, 0);
v___x_633_ = lean_sqlite_bind_text(v_stmt_623_, v_idx_624_, v_v_632_);
return v___x_633_;
}
default: 
{
lean_object* v_v_634_; lean_object* v___x_635_; 
v_v_634_ = lean_ctor_get(v_x_625_, 0);
v___x_635_ = lean_sqlite_bind_blob(v_stmt_623_, v_idx_624_, v_v_634_);
return v___x_635_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bind___boxed(lean_object* v_stmt_636_, lean_object* v_idx_637_, lean_object* v_x_638_, lean_object* v_a_639_){
_start:
{
uint32_t v_idx_boxed_640_; lean_object* v_res_641_; 
v_idx_boxed_640_ = lean_unbox_uint32(v_idx_637_);
lean_dec(v_idx_637_);
v_res_641_ = l_Lean_SQLite_Statement_bind(v_stmt_636_, v_idx_boxed_640_, v_x_638_);
lean_dec(v_x_638_);
lean_dec(v_stmt_636_);
return v_res_641_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg(lean_object* v_vs_642_, lean_object* v_stmt_643_, lean_object* v_range_644_, lean_object* v_b_645_, lean_object* v_i_646_){
_start:
{
lean_object* v_stop_648_; lean_object* v_step_649_; uint8_t v___x_650_; 
v_stop_648_ = lean_ctor_get(v_range_644_, 1);
v_step_649_ = lean_ctor_get(v_range_644_, 2);
v___x_650_ = lean_nat_dec_lt(v_i_646_, v_stop_648_);
if (v___x_650_ == 0)
{
lean_object* v___x_651_; 
lean_dec(v_i_646_);
v___x_651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_651_, 0, v_b_645_);
return v___x_651_;
}
else
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; uint32_t v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_652_ = lean_unsigned_to_nat(1u);
v___x_653_ = lean_box(0);
v___x_654_ = lean_nat_add(v_i_646_, v___x_652_);
v___x_655_ = lean_uint32_of_nat(v___x_654_);
lean_dec(v___x_654_);
v___x_656_ = lean_array_fget_borrowed(v_vs_642_, v_i_646_);
v___x_657_ = l_Lean_SQLite_Statement_bind(v_stmt_643_, v___x_655_, v___x_656_);
if (lean_obj_tag(v___x_657_) == 0)
{
lean_object* v___x_658_; 
lean_dec_ref_known(v___x_657_, 1);
v___x_658_ = lean_nat_add(v_i_646_, v_step_649_);
lean_dec(v_i_646_);
v_b_645_ = v___x_653_;
v_i_646_ = v___x_658_;
goto _start;
}
else
{
lean_dec(v_i_646_);
return v___x_657_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg___boxed(lean_object* v_vs_660_, lean_object* v_stmt_661_, lean_object* v_range_662_, lean_object* v_b_663_, lean_object* v_i_664_, lean_object* v___y_665_){
_start:
{
lean_object* v_res_666_; 
v_res_666_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg(v_vs_660_, v_stmt_661_, v_range_662_, v_b_663_, v_i_664_);
lean_dec_ref(v_range_662_);
lean_dec(v_stmt_661_);
lean_dec_ref(v_vs_660_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindAll(lean_object* v_stmt_667_, lean_object* v_vs_668_){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_670_ = lean_unsigned_to_nat(0u);
v___x_671_ = lean_array_get_size(v_vs_668_);
v___x_672_ = lean_unsigned_to_nat(1u);
v___x_673_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_673_, 0, v___x_670_);
lean_ctor_set(v___x_673_, 1, v___x_671_);
lean_ctor_set(v___x_673_, 2, v___x_672_);
v___x_674_ = lean_box(0);
v___x_675_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg(v_vs_668_, v_stmt_667_, v___x_673_, v___x_674_, v___x_670_);
lean_dec_ref_known(v___x_673_, 3);
if (lean_obj_tag(v___x_675_) == 0)
{
lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_682_; 
v_isSharedCheck_682_ = !lean_is_exclusive(v___x_675_);
if (v_isSharedCheck_682_ == 0)
{
lean_object* v_unused_683_; 
v_unused_683_ = lean_ctor_get(v___x_675_, 0);
lean_dec(v_unused_683_);
v___x_677_ = v___x_675_;
v_isShared_678_ = v_isSharedCheck_682_;
goto v_resetjp_676_;
}
else
{
lean_dec(v___x_675_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_682_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
lean_object* v___x_680_; 
if (v_isShared_678_ == 0)
{
lean_ctor_set(v___x_677_, 0, v___x_674_);
v___x_680_ = v___x_677_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v___x_674_);
v___x_680_ = v_reuseFailAlloc_681_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
return v___x_680_;
}
}
}
else
{
return v___x_675_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindAll___boxed(lean_object* v_stmt_684_, lean_object* v_vs_685_, lean_object* v_a_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l_Lean_SQLite_Statement_bindAll(v_stmt_684_, v_vs_685_);
lean_dec_ref(v_vs_685_);
lean_dec(v_stmt_684_);
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0(lean_object* v_vs_688_, lean_object* v_stmt_689_, lean_object* v_range_690_, lean_object* v_b_691_, lean_object* v_i_692_, lean_object* v_hs_693_, lean_object* v_hl_694_){
_start:
{
lean_object* v___x_696_; 
v___x_696_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg(v_vs_688_, v_stmt_689_, v_range_690_, v_b_691_, v_i_692_);
return v___x_696_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___boxed(lean_object* v_vs_697_, lean_object* v_stmt_698_, lean_object* v_range_699_, lean_object* v_b_700_, lean_object* v_i_701_, lean_object* v_hs_702_, lean_object* v_hl_703_, lean_object* v___y_704_){
_start:
{
lean_object* v_res_705_; 
v_res_705_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0(v_vs_697_, v_stmt_698_, v_range_699_, v_b_700_, v_i_701_, v_hs_702_, v_hl_703_);
lean_dec_ref(v_range_699_);
lean_dec(v_stmt_698_);
lean_dec_ref(v_vs_697_);
return v_res_705_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run___lam__0(lean_object* v_stmt_706_){
_start:
{
lean_object* v___x_708_; lean_object* v___x_709_; 
v___x_708_ = lean_sqlite_reset(v_stmt_706_);
v___x_709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_709_, 0, v___x_708_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run___lam__0___boxed(lean_object* v_stmt_710_, lean_object* v___y_711_){
_start:
{
lean_object* v_res_712_; 
v_res_712_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_710_);
lean_dec(v_stmt_710_);
return v_res_712_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg(lean_object* v_stmt_713_){
_start:
{
lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_715_ = lean_box(0);
v___x_716_ = lean_sqlite_step(v_stmt_713_);
if (lean_obj_tag(v___x_716_) == 0)
{
lean_object* v_a_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_726_; 
v_a_717_ = lean_ctor_get(v___x_716_, 0);
v_isSharedCheck_726_ = !lean_is_exclusive(v___x_716_);
if (v_isSharedCheck_726_ == 0)
{
v___x_719_ = v___x_716_;
v_isShared_720_ = v_isSharedCheck_726_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_a_717_);
lean_dec(v___x_716_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_726_;
goto v_resetjp_718_;
}
v_resetjp_718_:
{
uint8_t v___x_721_; 
v___x_721_ = lean_unbox(v_a_717_);
lean_dec(v_a_717_);
if (v___x_721_ == 0)
{
lean_object* v___x_723_; 
if (v_isShared_720_ == 0)
{
lean_ctor_set(v___x_719_, 0, v___x_715_);
v___x_723_ = v___x_719_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v___x_715_);
v___x_723_ = v_reuseFailAlloc_724_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
return v___x_723_;
}
}
else
{
lean_del_object(v___x_719_);
goto _start;
}
}
}
else
{
lean_object* v_a_727_; lean_object* v___x_729_; uint8_t v_isShared_730_; uint8_t v_isSharedCheck_734_; 
v_a_727_ = lean_ctor_get(v___x_716_, 0);
v_isSharedCheck_734_ = !lean_is_exclusive(v___x_716_);
if (v_isSharedCheck_734_ == 0)
{
v___x_729_ = v___x_716_;
v_isShared_730_ = v_isSharedCheck_734_;
goto v_resetjp_728_;
}
else
{
lean_inc(v_a_727_);
lean_dec(v___x_716_);
v___x_729_ = lean_box(0);
v_isShared_730_ = v_isSharedCheck_734_;
goto v_resetjp_728_;
}
v_resetjp_728_:
{
lean_object* v___x_732_; 
if (v_isShared_730_ == 0)
{
v___x_732_ = v___x_729_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v_a_727_);
v___x_732_ = v_reuseFailAlloc_733_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
return v___x_732_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg___boxed(lean_object* v_stmt_735_, lean_object* v___y_736_){
_start:
{
lean_object* v_res_737_; 
v_res_737_ = l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg(v_stmt_735_);
lean_dec(v_stmt_735_);
return v_res_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run(lean_object* v_stmt_738_, lean_object* v_vs_739_){
_start:
{
lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_741_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_738_);
lean_dec_ref(v___x_741_);
v___x_742_ = l_Lean_SQLite_Statement_bindAll(v_stmt_738_, v_vs_739_);
if (lean_obj_tag(v___x_742_) == 0)
{
lean_object* v___x_743_; lean_object* v___x_744_; 
lean_dec_ref_known(v___x_742_, 1);
v___x_743_ = lean_box(0);
v___x_744_ = l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg(v_stmt_738_);
if (lean_obj_tag(v___x_744_) == 0)
{
lean_object* v___x_746_; uint8_t v_isShared_747_; uint8_t v_isSharedCheck_752_; 
v_isSharedCheck_752_ = !lean_is_exclusive(v___x_744_);
if (v_isSharedCheck_752_ == 0)
{
lean_object* v_unused_753_; 
v_unused_753_ = lean_ctor_get(v___x_744_, 0);
lean_dec(v_unused_753_);
v___x_746_ = v___x_744_;
v_isShared_747_ = v_isSharedCheck_752_;
goto v_resetjp_745_;
}
else
{
lean_dec(v___x_744_);
v___x_746_ = lean_box(0);
v_isShared_747_ = v_isSharedCheck_752_;
goto v_resetjp_745_;
}
v_resetjp_745_:
{
lean_object* v___x_748_; lean_object* v___x_750_; 
v___x_748_ = lean_sqlite_reset(v_stmt_738_);
if (v_isShared_747_ == 0)
{
lean_ctor_set(v___x_746_, 0, v___x_743_);
v___x_750_ = v___x_746_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v___x_743_);
v___x_750_ = v_reuseFailAlloc_751_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
return v___x_750_;
}
}
}
else
{
lean_object* v_a_754_; lean_object* v___x_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_762_; 
v_a_754_ = lean_ctor_get(v___x_744_, 0);
lean_inc(v_a_754_);
lean_dec_ref_known(v___x_744_, 1);
v___x_755_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_738_);
v_isSharedCheck_762_ = !lean_is_exclusive(v___x_755_);
if (v_isSharedCheck_762_ == 0)
{
lean_object* v_unused_763_; 
v_unused_763_ = lean_ctor_get(v___x_755_, 0);
lean_dec(v_unused_763_);
v___x_757_ = v___x_755_;
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
else
{
lean_dec(v___x_755_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v___x_760_; 
if (v_isShared_758_ == 0)
{
lean_ctor_set_tag(v___x_757_, 1);
lean_ctor_set(v___x_757_, 0, v_a_754_);
v___x_760_ = v___x_757_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_a_754_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
}
}
else
{
return v___x_742_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run___boxed(lean_object* v_stmt_764_, lean_object* v_vs_765_, lean_object* v_a_766_){
_start:
{
lean_object* v_res_767_; 
v_res_767_ = l_Lean_SQLite_Statement_run(v_stmt_764_, v_vs_765_);
lean_dec_ref(v_vs_765_);
lean_dec(v_stmt_764_);
return v_res_767_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0(lean_object* v_stmt_768_, lean_object* v_inst_769_, lean_object* v_a_770_){
_start:
{
lean_object* v___x_772_; 
v___x_772_ = l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg(v_stmt_768_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___boxed(lean_object* v_stmt_773_, lean_object* v_inst_774_, lean_object* v_a_775_, lean_object* v___y_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0(v_stmt_773_, v_inst_774_, v_a_775_);
lean_dec(v_stmt_773_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow___lam__1(lean_object* v_stmt_778_, lean_object* v___x_779_, lean_object* v_f_780_, lean_object* v_b_781_){
_start:
{
lean_object* v___x_783_; 
v___x_783_ = lean_sqlite_step(v_stmt_778_);
if (lean_obj_tag(v___x_783_) == 0)
{
lean_object* v_a_784_; lean_object* v___x_786_; uint8_t v_isShared_787_; uint8_t v_isSharedCheck_811_; 
v_a_784_ = lean_ctor_get(v___x_783_, 0);
v_isSharedCheck_811_ = !lean_is_exclusive(v___x_783_);
if (v_isSharedCheck_811_ == 0)
{
v___x_786_ = v___x_783_;
v_isShared_787_ = v_isSharedCheck_811_;
goto v_resetjp_785_;
}
else
{
lean_inc(v_a_784_);
lean_dec(v___x_783_);
v___x_786_ = lean_box(0);
v_isShared_787_ = v_isSharedCheck_811_;
goto v_resetjp_785_;
}
v_resetjp_785_:
{
uint8_t v___x_788_; 
v___x_788_ = lean_unbox(v_a_784_);
lean_dec(v_a_784_);
if (v___x_788_ == 0)
{
lean_object* v___x_789_; lean_object* v___x_791_; 
lean_dec_ref(v_f_780_);
lean_dec(v_stmt_778_);
v___x_789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_789_, 0, v___x_779_);
if (v_isShared_787_ == 0)
{
lean_ctor_set(v___x_786_, 0, v___x_789_);
v___x_791_ = v___x_786_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v___x_789_);
v___x_791_ = v_reuseFailAlloc_792_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
return v___x_791_;
}
}
else
{
lean_object* v___x_793_; 
lean_del_object(v___x_786_);
v___x_793_ = lean_apply_2(v_f_780_, v_stmt_778_, lean_box(0));
if (lean_obj_tag(v___x_793_) == 0)
{
lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_801_; 
v_isSharedCheck_801_ = !lean_is_exclusive(v___x_793_);
if (v_isSharedCheck_801_ == 0)
{
lean_object* v_unused_802_; 
v_unused_802_ = lean_ctor_get(v___x_793_, 0);
lean_dec(v_unused_802_);
v___x_795_ = v___x_793_;
v_isShared_796_ = v_isSharedCheck_801_;
goto v_resetjp_794_;
}
else
{
lean_dec(v___x_793_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_801_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
lean_object* v___x_797_; lean_object* v___x_799_; 
v___x_797_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_797_, 0, v___x_779_);
if (v_isShared_796_ == 0)
{
lean_ctor_set(v___x_795_, 0, v___x_797_);
v___x_799_ = v___x_795_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v___x_797_);
v___x_799_ = v_reuseFailAlloc_800_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
return v___x_799_;
}
}
}
else
{
lean_object* v_a_803_; lean_object* v___x_805_; uint8_t v_isShared_806_; uint8_t v_isSharedCheck_810_; 
v_a_803_ = lean_ctor_get(v___x_793_, 0);
v_isSharedCheck_810_ = !lean_is_exclusive(v___x_793_);
if (v_isSharedCheck_810_ == 0)
{
v___x_805_ = v___x_793_;
v_isShared_806_ = v_isSharedCheck_810_;
goto v_resetjp_804_;
}
else
{
lean_inc(v_a_803_);
lean_dec(v___x_793_);
v___x_805_ = lean_box(0);
v_isShared_806_ = v_isSharedCheck_810_;
goto v_resetjp_804_;
}
v_resetjp_804_:
{
lean_object* v___x_808_; 
if (v_isShared_806_ == 0)
{
v___x_808_ = v___x_805_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v_a_803_);
v___x_808_ = v_reuseFailAlloc_809_;
goto v_reusejp_807_;
}
v_reusejp_807_:
{
return v___x_808_;
}
}
}
}
}
}
else
{
lean_object* v_a_812_; lean_object* v___x_814_; uint8_t v_isShared_815_; uint8_t v_isSharedCheck_819_; 
lean_dec_ref(v_f_780_);
lean_dec(v_stmt_778_);
v_a_812_ = lean_ctor_get(v___x_783_, 0);
v_isSharedCheck_819_ = !lean_is_exclusive(v___x_783_);
if (v_isSharedCheck_819_ == 0)
{
v___x_814_ = v___x_783_;
v_isShared_815_ = v_isSharedCheck_819_;
goto v_resetjp_813_;
}
else
{
lean_inc(v_a_812_);
lean_dec(v___x_783_);
v___x_814_ = lean_box(0);
v_isShared_815_ = v_isSharedCheck_819_;
goto v_resetjp_813_;
}
v_resetjp_813_:
{
lean_object* v___x_817_; 
if (v_isShared_815_ == 0)
{
v___x_817_ = v___x_814_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_818_; 
v_reuseFailAlloc_818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_818_, 0, v_a_812_);
v___x_817_ = v_reuseFailAlloc_818_;
goto v_reusejp_816_;
}
v_reusejp_816_:
{
return v___x_817_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow___lam__1___boxed(lean_object* v_stmt_820_, lean_object* v___x_821_, lean_object* v_f_822_, lean_object* v_b_823_, lean_object* v___y_824_){
_start:
{
lean_object* v_res_825_; 
v_res_825_ = l_Lean_SQLite_Statement_forEachRow___lam__1(v_stmt_820_, v___x_821_, v_f_822_, v_b_823_);
return v_res_825_;
}
}
static lean_object* _init_l_Lean_SQLite_Statement_forEachRow___closed__0(void){
_start:
{
lean_object* v___x_826_; 
v___x_826_ = l_instMonadEIO___redArg();
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow(lean_object* v_stmt_827_, lean_object* v_vs_828_, lean_object* v_f_829_){
_start:
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_831_ = lean_obj_once(&l_Lean_SQLite_Statement_forEachRow___closed__0, &l_Lean_SQLite_Statement_forEachRow___closed__0_once, _init_l_Lean_SQLite_Statement_forEachRow___closed__0);
v___x_832_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_827_);
lean_dec_ref(v___x_832_);
v___x_833_ = l_Lean_SQLite_Statement_bindAll(v_stmt_827_, v_vs_828_);
if (lean_obj_tag(v___x_833_) == 0)
{
lean_object* v___x_834_; lean_object* v___f_835_; lean_object* v___x_658__overap_836_; lean_object* v___x_837_; 
lean_dec_ref_known(v___x_833_, 1);
v___x_834_ = lean_box(0);
lean_inc(v_stmt_827_);
v___f_835_ = lean_alloc_closure((void*)(l_Lean_SQLite_Statement_forEachRow___lam__1___boxed), 5, 3);
lean_closure_set(v___f_835_, 0, v_stmt_827_);
lean_closure_set(v___f_835_, 1, v___x_834_);
lean_closure_set(v___f_835_, 2, v_f_829_);
v___x_658__overap_836_ = l___private_Init_While_0__repeatM_erased___redArg(v___x_831_, v___f_835_, v___x_834_);
v___x_837_ = lean_apply_1(v___x_658__overap_836_, lean_box(0));
if (lean_obj_tag(v___x_837_) == 0)
{
lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_845_; 
v_isSharedCheck_845_ = !lean_is_exclusive(v___x_837_);
if (v_isSharedCheck_845_ == 0)
{
lean_object* v_unused_846_; 
v_unused_846_ = lean_ctor_get(v___x_837_, 0);
lean_dec(v_unused_846_);
v___x_839_ = v___x_837_;
v_isShared_840_ = v_isSharedCheck_845_;
goto v_resetjp_838_;
}
else
{
lean_dec(v___x_837_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_845_;
goto v_resetjp_838_;
}
v_resetjp_838_:
{
lean_object* v___x_841_; lean_object* v___x_843_; 
v___x_841_ = lean_sqlite_reset(v_stmt_827_);
lean_dec(v_stmt_827_);
if (v_isShared_840_ == 0)
{
lean_ctor_set(v___x_839_, 0, v___x_834_);
v___x_843_ = v___x_839_;
goto v_reusejp_842_;
}
else
{
lean_object* v_reuseFailAlloc_844_; 
v_reuseFailAlloc_844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_844_, 0, v___x_834_);
v___x_843_ = v_reuseFailAlloc_844_;
goto v_reusejp_842_;
}
v_reusejp_842_:
{
return v___x_843_;
}
}
}
else
{
lean_object* v_a_847_; lean_object* v___x_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_855_; 
v_a_847_ = lean_ctor_get(v___x_837_, 0);
lean_inc(v_a_847_);
lean_dec_ref_known(v___x_837_, 1);
v___x_848_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_827_);
lean_dec(v_stmt_827_);
v_isSharedCheck_855_ = !lean_is_exclusive(v___x_848_);
if (v_isSharedCheck_855_ == 0)
{
lean_object* v_unused_856_; 
v_unused_856_ = lean_ctor_get(v___x_848_, 0);
lean_dec(v_unused_856_);
v___x_850_ = v___x_848_;
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
else
{
lean_dec(v___x_848_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_853_; 
if (v_isShared_851_ == 0)
{
lean_ctor_set_tag(v___x_850_, 1);
lean_ctor_set(v___x_850_, 0, v_a_847_);
v___x_853_ = v___x_850_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_a_847_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
return v___x_853_;
}
}
}
}
else
{
lean_dec_ref(v_f_829_);
lean_dec(v_stmt_827_);
return v___x_833_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow___boxed(lean_object* v_stmt_857_, lean_object* v_vs_858_, lean_object* v_f_859_, lean_object* v_a_860_){
_start:
{
lean_object* v_res_861_; 
v_res_861_ = l_Lean_SQLite_Statement_forEachRow(v_stmt_857_, v_vs_858_, v_f_859_);
lean_dec_ref(v_vs_858_);
return v_res_861_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___redArg(lean_object* v_stmt_864_, lean_object* v_vs_865_, lean_object* v_f_866_){
_start:
{
lean_object* v_a_869_; lean_object* v_a_880_; lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_890_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_864_);
lean_dec_ref(v___x_890_);
v___x_891_ = l_Lean_SQLite_Statement_bindAll(v_stmt_864_, v_vs_865_);
if (lean_obj_tag(v___x_891_) == 0)
{
lean_object* v___x_892_; 
lean_dec_ref_known(v___x_891_, 1);
v___x_892_ = lean_sqlite_step(v_stmt_864_);
if (lean_obj_tag(v___x_892_) == 0)
{
lean_object* v_a_893_; lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_912_; 
v_a_893_ = lean_ctor_get(v___x_892_, 0);
v_isSharedCheck_912_ = !lean_is_exclusive(v___x_892_);
if (v_isSharedCheck_912_ == 0)
{
v___x_895_ = v___x_892_;
v_isShared_896_ = v_isSharedCheck_912_;
goto v_resetjp_894_;
}
else
{
lean_inc(v_a_893_);
lean_dec(v___x_892_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_912_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
uint8_t v___x_897_; 
v___x_897_ = lean_unbox(v_a_893_);
lean_dec(v_a_893_);
if (v___x_897_ == 0)
{
lean_object* v___x_898_; 
lean_del_object(v___x_895_);
lean_dec_ref(v_f_866_);
v___x_898_ = ((lean_object*)(l_Lean_SQLite_Statement_firstRow_x3f___redArg___closed__0));
v_a_869_ = v___x_898_;
goto v___jp_868_;
}
else
{
lean_object* v___x_899_; 
lean_inc(v_stmt_864_);
v___x_899_ = lean_apply_2(v_f_866_, v_stmt_864_, lean_box(0));
if (lean_obj_tag(v___x_899_) == 0)
{
lean_object* v_a_900_; lean_object* v___x_902_; uint8_t v_isShared_903_; uint8_t v_isSharedCheck_910_; 
v_a_900_ = lean_ctor_get(v___x_899_, 0);
v_isSharedCheck_910_ = !lean_is_exclusive(v___x_899_);
if (v_isSharedCheck_910_ == 0)
{
v___x_902_ = v___x_899_;
v_isShared_903_ = v_isSharedCheck_910_;
goto v_resetjp_901_;
}
else
{
lean_inc(v_a_900_);
lean_dec(v___x_899_);
v___x_902_ = lean_box(0);
v_isShared_903_ = v_isSharedCheck_910_;
goto v_resetjp_901_;
}
v_resetjp_901_:
{
lean_object* v___x_905_; 
if (v_isShared_903_ == 0)
{
lean_ctor_set_tag(v___x_902_, 1);
v___x_905_ = v___x_902_;
goto v_reusejp_904_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v_a_900_);
v___x_905_ = v_reuseFailAlloc_909_;
goto v_reusejp_904_;
}
v_reusejp_904_:
{
lean_object* v___x_907_; 
if (v_isShared_896_ == 0)
{
lean_ctor_set(v___x_895_, 0, v___x_905_);
v___x_907_ = v___x_895_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v___x_905_);
v___x_907_ = v_reuseFailAlloc_908_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
v_a_869_ = v___x_907_;
goto v___jp_868_;
}
}
}
}
else
{
lean_object* v_a_911_; 
lean_del_object(v___x_895_);
v_a_911_ = lean_ctor_get(v___x_899_, 0);
lean_inc(v_a_911_);
lean_dec_ref_known(v___x_899_, 1);
v_a_880_ = v_a_911_;
goto v___jp_879_;
}
}
}
}
else
{
lean_object* v_a_913_; 
lean_dec_ref(v_f_866_);
v_a_913_ = lean_ctor_get(v___x_892_, 0);
lean_inc(v_a_913_);
lean_dec_ref_known(v___x_892_, 1);
v_a_880_ = v_a_913_;
goto v___jp_879_;
}
}
else
{
lean_object* v_a_914_; lean_object* v___x_916_; uint8_t v_isShared_917_; uint8_t v_isSharedCheck_921_; 
lean_dec_ref(v_f_866_);
lean_dec(v_stmt_864_);
v_a_914_ = lean_ctor_get(v___x_891_, 0);
v_isSharedCheck_921_ = !lean_is_exclusive(v___x_891_);
if (v_isSharedCheck_921_ == 0)
{
v___x_916_ = v___x_891_;
v_isShared_917_ = v_isSharedCheck_921_;
goto v_resetjp_915_;
}
else
{
lean_inc(v_a_914_);
lean_dec(v___x_891_);
v___x_916_ = lean_box(0);
v_isShared_917_ = v_isSharedCheck_921_;
goto v_resetjp_915_;
}
v_resetjp_915_:
{
lean_object* v___x_919_; 
if (v_isShared_917_ == 0)
{
v___x_919_ = v___x_916_;
goto v_reusejp_918_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v_a_914_);
v___x_919_ = v_reuseFailAlloc_920_;
goto v_reusejp_918_;
}
v_reusejp_918_:
{
return v___x_919_;
}
}
}
v___jp_868_:
{
lean_object* v___x_870_; lean_object* v_a_871_; lean_object* v___x_873_; uint8_t v_isShared_874_; uint8_t v_isSharedCheck_878_; 
v___x_870_ = lean_sqlite_reset(v_stmt_864_);
lean_dec(v_stmt_864_);
v_a_871_ = lean_ctor_get(v_a_869_, 0);
v_isSharedCheck_878_ = !lean_is_exclusive(v_a_869_);
if (v_isSharedCheck_878_ == 0)
{
v___x_873_ = v_a_869_;
v_isShared_874_ = v_isSharedCheck_878_;
goto v_resetjp_872_;
}
else
{
lean_inc(v_a_871_);
lean_dec(v_a_869_);
v___x_873_ = lean_box(0);
v_isShared_874_ = v_isSharedCheck_878_;
goto v_resetjp_872_;
}
v_resetjp_872_:
{
lean_object* v___x_876_; 
if (v_isShared_874_ == 0)
{
v___x_876_ = v___x_873_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v_a_871_);
v___x_876_ = v_reuseFailAlloc_877_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
return v___x_876_;
}
}
}
v___jp_879_:
{
lean_object* v___x_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_888_; 
v___x_881_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_864_);
lean_dec(v_stmt_864_);
v_isSharedCheck_888_ = !lean_is_exclusive(v___x_881_);
if (v_isSharedCheck_888_ == 0)
{
lean_object* v_unused_889_; 
v_unused_889_ = lean_ctor_get(v___x_881_, 0);
lean_dec(v_unused_889_);
v___x_883_ = v___x_881_;
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
else
{
lean_dec(v___x_881_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v___x_886_; 
if (v_isShared_884_ == 0)
{
lean_ctor_set_tag(v___x_883_, 1);
lean_ctor_set(v___x_883_, 0, v_a_880_);
v___x_886_ = v___x_883_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_a_880_);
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
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___redArg___boxed(lean_object* v_stmt_922_, lean_object* v_vs_923_, lean_object* v_f_924_, lean_object* v_a_925_){
_start:
{
lean_object* v_res_926_; 
v_res_926_ = l_Lean_SQLite_Statement_firstRow_x3f___redArg(v_stmt_922_, v_vs_923_, v_f_924_);
lean_dec_ref(v_vs_923_);
return v_res_926_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f(lean_object* v_Result_927_, lean_object* v_stmt_928_, lean_object* v_vs_929_, lean_object* v_f_930_){
_start:
{
lean_object* v___x_932_; 
v___x_932_ = l_Lean_SQLite_Statement_firstRow_x3f___redArg(v_stmt_928_, v_vs_929_, v_f_930_);
return v___x_932_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___boxed(lean_object* v_Result_933_, lean_object* v_stmt_934_, lean_object* v_vs_935_, lean_object* v_f_936_, lean_object* v_a_937_){
_start:
{
lean_object* v_res_938_; 
v_res_938_ = l_Lean_SQLite_Statement_firstRow_x3f(v_Result_933_, v_stmt_934_, v_vs_935_, v_f_936_);
lean_dec_ref(v_vs_935_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_SQLite_0__Lean_SQLite_fileUri(lean_object* v_path_940_, uint8_t v_isImmutable_941_){
_start:
{
lean_object* v_path_944_; uint8_t v___x_950_; 
lean_inc_ref(v_path_940_);
v___x_950_ = l_System_FilePath_isAbsolute(v_path_940_);
if (v___x_950_ == 0)
{
lean_object* v___x_951_; 
v___x_951_ = lean_io_current_dir();
if (lean_obj_tag(v___x_951_) == 0)
{
lean_object* v_a_952_; lean_object* v___x_953_; 
v_a_952_ = lean_ctor_get(v___x_951_, 0);
lean_inc(v_a_952_);
lean_dec_ref_known(v___x_951_, 1);
v___x_953_ = l_System_FilePath_join(v_a_952_, v_path_940_);
v_path_944_ = v___x_953_;
goto v___jp_943_;
}
else
{
lean_object* v_a_954_; lean_object* v___x_956_; uint8_t v_isShared_957_; uint8_t v_isSharedCheck_961_; 
lean_dec_ref(v_path_940_);
v_a_954_ = lean_ctor_get(v___x_951_, 0);
v_isSharedCheck_961_ = !lean_is_exclusive(v___x_951_);
if (v_isSharedCheck_961_ == 0)
{
v___x_956_ = v___x_951_;
v_isShared_957_ = v_isSharedCheck_961_;
goto v_resetjp_955_;
}
else
{
lean_inc(v_a_954_);
lean_dec(v___x_951_);
v___x_956_ = lean_box(0);
v_isShared_957_ = v_isSharedCheck_961_;
goto v_resetjp_955_;
}
v_resetjp_955_:
{
lean_object* v___x_959_; 
if (v_isShared_957_ == 0)
{
v___x_959_ = v___x_956_;
goto v_reusejp_958_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v_a_954_);
v___x_959_ = v_reuseFailAlloc_960_;
goto v_reusejp_958_;
}
v_reusejp_958_:
{
return v___x_959_;
}
}
}
}
else
{
v_path_944_ = v_path_940_;
goto v___jp_943_;
}
v___jp_943_:
{
lean_object* v_uri_945_; 
v_uri_945_ = l_System_Uri_pathToUri(v_path_944_);
if (v_isImmutable_941_ == 0)
{
lean_object* v___x_946_; 
v___x_946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_946_, 0, v_uri_945_);
return v___x_946_;
}
else
{
lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_947_ = ((lean_object*)(l___private_Lean_Data_SQLite_0__Lean_SQLite_fileUri___closed__0));
v___x_948_ = lean_string_append(v_uri_945_, v___x_947_);
v___x_949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_949_, 0, v___x_948_);
return v___x_949_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_SQLite_0__Lean_SQLite_fileUri___boxed(lean_object* v_path_962_, lean_object* v_isImmutable_963_, lean_object* v_a_964_){
_start:
{
uint8_t v_isImmutable_boxed_965_; lean_object* v_res_966_; 
v_isImmutable_boxed_965_ = lean_unbox(v_isImmutable_963_);
v_res_966_ = l___private_Lean_Data_SQLite_0__Lean_SQLite_fileUri(v_path_962_, v_isImmutable_boxed_965_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_open(lean_object* v_path_967_, uint8_t v_isReadOnly_968_, uint8_t v_isCreatedIfMissing_969_, uint8_t v_isImmutable_970_){
_start:
{
uint32_t v___y_973_; uint32_t v___y_974_; uint32_t v___y_988_; uint32_t v___y_991_; 
if (v_isReadOnly_968_ == 0)
{
uint32_t v___x_993_; 
v___x_993_ = 2;
v___y_991_ = v___x_993_;
goto v___jp_990_;
}
else
{
uint32_t v___x_994_; 
v___x_994_ = 1;
v___y_991_ = v___x_994_;
goto v___jp_990_;
}
v___jp_972_:
{
uint32_t v_flags_975_; lean_object* v___x_976_; 
v_flags_975_ = lean_uint32_lor(v___y_973_, v___y_974_);
v___x_976_ = l___private_Lean_Data_SQLite_0__Lean_SQLite_fileUri(v_path_967_, v_isImmutable_970_);
if (lean_obj_tag(v___x_976_) == 0)
{
lean_object* v_a_977_; lean_object* v___x_978_; 
v_a_977_ = lean_ctor_get(v___x_976_, 0);
lean_inc(v_a_977_);
lean_dec_ref_known(v___x_976_, 1);
v___x_978_ = lean_sqlite_open(v_a_977_, v_flags_975_);
lean_dec(v_a_977_);
return v___x_978_;
}
else
{
lean_object* v_a_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_986_; 
v_a_979_ = lean_ctor_get(v___x_976_, 0);
v_isSharedCheck_986_ = !lean_is_exclusive(v___x_976_);
if (v_isSharedCheck_986_ == 0)
{
v___x_981_ = v___x_976_;
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_a_979_);
lean_dec(v___x_976_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_984_; 
if (v_isShared_982_ == 0)
{
v___x_984_ = v___x_981_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_a_979_);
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
v___jp_987_:
{
uint32_t v___x_989_; 
v___x_989_ = 0;
v___y_973_ = v___y_988_;
v___y_974_ = v___x_989_;
goto v___jp_972_;
}
v___jp_990_:
{
if (v_isCreatedIfMissing_969_ == 0)
{
v___y_988_ = v___y_991_;
goto v___jp_987_;
}
else
{
if (v_isReadOnly_968_ == 0)
{
uint32_t v___x_992_; 
v___x_992_ = 4;
v___y_973_ = v___y_991_;
v___y_974_ = v___x_992_;
goto v___jp_972_;
}
else
{
v___y_988_ = v___y_991_;
goto v___jp_987_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_open___boxed(lean_object* v_path_995_, lean_object* v_isReadOnly_996_, lean_object* v_isCreatedIfMissing_997_, lean_object* v_isImmutable_998_, lean_object* v_a_999_){
_start:
{
uint8_t v_isReadOnly_boxed_1000_; uint8_t v_isCreatedIfMissing_boxed_1001_; uint8_t v_isImmutable_boxed_1002_; lean_object* v_res_1003_; 
v_isReadOnly_boxed_1000_ = lean_unbox(v_isReadOnly_996_);
v_isCreatedIfMissing_boxed_1001_ = lean_unbox(v_isCreatedIfMissing_997_);
v_isImmutable_boxed_1002_ = lean_unbox(v_isImmutable_998_);
v_res_1003_ = l_Lean_SQLite_Connection_open(v_path_995_, v_isReadOnly_boxed_1000_, v_isCreatedIfMissing_boxed_1001_, v_isImmutable_boxed_1002_);
return v_res_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_run(lean_object* v_db_1004_, lean_object* v_sql_1005_, lean_object* v_vs_1006_){
_start:
{
uint8_t v___x_1008_; lean_object* v___x_1009_; 
v___x_1008_ = 0;
v___x_1009_ = lean_sqlite_prepare(v_db_1004_, v_sql_1005_, v___x_1008_);
if (lean_obj_tag(v___x_1009_) == 0)
{
lean_object* v_a_1010_; lean_object* v___x_1011_; 
v_a_1010_ = lean_ctor_get(v___x_1009_, 0);
lean_inc(v_a_1010_);
lean_dec_ref_known(v___x_1009_, 1);
v___x_1011_ = l_Lean_SQLite_Statement_run(v_a_1010_, v_vs_1006_);
lean_dec(v_a_1010_);
return v___x_1011_;
}
else
{
lean_object* v_a_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1019_; 
v_a_1012_ = lean_ctor_get(v___x_1009_, 0);
v_isSharedCheck_1019_ = !lean_is_exclusive(v___x_1009_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_1014_ = v___x_1009_;
v_isShared_1015_ = v_isSharedCheck_1019_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_a_1012_);
lean_dec(v___x_1009_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1019_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v___x_1017_; 
if (v_isShared_1015_ == 0)
{
v___x_1017_ = v___x_1014_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_a_1012_);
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
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_run___boxed(lean_object* v_db_1020_, lean_object* v_sql_1021_, lean_object* v_vs_1022_, lean_object* v_a_1023_){
_start:
{
lean_object* v_res_1024_; 
v_res_1024_ = l_Lean_SQLite_Connection_run(v_db_1020_, v_sql_1021_, v_vs_1022_);
lean_dec_ref(v_vs_1022_);
lean_dec_ref(v_sql_1021_);
lean_dec(v_db_1020_);
return v_res_1024_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0(lean_object* v_stmt_1027_, lean_object* v_vs_1028_){
_start:
{
lean_object* v_a_1031_; lean_object* v___x_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1081_; 
v___x_1041_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_1027_);
v_isSharedCheck_1081_ = !lean_is_exclusive(v___x_1041_);
if (v_isSharedCheck_1081_ == 0)
{
lean_object* v_unused_1082_; 
v_unused_1082_ = lean_ctor_get(v___x_1041_, 0);
lean_dec(v_unused_1082_);
v___x_1043_ = v___x_1041_;
v_isShared_1044_ = v_isSharedCheck_1081_;
goto v_resetjp_1042_;
}
else
{
lean_dec(v___x_1041_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1081_;
goto v_resetjp_1042_;
}
v___jp_1030_:
{
lean_object* v___x_1032_; lean_object* v_a_1033_; lean_object* v___x_1035_; uint8_t v_isShared_1036_; uint8_t v_isSharedCheck_1040_; 
v___x_1032_ = lean_sqlite_reset(v_stmt_1027_);
v_a_1033_ = lean_ctor_get(v_a_1031_, 0);
v_isSharedCheck_1040_ = !lean_is_exclusive(v_a_1031_);
if (v_isSharedCheck_1040_ == 0)
{
v___x_1035_ = v_a_1031_;
v_isShared_1036_ = v_isSharedCheck_1040_;
goto v_resetjp_1034_;
}
else
{
lean_inc(v_a_1033_);
lean_dec(v_a_1031_);
v___x_1035_ = lean_box(0);
v_isShared_1036_ = v_isSharedCheck_1040_;
goto v_resetjp_1034_;
}
v_resetjp_1034_:
{
lean_object* v___x_1038_; 
if (v_isShared_1036_ == 0)
{
v___x_1038_ = v___x_1035_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v_a_1033_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
v_resetjp_1042_:
{
lean_object* v___x_1045_; 
v___x_1045_ = l_Lean_SQLite_Statement_bindAll(v_stmt_1027_, v_vs_1028_);
if (lean_obj_tag(v___x_1045_) == 0)
{
lean_object* v___x_1046_; 
lean_dec_ref_known(v___x_1045_, 1);
v___x_1046_ = lean_sqlite_step(v_stmt_1027_);
if (lean_obj_tag(v___x_1046_) == 0)
{
lean_object* v_a_1047_; lean_object* v___x_1049_; uint8_t v_isShared_1050_; uint8_t v_isSharedCheck_1062_; 
v_a_1047_ = lean_ctor_get(v___x_1046_, 0);
v_isSharedCheck_1062_ = !lean_is_exclusive(v___x_1046_);
if (v_isSharedCheck_1062_ == 0)
{
v___x_1049_ = v___x_1046_;
v_isShared_1050_ = v_isSharedCheck_1062_;
goto v_resetjp_1048_;
}
else
{
lean_inc(v_a_1047_);
lean_dec(v___x_1046_);
v___x_1049_ = lean_box(0);
v_isShared_1050_ = v_isSharedCheck_1062_;
goto v_resetjp_1048_;
}
v_resetjp_1048_:
{
uint8_t v___x_1051_; 
v___x_1051_ = lean_unbox(v_a_1047_);
lean_dec(v_a_1047_);
if (v___x_1051_ == 0)
{
lean_object* v___x_1052_; 
lean_del_object(v___x_1049_);
lean_del_object(v___x_1043_);
v___x_1052_ = ((lean_object*)(l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0___closed__0));
v_a_1031_ = v___x_1052_;
goto v___jp_1030_;
}
else
{
uint32_t v___x_1053_; uint64_t v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1057_; 
v___x_1053_ = 0;
v___x_1054_ = lean_sqlite_column_int64(v_stmt_1027_, v___x_1053_);
v___x_1055_ = lean_box_uint64(v___x_1054_);
if (v_isShared_1050_ == 0)
{
lean_ctor_set_tag(v___x_1049_, 1);
lean_ctor_set(v___x_1049_, 0, v___x_1055_);
v___x_1057_ = v___x_1049_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v___x_1055_);
v___x_1057_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
lean_object* v___x_1059_; 
if (v_isShared_1044_ == 0)
{
lean_ctor_set(v___x_1043_, 0, v___x_1057_);
v___x_1059_ = v___x_1043_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v___x_1057_);
v___x_1059_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
v_a_1031_ = v___x_1059_;
goto v___jp_1030_;
}
}
}
}
}
else
{
lean_object* v_a_1063_; lean_object* v___x_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1071_; 
lean_del_object(v___x_1043_);
v_a_1063_ = lean_ctor_get(v___x_1046_, 0);
lean_inc(v_a_1063_);
lean_dec_ref_known(v___x_1046_, 1);
v___x_1064_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_1027_);
v_isSharedCheck_1071_ = !lean_is_exclusive(v___x_1064_);
if (v_isSharedCheck_1071_ == 0)
{
lean_object* v_unused_1072_; 
v_unused_1072_ = lean_ctor_get(v___x_1064_, 0);
lean_dec(v_unused_1072_);
v___x_1066_ = v___x_1064_;
v_isShared_1067_ = v_isSharedCheck_1071_;
goto v_resetjp_1065_;
}
else
{
lean_dec(v___x_1064_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1071_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v___x_1069_; 
if (v_isShared_1067_ == 0)
{
lean_ctor_set_tag(v___x_1066_, 1);
lean_ctor_set(v___x_1066_, 0, v_a_1063_);
v___x_1069_ = v___x_1066_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v_a_1063_);
v___x_1069_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1068_;
}
v_reusejp_1068_:
{
return v___x_1069_;
}
}
}
}
else
{
lean_object* v_a_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1080_; 
lean_del_object(v___x_1043_);
v_a_1073_ = lean_ctor_get(v___x_1045_, 0);
v_isSharedCheck_1080_ = !lean_is_exclusive(v___x_1045_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_1075_ = v___x_1045_;
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_a_1073_);
lean_dec(v___x_1045_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v___x_1078_; 
if (v_isShared_1076_ == 0)
{
v___x_1078_ = v___x_1075_;
goto v_reusejp_1077_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v_a_1073_);
v___x_1078_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1077_;
}
v_reusejp_1077_:
{
return v___x_1078_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0___boxed(lean_object* v_stmt_1083_, lean_object* v_vs_1084_, lean_object* v_a_1085_){
_start:
{
lean_object* v_res_1086_; 
v_res_1086_ = l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0(v_stmt_1083_, v_vs_1084_);
lean_dec_ref(v_vs_1084_);
lean_dec(v_stmt_1083_);
return v_res_1086_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_queryInt64_x3f(lean_object* v_db_1087_, lean_object* v_sql_1088_, lean_object* v_vs_1089_){
_start:
{
uint8_t v___x_1091_; lean_object* v___x_1092_; 
v___x_1091_ = 0;
v___x_1092_ = lean_sqlite_prepare(v_db_1087_, v_sql_1088_, v___x_1091_);
if (lean_obj_tag(v___x_1092_) == 0)
{
lean_object* v_a_1093_; lean_object* v___x_1094_; 
v_a_1093_ = lean_ctor_get(v___x_1092_, 0);
lean_inc(v_a_1093_);
lean_dec_ref_known(v___x_1092_, 1);
v___x_1094_ = l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0(v_a_1093_, v_vs_1089_);
lean_dec(v_a_1093_);
return v___x_1094_;
}
else
{
lean_object* v_a_1095_; lean_object* v___x_1097_; uint8_t v_isShared_1098_; uint8_t v_isSharedCheck_1102_; 
v_a_1095_ = lean_ctor_get(v___x_1092_, 0);
v_isSharedCheck_1102_ = !lean_is_exclusive(v___x_1092_);
if (v_isSharedCheck_1102_ == 0)
{
v___x_1097_ = v___x_1092_;
v_isShared_1098_ = v_isSharedCheck_1102_;
goto v_resetjp_1096_;
}
else
{
lean_inc(v_a_1095_);
lean_dec(v___x_1092_);
v___x_1097_ = lean_box(0);
v_isShared_1098_ = v_isSharedCheck_1102_;
goto v_resetjp_1096_;
}
v_resetjp_1096_:
{
lean_object* v___x_1100_; 
if (v_isShared_1098_ == 0)
{
v___x_1100_ = v___x_1097_;
goto v_reusejp_1099_;
}
else
{
lean_object* v_reuseFailAlloc_1101_; 
v_reuseFailAlloc_1101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1101_, 0, v_a_1095_);
v___x_1100_ = v_reuseFailAlloc_1101_;
goto v_reusejp_1099_;
}
v_reusejp_1099_:
{
return v___x_1100_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_queryInt64_x3f___boxed(lean_object* v_db_1103_, lean_object* v_sql_1104_, lean_object* v_vs_1105_, lean_object* v_a_1106_){
_start:
{
lean_object* v_res_1107_; 
v_res_1107_ = l_Lean_SQLite_Connection_queryInt64_x3f(v_db_1103_, v_sql_1104_, v_vs_1105_);
lean_dec_ref(v_vs_1105_);
lean_dec_ref(v_sql_1104_);
lean_dec(v_db_1103_);
return v_res_1107_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg(lean_object* v_db_1111_, lean_object* v_act_1112_){
_start:
{
lean_object* v_a_1115_; lean_object* v___x_1136_; lean_object* v___x_1137_; 
v___x_1136_ = ((lean_object*)(l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__1));
v___x_1137_ = lean_sqlite_exec(v_db_1111_, v___x_1136_);
if (lean_obj_tag(v___x_1137_) == 0)
{
lean_object* v___x_1138_; 
lean_dec_ref_known(v___x_1137_, 1);
v___x_1138_ = lean_apply_1(v_act_1112_, lean_box(0));
if (lean_obj_tag(v___x_1138_) == 0)
{
lean_object* v_a_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; 
v_a_1139_ = lean_ctor_get(v___x_1138_, 0);
lean_inc(v_a_1139_);
lean_dec_ref_known(v___x_1138_, 1);
v___x_1140_ = ((lean_object*)(l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__2));
v___x_1141_ = lean_sqlite_exec(v_db_1111_, v___x_1140_);
if (lean_obj_tag(v___x_1141_) == 0)
{
lean_object* v___x_1143_; uint8_t v_isShared_1144_; uint8_t v_isSharedCheck_1148_; 
v_isSharedCheck_1148_ = !lean_is_exclusive(v___x_1141_);
if (v_isSharedCheck_1148_ == 0)
{
lean_object* v_unused_1149_; 
v_unused_1149_ = lean_ctor_get(v___x_1141_, 0);
lean_dec(v_unused_1149_);
v___x_1143_ = v___x_1141_;
v_isShared_1144_ = v_isSharedCheck_1148_;
goto v_resetjp_1142_;
}
else
{
lean_dec(v___x_1141_);
v___x_1143_ = lean_box(0);
v_isShared_1144_ = v_isSharedCheck_1148_;
goto v_resetjp_1142_;
}
v_resetjp_1142_:
{
lean_object* v___x_1146_; 
if (v_isShared_1144_ == 0)
{
lean_ctor_set(v___x_1143_, 0, v_a_1139_);
v___x_1146_ = v___x_1143_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1147_; 
v_reuseFailAlloc_1147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1147_, 0, v_a_1139_);
v___x_1146_ = v_reuseFailAlloc_1147_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
return v___x_1146_;
}
}
}
else
{
lean_object* v_a_1150_; 
lean_dec(v_a_1139_);
v_a_1150_ = lean_ctor_get(v___x_1141_, 0);
lean_inc(v_a_1150_);
lean_dec_ref_known(v___x_1141_, 1);
v_a_1115_ = v_a_1150_;
goto v___jp_1114_;
}
}
else
{
lean_object* v_a_1151_; 
v_a_1151_ = lean_ctor_get(v___x_1138_, 0);
lean_inc(v_a_1151_);
lean_dec_ref_known(v___x_1138_, 1);
v_a_1115_ = v_a_1151_;
goto v___jp_1114_;
}
}
else
{
lean_object* v_a_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1159_; 
lean_dec_ref(v_act_1112_);
v_a_1152_ = lean_ctor_get(v___x_1137_, 0);
v_isSharedCheck_1159_ = !lean_is_exclusive(v___x_1137_);
if (v_isSharedCheck_1159_ == 0)
{
v___x_1154_ = v___x_1137_;
v_isShared_1155_ = v_isSharedCheck_1159_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_a_1152_);
lean_dec(v___x_1137_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1159_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v___x_1157_; 
if (v_isShared_1155_ == 0)
{
v___x_1157_ = v___x_1154_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v_a_1152_);
v___x_1157_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
return v___x_1157_;
}
}
}
v___jp_1114_:
{
uint8_t v___x_1116_; 
v___x_1116_ = lean_sqlite_get_autocommit(v_db_1111_);
if (v___x_1116_ == 0)
{
lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1117_ = ((lean_object*)(l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__0));
v___x_1118_ = lean_sqlite_exec(v_db_1111_, v___x_1117_);
if (lean_obj_tag(v___x_1118_) == 0)
{
lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1125_; 
v_isSharedCheck_1125_ = !lean_is_exclusive(v___x_1118_);
if (v_isSharedCheck_1125_ == 0)
{
lean_object* v_unused_1126_; 
v_unused_1126_ = lean_ctor_get(v___x_1118_, 0);
lean_dec(v_unused_1126_);
v___x_1120_ = v___x_1118_;
v_isShared_1121_ = v_isSharedCheck_1125_;
goto v_resetjp_1119_;
}
else
{
lean_dec(v___x_1118_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1125_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v___x_1123_; 
if (v_isShared_1121_ == 0)
{
lean_ctor_set_tag(v___x_1120_, 1);
lean_ctor_set(v___x_1120_, 0, v_a_1115_);
v___x_1123_ = v___x_1120_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1124_; 
v_reuseFailAlloc_1124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1124_, 0, v_a_1115_);
v___x_1123_ = v_reuseFailAlloc_1124_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
return v___x_1123_;
}
}
}
else
{
lean_object* v___x_1128_; uint8_t v_isShared_1129_; uint8_t v_isSharedCheck_1133_; 
v_isSharedCheck_1133_ = !lean_is_exclusive(v___x_1118_);
if (v_isSharedCheck_1133_ == 0)
{
lean_object* v_unused_1134_; 
v_unused_1134_ = lean_ctor_get(v___x_1118_, 0);
lean_dec(v_unused_1134_);
v___x_1128_ = v___x_1118_;
v_isShared_1129_ = v_isSharedCheck_1133_;
goto v_resetjp_1127_;
}
else
{
lean_dec(v___x_1118_);
v___x_1128_ = lean_box(0);
v_isShared_1129_ = v_isSharedCheck_1133_;
goto v_resetjp_1127_;
}
v_resetjp_1127_:
{
lean_object* v___x_1131_; 
if (v_isShared_1129_ == 0)
{
lean_ctor_set(v___x_1128_, 0, v_a_1115_);
v___x_1131_ = v___x_1128_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v_a_1115_);
v___x_1131_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
return v___x_1131_;
}
}
}
}
else
{
lean_object* v___x_1135_; 
v___x_1135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1135_, 0, v_a_1115_);
return v___x_1135_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg___boxed(lean_object* v_db_1160_, lean_object* v_act_1161_, lean_object* v_a_1162_){
_start:
{
lean_object* v_res_1163_; 
v_res_1163_ = l_Lean_SQLite_Connection_withImmediateTransaction___redArg(v_db_1160_, v_act_1161_);
lean_dec(v_db_1160_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction(lean_object* v_Result_1164_, lean_object* v_db_1165_, lean_object* v_act_1166_){
_start:
{
lean_object* v___x_1168_; 
v___x_1168_ = l_Lean_SQLite_Connection_withImmediateTransaction___redArg(v_db_1165_, v_act_1166_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___boxed(lean_object* v_Result_1169_, lean_object* v_db_1170_, lean_object* v_act_1171_, lean_object* v_a_1172_){
_start:
{
lean_object* v_res_1173_; 
v_res_1173_ = l_Lean_SQLite_Connection_withImmediateTransaction(v_Result_1169_, v_db_1170_, v_act_1171_);
lean_dec(v_db_1170_);
return v_res_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0(lean_object* v_db_1174_, lean_object* v___x_1175_, lean_object* v_x_1176_){
_start:
{
lean_object* v___x_1178_; 
v___x_1178_ = lean_sqlite_exec(v_db_1174_, v___x_1175_);
if (lean_obj_tag(v___x_1178_) == 0)
{
return v___x_1178_;
}
else
{
lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1186_; 
v_isSharedCheck_1186_ = !lean_is_exclusive(v___x_1178_);
if (v_isSharedCheck_1186_ == 0)
{
lean_object* v_unused_1187_; 
v_unused_1187_ = lean_ctor_get(v___x_1178_, 0);
lean_dec(v_unused_1187_);
v___x_1180_ = v___x_1178_;
v_isShared_1181_ = v_isSharedCheck_1186_;
goto v_resetjp_1179_;
}
else
{
lean_dec(v___x_1178_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1186_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v___x_1182_; lean_object* v___x_1184_; 
v___x_1182_ = lean_box(0);
if (v_isShared_1181_ == 0)
{
lean_ctor_set_tag(v___x_1180_, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1182_);
v___x_1184_ = v___x_1180_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v___x_1182_);
v___x_1184_ = v_reuseFailAlloc_1185_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
return v___x_1184_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0___boxed(lean_object* v_db_1188_, lean_object* v___x_1189_, lean_object* v_x_1190_, lean_object* v___y_1191_){
_start:
{
lean_object* v_res_1192_; 
v_res_1192_ = l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0(v_db_1188_, v___x_1189_, v_x_1190_);
lean_dec(v_x_1190_);
lean_dec_ref(v___x_1189_);
lean_dec(v_db_1188_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg(lean_object* v_db_1194_, lean_object* v_act_1195_){
_start:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; 
v___x_1197_ = ((lean_object*)(l_Lean_SQLite_Connection_withReadTransaction___redArg___closed__0));
v___x_1198_ = lean_sqlite_exec(v_db_1194_, v___x_1197_);
if (lean_obj_tag(v___x_1198_) == 0)
{
lean_object* v___x_1199_; lean_object* v_r_1200_; 
lean_dec_ref_known(v___x_1198_, 1);
v___x_1199_ = ((lean_object*)(l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__2));
v_r_1200_ = lean_apply_1(v_act_1195_, lean_box(0));
if (lean_obj_tag(v_r_1200_) == 0)
{
lean_object* v_a_1201_; lean_object* v___x_1203_; uint8_t v_isShared_1204_; uint8_t v_isSharedCheck_1225_; 
v_a_1201_ = lean_ctor_get(v_r_1200_, 0);
v_isSharedCheck_1225_ = !lean_is_exclusive(v_r_1200_);
if (v_isSharedCheck_1225_ == 0)
{
v___x_1203_ = v_r_1200_;
v_isShared_1204_ = v_isSharedCheck_1225_;
goto v_resetjp_1202_;
}
else
{
lean_inc(v_a_1201_);
lean_dec(v_r_1200_);
v___x_1203_ = lean_box(0);
v_isShared_1204_ = v_isSharedCheck_1225_;
goto v_resetjp_1202_;
}
v_resetjp_1202_:
{
lean_object* v___x_1206_; 
lean_inc(v_a_1201_);
if (v_isShared_1204_ == 0)
{
lean_ctor_set_tag(v___x_1203_, 1);
v___x_1206_ = v___x_1203_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1224_; 
v_reuseFailAlloc_1224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1224_, 0, v_a_1201_);
v___x_1206_ = v_reuseFailAlloc_1224_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
lean_object* v___x_1207_; 
v___x_1207_ = l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0(v_db_1194_, v___x_1199_, v___x_1206_);
lean_dec_ref(v___x_1206_);
if (lean_obj_tag(v___x_1207_) == 0)
{
lean_object* v___x_1209_; uint8_t v_isShared_1210_; uint8_t v_isSharedCheck_1214_; 
v_isSharedCheck_1214_ = !lean_is_exclusive(v___x_1207_);
if (v_isSharedCheck_1214_ == 0)
{
lean_object* v_unused_1215_; 
v_unused_1215_ = lean_ctor_get(v___x_1207_, 0);
lean_dec(v_unused_1215_);
v___x_1209_ = v___x_1207_;
v_isShared_1210_ = v_isSharedCheck_1214_;
goto v_resetjp_1208_;
}
else
{
lean_dec(v___x_1207_);
v___x_1209_ = lean_box(0);
v_isShared_1210_ = v_isSharedCheck_1214_;
goto v_resetjp_1208_;
}
v_resetjp_1208_:
{
lean_object* v___x_1212_; 
if (v_isShared_1210_ == 0)
{
lean_ctor_set(v___x_1209_, 0, v_a_1201_);
v___x_1212_ = v___x_1209_;
goto v_reusejp_1211_;
}
else
{
lean_object* v_reuseFailAlloc_1213_; 
v_reuseFailAlloc_1213_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1213_, 0, v_a_1201_);
v___x_1212_ = v_reuseFailAlloc_1213_;
goto v_reusejp_1211_;
}
v_reusejp_1211_:
{
return v___x_1212_;
}
}
}
else
{
lean_object* v_a_1216_; lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1223_; 
lean_dec(v_a_1201_);
v_a_1216_ = lean_ctor_get(v___x_1207_, 0);
v_isSharedCheck_1223_ = !lean_is_exclusive(v___x_1207_);
if (v_isSharedCheck_1223_ == 0)
{
v___x_1218_ = v___x_1207_;
v_isShared_1219_ = v_isSharedCheck_1223_;
goto v_resetjp_1217_;
}
else
{
lean_inc(v_a_1216_);
lean_dec(v___x_1207_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1223_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v___x_1221_; 
if (v_isShared_1219_ == 0)
{
v___x_1221_ = v___x_1218_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v_a_1216_);
v___x_1221_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
return v___x_1221_;
}
}
}
}
}
}
else
{
lean_object* v_a_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; 
v_a_1226_ = lean_ctor_get(v_r_1200_, 0);
lean_inc(v_a_1226_);
lean_dec_ref_known(v_r_1200_, 1);
v___x_1227_ = lean_box(0);
v___x_1228_ = l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0(v_db_1194_, v___x_1199_, v___x_1227_);
if (lean_obj_tag(v___x_1228_) == 0)
{
lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1235_; 
v_isSharedCheck_1235_ = !lean_is_exclusive(v___x_1228_);
if (v_isSharedCheck_1235_ == 0)
{
lean_object* v_unused_1236_; 
v_unused_1236_ = lean_ctor_get(v___x_1228_, 0);
lean_dec(v_unused_1236_);
v___x_1230_ = v___x_1228_;
v_isShared_1231_ = v_isSharedCheck_1235_;
goto v_resetjp_1229_;
}
else
{
lean_dec(v___x_1228_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1235_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
lean_object* v___x_1233_; 
if (v_isShared_1231_ == 0)
{
lean_ctor_set_tag(v___x_1230_, 1);
lean_ctor_set(v___x_1230_, 0, v_a_1226_);
v___x_1233_ = v___x_1230_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v_a_1226_);
v___x_1233_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
return v___x_1233_;
}
}
}
else
{
lean_object* v_a_1237_; lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1244_; 
lean_dec(v_a_1226_);
v_a_1237_ = lean_ctor_get(v___x_1228_, 0);
v_isSharedCheck_1244_ = !lean_is_exclusive(v___x_1228_);
if (v_isSharedCheck_1244_ == 0)
{
v___x_1239_ = v___x_1228_;
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
else
{
lean_inc(v_a_1237_);
lean_dec(v___x_1228_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
lean_object* v___x_1242_; 
if (v_isShared_1240_ == 0)
{
v___x_1242_ = v___x_1239_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v_a_1237_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
return v___x_1242_;
}
}
}
}
}
else
{
lean_object* v_a_1245_; lean_object* v___x_1247_; uint8_t v_isShared_1248_; uint8_t v_isSharedCheck_1252_; 
lean_dec_ref(v_act_1195_);
v_a_1245_ = lean_ctor_get(v___x_1198_, 0);
v_isSharedCheck_1252_ = !lean_is_exclusive(v___x_1198_);
if (v_isSharedCheck_1252_ == 0)
{
v___x_1247_ = v___x_1198_;
v_isShared_1248_ = v_isSharedCheck_1252_;
goto v_resetjp_1246_;
}
else
{
lean_inc(v_a_1245_);
lean_dec(v___x_1198_);
v___x_1247_ = lean_box(0);
v_isShared_1248_ = v_isSharedCheck_1252_;
goto v_resetjp_1246_;
}
v_resetjp_1246_:
{
lean_object* v___x_1250_; 
if (v_isShared_1248_ == 0)
{
v___x_1250_ = v___x_1247_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v_a_1245_);
v___x_1250_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
return v___x_1250_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___boxed(lean_object* v_db_1253_, lean_object* v_act_1254_, lean_object* v_a_1255_){
_start:
{
lean_object* v_res_1256_; 
v_res_1256_ = l_Lean_SQLite_Connection_withReadTransaction___redArg(v_db_1253_, v_act_1254_);
lean_dec(v_db_1253_);
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction(lean_object* v_Result_1257_, lean_object* v_db_1258_, lean_object* v_act_1259_){
_start:
{
lean_object* v___x_1261_; 
v___x_1261_ = l_Lean_SQLite_Connection_withReadTransaction___redArg(v_db_1258_, v_act_1259_);
return v___x_1261_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___boxed(lean_object* v_Result_1262_, lean_object* v_db_1263_, lean_object* v_act_1264_, lean_object* v_a_1265_){
_start:
{
lean_object* v_res_1266_; 
v_res_1266_ = l_Lean_SQLite_Connection_withReadTransaction(v_Result_1262_, v_db_1263_, v_act_1264_);
lean_dec(v_db_1263_);
return v_res_1266_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_error(void){
_start:
{
uint32_t v___x_1267_; 
v___x_1267_ = 1;
return v___x_1267_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_busy(void){
_start:
{
uint32_t v___x_1268_; 
v___x_1268_ = 5;
return v___x_1268_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_constraint(void){
_start:
{
uint32_t v___x_1269_; 
v___x_1269_ = 19;
return v___x_1269_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_clearBindings___boxed(lean_object* v_stmt_1272_, lean_object* v_a_00___x40___internal___hyg_1273_){
_start:
{
lean_object* v_res_1274_; 
v_res_1274_ = lean_sqlite_clear_bindings(v_stmt_1272_);
lean_dec(v_stmt_1272_);
return v_res_1274_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnCount___boxed(lean_object* v_stmt_1277_, lean_object* v_a_00___x40___internal___hyg_1278_){
_start:
{
uint32_t v_res_1279_; lean_object* v_r_1280_; 
v_res_1279_ = lean_sqlite_column_count(v_stmt_1277_);
lean_dec(v_stmt_1277_);
v_r_1280_ = lean_box_uint32(v_res_1279_);
return v_r_1280_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorIdx___impl(uint8_t v_x_1281_){
_start:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1282_ = lean_box(v_x_1281_);
v___x_1283_ = lean_obj_tag_nat(v___x_1282_);
lean_dec(v___x_1282_);
return v___x_1283_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorIdx___impl___boxed(lean_object* v_x_1284_){
_start:
{
uint8_t v_x_4__boxed_1285_; lean_object* v_res_1286_; 
v_x_4__boxed_1285_ = lean_unbox(v_x_1284_);
v_res_1286_ = l_Lean_SQLite_ColumnType_ctorIdx___impl(v_x_4__boxed_1285_);
return v_res_1286_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim___redArg(lean_object* v_k_1287_){
_start:
{
lean_inc(v_k_1287_);
return v_k_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim___redArg___boxed(lean_object* v_k_1288_){
_start:
{
lean_object* v_res_1289_; 
v_res_1289_ = l_Lean_SQLite_ColumnType_ctorElim___redArg(v_k_1288_);
lean_dec(v_k_1288_);
return v_res_1289_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim(lean_object* v_motive_1290_, lean_object* v_ctorIdx_1291_, uint8_t v_t_1292_, lean_object* v_h_1293_, lean_object* v_k_1294_){
_start:
{
lean_inc(v_k_1294_);
return v_k_1294_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim___boxed(lean_object* v_motive_1295_, lean_object* v_ctorIdx_1296_, lean_object* v_t_1297_, lean_object* v_h_1298_, lean_object* v_k_1299_){
_start:
{
uint8_t v_t_boxed_1300_; lean_object* v_res_1301_; 
v_t_boxed_1300_ = lean_unbox(v_t_1297_);
v_res_1301_ = l_Lean_SQLite_ColumnType_ctorElim(v_motive_1295_, v_ctorIdx_1296_, v_t_boxed_1300_, v_h_1298_, v_k_1299_);
lean_dec(v_k_1299_);
lean_dec(v_ctorIdx_1296_);
return v_res_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim___redArg(lean_object* v_integer_1302_){
_start:
{
lean_inc(v_integer_1302_);
return v_integer_1302_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim___redArg___boxed(lean_object* v_integer_1303_){
_start:
{
lean_object* v_res_1304_; 
v_res_1304_ = l_Lean_SQLite_ColumnType_integer_elim___redArg(v_integer_1303_);
lean_dec(v_integer_1303_);
return v_res_1304_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim(lean_object* v_motive_1305_, uint8_t v_t_1306_, lean_object* v_h_1307_, lean_object* v_integer_1308_){
_start:
{
lean_inc(v_integer_1308_);
return v_integer_1308_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim___boxed(lean_object* v_motive_1309_, lean_object* v_t_1310_, lean_object* v_h_1311_, lean_object* v_integer_1312_){
_start:
{
uint8_t v_t_boxed_1313_; lean_object* v_res_1314_; 
v_t_boxed_1313_ = lean_unbox(v_t_1310_);
v_res_1314_ = l_Lean_SQLite_ColumnType_integer_elim(v_motive_1309_, v_t_boxed_1313_, v_h_1311_, v_integer_1312_);
lean_dec(v_integer_1312_);
return v_res_1314_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim___redArg(lean_object* v_float_1315_){
_start:
{
lean_inc(v_float_1315_);
return v_float_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim___redArg___boxed(lean_object* v_float_1316_){
_start:
{
lean_object* v_res_1317_; 
v_res_1317_ = l_Lean_SQLite_ColumnType_float_elim___redArg(v_float_1316_);
lean_dec(v_float_1316_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim(lean_object* v_motive_1318_, uint8_t v_t_1319_, lean_object* v_h_1320_, lean_object* v_float_1321_){
_start:
{
lean_inc(v_float_1321_);
return v_float_1321_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim___boxed(lean_object* v_motive_1322_, lean_object* v_t_1323_, lean_object* v_h_1324_, lean_object* v_float_1325_){
_start:
{
uint8_t v_t_boxed_1326_; lean_object* v_res_1327_; 
v_t_boxed_1326_ = lean_unbox(v_t_1323_);
v_res_1327_ = l_Lean_SQLite_ColumnType_float_elim(v_motive_1322_, v_t_boxed_1326_, v_h_1324_, v_float_1325_);
lean_dec(v_float_1325_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim___redArg(lean_object* v_text_1328_){
_start:
{
lean_inc(v_text_1328_);
return v_text_1328_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim___redArg___boxed(lean_object* v_text_1329_){
_start:
{
lean_object* v_res_1330_; 
v_res_1330_ = l_Lean_SQLite_ColumnType_text_elim___redArg(v_text_1329_);
lean_dec(v_text_1329_);
return v_res_1330_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim(lean_object* v_motive_1331_, uint8_t v_t_1332_, lean_object* v_h_1333_, lean_object* v_text_1334_){
_start:
{
lean_inc(v_text_1334_);
return v_text_1334_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim___boxed(lean_object* v_motive_1335_, lean_object* v_t_1336_, lean_object* v_h_1337_, lean_object* v_text_1338_){
_start:
{
uint8_t v_t_boxed_1339_; lean_object* v_res_1340_; 
v_t_boxed_1339_ = lean_unbox(v_t_1336_);
v_res_1340_ = l_Lean_SQLite_ColumnType_text_elim(v_motive_1335_, v_t_boxed_1339_, v_h_1337_, v_text_1338_);
lean_dec(v_text_1338_);
return v_res_1340_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim___redArg(lean_object* v_blob_1341_){
_start:
{
lean_inc(v_blob_1341_);
return v_blob_1341_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim___redArg___boxed(lean_object* v_blob_1342_){
_start:
{
lean_object* v_res_1343_; 
v_res_1343_ = l_Lean_SQLite_ColumnType_blob_elim___redArg(v_blob_1342_);
lean_dec(v_blob_1342_);
return v_res_1343_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim(lean_object* v_motive_1344_, uint8_t v_t_1345_, lean_object* v_h_1346_, lean_object* v_blob_1347_){
_start:
{
lean_inc(v_blob_1347_);
return v_blob_1347_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim___boxed(lean_object* v_motive_1348_, lean_object* v_t_1349_, lean_object* v_h_1350_, lean_object* v_blob_1351_){
_start:
{
uint8_t v_t_boxed_1352_; lean_object* v_res_1353_; 
v_t_boxed_1352_ = lean_unbox(v_t_1349_);
v_res_1353_ = l_Lean_SQLite_ColumnType_blob_elim(v_motive_1348_, v_t_boxed_1352_, v_h_1350_, v_blob_1351_);
lean_dec(v_blob_1351_);
return v_res_1353_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim___redArg(lean_object* v_null_1354_){
_start:
{
lean_inc(v_null_1354_);
return v_null_1354_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim___redArg___boxed(lean_object* v_null_1355_){
_start:
{
lean_object* v_res_1356_; 
v_res_1356_ = l_Lean_SQLite_ColumnType_null_elim___redArg(v_null_1355_);
lean_dec(v_null_1355_);
return v_res_1356_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim(lean_object* v_motive_1357_, uint8_t v_t_1358_, lean_object* v_h_1359_, lean_object* v_null_1360_){
_start:
{
lean_inc(v_null_1360_);
return v_null_1360_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim___boxed(lean_object* v_motive_1361_, lean_object* v_t_1362_, lean_object* v_h_1363_, lean_object* v_null_1364_){
_start:
{
uint8_t v_t_boxed_1365_; lean_object* v_res_1366_; 
v_t_boxed_1365_ = lean_unbox(v_t_1362_);
v_res_1366_ = l_Lean_SQLite_ColumnType_null_elim(v_motive_1361_, v_t_boxed_1365_, v_h_1363_, v_null_1364_);
lean_dec(v_null_1364_);
return v_res_1366_;
}
}
static uint8_t _init_l_Lean_SQLite_instInhabitedColumnType_default(void){
_start:
{
uint8_t v___x_1367_; 
v___x_1367_ = 0;
return v___x_1367_;
}
}
static uint8_t _init_l_Lean_SQLite_instInhabitedColumnType(void){
_start:
{
uint8_t v___x_1368_; 
v___x_1368_ = 0;
return v___x_1368_;
}
}
LEAN_EXPORT uint8_t l_Lean_SQLite_instBEqColumnType_beq(uint8_t v_x_1369_, uint8_t v_y_1370_){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; uint8_t v___x_1375_; 
v___x_1371_ = lean_box(v_x_1369_);
v___x_1372_ = lean_obj_tag_nat(v___x_1371_);
lean_dec(v___x_1371_);
v___x_1373_ = lean_box(v_y_1370_);
v___x_1374_ = lean_obj_tag_nat(v___x_1373_);
lean_dec(v___x_1373_);
v___x_1375_ = lean_nat_dec_eq(v___x_1372_, v___x_1374_);
return v___x_1375_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instBEqColumnType_beq___boxed(lean_object* v_x_1376_, lean_object* v_y_1377_){
_start:
{
uint8_t v_x_24__boxed_1378_; uint8_t v_y_25__boxed_1379_; uint8_t v_res_1380_; lean_object* v_r_1381_; 
v_x_24__boxed_1378_ = lean_unbox(v_x_1376_);
v_y_25__boxed_1379_ = lean_unbox(v_y_1377_);
v_res_1380_ = l_Lean_SQLite_instBEqColumnType_beq(v_x_24__boxed_1378_, v_y_25__boxed_1379_);
v_r_1381_ = lean_box(v_res_1380_);
return v_r_1381_;
}
}
static lean_object* _init_l_Lean_SQLite_instReprColumnType_repr___closed__10(void){
_start:
{
lean_object* v___x_1399_; lean_object* v___x_1400_; 
v___x_1399_ = lean_unsigned_to_nat(2u);
v___x_1400_ = lean_nat_to_int(v___x_1399_);
return v___x_1400_;
}
}
static lean_object* _init_l_Lean_SQLite_instReprColumnType_repr___closed__11(void){
_start:
{
lean_object* v___x_1401_; lean_object* v___x_1402_; 
v___x_1401_ = lean_unsigned_to_nat(1u);
v___x_1402_ = lean_nat_to_int(v___x_1401_);
return v___x_1402_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instReprColumnType_repr(uint8_t v_x_1403_, lean_object* v_prec_1404_){
_start:
{
lean_object* v___y_1406_; lean_object* v___y_1413_; lean_object* v___y_1420_; lean_object* v___y_1427_; lean_object* v___y_1434_; 
switch(v_x_1403_)
{
case 0:
{
lean_object* v___x_1440_; uint8_t v___x_1441_; 
v___x_1440_ = lean_unsigned_to_nat(1024u);
v___x_1441_ = lean_nat_dec_le(v___x_1440_, v_prec_1404_);
if (v___x_1441_ == 0)
{
lean_object* v___x_1442_; 
v___x_1442_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__10, &l_Lean_SQLite_instReprColumnType_repr___closed__10_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__10);
v___y_1406_ = v___x_1442_;
goto v___jp_1405_;
}
else
{
lean_object* v___x_1443_; 
v___x_1443_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__11, &l_Lean_SQLite_instReprColumnType_repr___closed__11_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__11);
v___y_1406_ = v___x_1443_;
goto v___jp_1405_;
}
}
case 1:
{
lean_object* v___x_1444_; uint8_t v___x_1445_; 
v___x_1444_ = lean_unsigned_to_nat(1024u);
v___x_1445_ = lean_nat_dec_le(v___x_1444_, v_prec_1404_);
if (v___x_1445_ == 0)
{
lean_object* v___x_1446_; 
v___x_1446_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__10, &l_Lean_SQLite_instReprColumnType_repr___closed__10_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__10);
v___y_1413_ = v___x_1446_;
goto v___jp_1412_;
}
else
{
lean_object* v___x_1447_; 
v___x_1447_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__11, &l_Lean_SQLite_instReprColumnType_repr___closed__11_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__11);
v___y_1413_ = v___x_1447_;
goto v___jp_1412_;
}
}
case 2:
{
lean_object* v___x_1448_; uint8_t v___x_1449_; 
v___x_1448_ = lean_unsigned_to_nat(1024u);
v___x_1449_ = lean_nat_dec_le(v___x_1448_, v_prec_1404_);
if (v___x_1449_ == 0)
{
lean_object* v___x_1450_; 
v___x_1450_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__10, &l_Lean_SQLite_instReprColumnType_repr___closed__10_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__10);
v___y_1420_ = v___x_1450_;
goto v___jp_1419_;
}
else
{
lean_object* v___x_1451_; 
v___x_1451_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__11, &l_Lean_SQLite_instReprColumnType_repr___closed__11_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__11);
v___y_1420_ = v___x_1451_;
goto v___jp_1419_;
}
}
case 3:
{
lean_object* v___x_1452_; uint8_t v___x_1453_; 
v___x_1452_ = lean_unsigned_to_nat(1024u);
v___x_1453_ = lean_nat_dec_le(v___x_1452_, v_prec_1404_);
if (v___x_1453_ == 0)
{
lean_object* v___x_1454_; 
v___x_1454_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__10, &l_Lean_SQLite_instReprColumnType_repr___closed__10_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__10);
v___y_1427_ = v___x_1454_;
goto v___jp_1426_;
}
else
{
lean_object* v___x_1455_; 
v___x_1455_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__11, &l_Lean_SQLite_instReprColumnType_repr___closed__11_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__11);
v___y_1427_ = v___x_1455_;
goto v___jp_1426_;
}
}
default: 
{
lean_object* v___x_1456_; uint8_t v___x_1457_; 
v___x_1456_ = lean_unsigned_to_nat(1024u);
v___x_1457_ = lean_nat_dec_le(v___x_1456_, v_prec_1404_);
if (v___x_1457_ == 0)
{
lean_object* v___x_1458_; 
v___x_1458_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__10, &l_Lean_SQLite_instReprColumnType_repr___closed__10_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__10);
v___y_1434_ = v___x_1458_;
goto v___jp_1433_;
}
else
{
lean_object* v___x_1459_; 
v___x_1459_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__11, &l_Lean_SQLite_instReprColumnType_repr___closed__11_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__11);
v___y_1434_ = v___x_1459_;
goto v___jp_1433_;
}
}
}
v___jp_1405_:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; uint8_t v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1407_ = ((lean_object*)(l_Lean_SQLite_instReprColumnType_repr___closed__1));
lean_inc(v___y_1406_);
v___x_1408_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1408_, 0, v___y_1406_);
lean_ctor_set(v___x_1408_, 1, v___x_1407_);
v___x_1409_ = 0;
v___x_1410_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1410_, 0, v___x_1408_);
lean_ctor_set_uint8(v___x_1410_, sizeof(void*)*1, v___x_1409_);
v___x_1411_ = l_Repr_addAppParen(v___x_1410_, v_prec_1404_);
return v___x_1411_;
}
v___jp_1412_:
{
lean_object* v___x_1414_; lean_object* v___x_1415_; uint8_t v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; 
v___x_1414_ = ((lean_object*)(l_Lean_SQLite_instReprColumnType_repr___closed__3));
lean_inc(v___y_1413_);
v___x_1415_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1415_, 0, v___y_1413_);
lean_ctor_set(v___x_1415_, 1, v___x_1414_);
v___x_1416_ = 0;
v___x_1417_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1417_, 0, v___x_1415_);
lean_ctor_set_uint8(v___x_1417_, sizeof(void*)*1, v___x_1416_);
v___x_1418_ = l_Repr_addAppParen(v___x_1417_, v_prec_1404_);
return v___x_1418_;
}
v___jp_1419_:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; uint8_t v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
v___x_1421_ = ((lean_object*)(l_Lean_SQLite_instReprColumnType_repr___closed__5));
lean_inc(v___y_1420_);
v___x_1422_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1422_, 0, v___y_1420_);
lean_ctor_set(v___x_1422_, 1, v___x_1421_);
v___x_1423_ = 0;
v___x_1424_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1424_, 0, v___x_1422_);
lean_ctor_set_uint8(v___x_1424_, sizeof(void*)*1, v___x_1423_);
v___x_1425_ = l_Repr_addAppParen(v___x_1424_, v_prec_1404_);
return v___x_1425_;
}
v___jp_1426_:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; uint8_t v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; 
v___x_1428_ = ((lean_object*)(l_Lean_SQLite_instReprColumnType_repr___closed__7));
lean_inc(v___y_1427_);
v___x_1429_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1429_, 0, v___y_1427_);
lean_ctor_set(v___x_1429_, 1, v___x_1428_);
v___x_1430_ = 0;
v___x_1431_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1431_, 0, v___x_1429_);
lean_ctor_set_uint8(v___x_1431_, sizeof(void*)*1, v___x_1430_);
v___x_1432_ = l_Repr_addAppParen(v___x_1431_, v_prec_1404_);
return v___x_1432_;
}
v___jp_1433_:
{
lean_object* v___x_1435_; lean_object* v___x_1436_; uint8_t v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; 
v___x_1435_ = ((lean_object*)(l_Lean_SQLite_instReprColumnType_repr___closed__9));
lean_inc(v___y_1434_);
v___x_1436_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1436_, 0, v___y_1434_);
lean_ctor_set(v___x_1436_, 1, v___x_1435_);
v___x_1437_ = 0;
v___x_1438_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1438_, 0, v___x_1436_);
lean_ctor_set_uint8(v___x_1438_, sizeof(void*)*1, v___x_1437_);
v___x_1439_ = l_Repr_addAppParen(v___x_1438_, v_prec_1404_);
return v___x_1439_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instReprColumnType_repr___boxed(lean_object* v_x_1460_, lean_object* v_prec_1461_){
_start:
{
uint8_t v_x_279__boxed_1462_; lean_object* v_res_1463_; 
v_x_279__boxed_1462_ = lean_unbox(v_x_1460_);
v_res_1463_ = l_Lean_SQLite_instReprColumnType_repr(v_x_279__boxed_1462_, v_prec_1461_);
lean_dec(v_prec_1461_);
return v_res_1463_;
}
}
LEAN_EXPORT uint8_t l_Lean_SQLite_Statement_columnType(lean_object* v_stmt_1466_, uint32_t v_idx_1467_){
_start:
{
uint8_t v___x_1469_; uint8_t v___x_1470_; uint8_t v___x_1471_; 
v___x_1469_ = lean_sqlite_column_type(v_stmt_1466_, v_idx_1467_);
v___x_1470_ = 1;
v___x_1471_ = lean_uint8_dec_eq(v___x_1469_, v___x_1470_);
if (v___x_1471_ == 0)
{
uint8_t v___x_1472_; uint8_t v___x_1473_; 
v___x_1472_ = 2;
v___x_1473_ = lean_uint8_dec_eq(v___x_1469_, v___x_1472_);
if (v___x_1473_ == 0)
{
uint8_t v___x_1474_; uint8_t v___x_1475_; 
v___x_1474_ = 3;
v___x_1475_ = lean_uint8_dec_eq(v___x_1469_, v___x_1474_);
if (v___x_1475_ == 0)
{
uint8_t v___x_1476_; uint8_t v___x_1477_; 
v___x_1476_ = 4;
v___x_1477_ = lean_uint8_dec_eq(v___x_1469_, v___x_1476_);
if (v___x_1477_ == 0)
{
uint8_t v___x_1478_; 
v___x_1478_ = 4;
return v___x_1478_;
}
else
{
uint8_t v___x_1479_; 
v___x_1479_ = 3;
return v___x_1479_;
}
}
else
{
uint8_t v___x_1480_; 
v___x_1480_ = 2;
return v___x_1480_;
}
}
else
{
uint8_t v___x_1481_; 
v___x_1481_ = 1;
return v___x_1481_;
}
}
else
{
uint8_t v___x_1482_; 
v___x_1482_ = 0;
return v___x_1482_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnType___boxed(lean_object* v_stmt_1483_, lean_object* v_idx_1484_, lean_object* v_a_1485_){
_start:
{
uint32_t v_idx_boxed_1486_; uint8_t v_res_1487_; lean_object* v_r_1488_; 
v_idx_boxed_1486_ = lean_unbox_uint32(v_idx_1484_);
lean_dec(v_idx_1484_);
v_res_1487_ = l_Lean_SQLite_Statement_columnType(v_stmt_1483_, v_idx_boxed_1486_);
lean_dec(v_stmt_1483_);
v_r_1488_ = lean_box(v_res_1487_);
return v_r_1488_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_openMemory(){
_start:
{
lean_object* v___x_1491_; uint32_t v___x_1492_; lean_object* v___x_1493_; 
v___x_1491_ = ((lean_object*)(l_Lean_SQLite_Connection_openMemory___closed__0));
v___x_1492_ = 6;
v___x_1493_ = lean_sqlite_open(v___x_1491_, v___x_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_openMemory___boxed(lean_object* v_a_1494_){
_start:
{
lean_object* v_res_1495_; 
v_res_1495_ = l_Lean_SQLite_Connection_openMemory();
return v_res_1495_;
}
}
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_SInt_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Float(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Csimp(uint8_t builtin);
lean_object* runtime_initialize_Init_System_Uri(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_SQLite(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Float(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Csimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_Uri(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_SQLite_ResultCode_locked = _init_l_Lean_SQLite_ResultCode_locked();
l_Lean_SQLite_ResultCode_interrupt = _init_l_Lean_SQLite_ResultCode_interrupt();
l_Lean_SQLite_ResultCode_ioErr = _init_l_Lean_SQLite_ResultCode_ioErr();
l_Lean_SQLite_ResultCode_corrupt = _init_l_Lean_SQLite_ResultCode_corrupt();
l_Lean_SQLite_ResultCode_tooBig = _init_l_Lean_SQLite_ResultCode_tooBig();
l_Lean_SQLite_ResultCode_full = _init_l_Lean_SQLite_ResultCode_full();
l_Lean_SQLite_ResultCode_cantOpen = _init_l_Lean_SQLite_ResultCode_cantOpen();
l_Lean_SQLite_ResultCode_notADb = _init_l_Lean_SQLite_ResultCode_notADb();
l_Lean_SQLite_ConnectionImpl = _init_l_Lean_SQLite_ConnectionImpl();
l_Lean_SQLite_StatementImpl = _init_l_Lean_SQLite_StatementImpl();
l_Lean_SQLite_OpenFlags_readOnly = _init_l_Lean_SQLite_OpenFlags_readOnly();
l_Lean_SQLite_OpenFlags_readWrite = _init_l_Lean_SQLite_OpenFlags_readWrite();
l_Lean_SQLite_OpenFlags_create = _init_l_Lean_SQLite_OpenFlags_create();
l_Lean_SQLite_Limit_length = _init_l_Lean_SQLite_Limit_length();
l_Lean_SQLite_nullInt64 = _init_l_Lean_SQLite_nullInt64();
l_Lean_SQLite_instInhabitedValue_default = _init_l_Lean_SQLite_instInhabitedValue_default();
lean_mark_persistent(l_Lean_SQLite_instInhabitedValue_default);
l_Lean_SQLite_instInhabitedValue = _init_l_Lean_SQLite_instInhabitedValue();
lean_mark_persistent(l_Lean_SQLite_instInhabitedValue);
l_Lean_SQLite_ResultCode_error = _init_l_Lean_SQLite_ResultCode_error();
l_Lean_SQLite_ResultCode_busy = _init_l_Lean_SQLite_ResultCode_busy();
l_Lean_SQLite_ResultCode_constraint = _init_l_Lean_SQLite_ResultCode_constraint();
l_Lean_SQLite_instInhabitedColumnType_default = _init_l_Lean_SQLite_instInhabitedColumnType_default();
l_Lean_SQLite_instInhabitedColumnType = _init_l_Lean_SQLite_instInhabitedColumnType();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_SQLite(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_IO(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_SInt_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Float(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_Range(uint8_t builtin);
lean_object* initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Csimp(uint8_t builtin);
lean_object* initialize_Init_System_Uri(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_SQLite(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Float(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Csimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_Uri(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_SQLite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_SQLite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_SQLite(builtin);
}
#ifdef __cplusplus
}
#endif
