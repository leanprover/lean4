/*
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <errno.h>
#include <stdio.h>
#include <string>
#include <lean/lean.h>

namespace lean {
inline lean_obj_res io_result_mk_ok(lean_obj_arg a) { return lean_io_result_mk_ok(a); }
inline lean_obj_res io_result_mk_error(lean_obj_arg e) { return lean_io_result_mk_error(e); }
LEAN_EXPORT lean_obj_res io_result_mk_error(char const * msg);
LEAN_EXPORT lean_obj_res io_result_mk_error(std::string const & msg);
inline lean_obj_res decode_io_error(int errnum, b_lean_obj_arg fname) { return lean_decode_io_error(errnum, fname); }
// The status of an event loop operation canceled because the program is finishing, which decodes to
// the error `IO.Error.isCanceled` matches by this value. libuv has no code of this value, so it never
// reports it, unlike `UV_ECANCELED`.
constexpr int LEAN_UV_ESTOPPED = -5000;
inline lean_obj_res decode_uv_error(int errnum, b_lean_obj_arg fname) { return lean_decode_uv_error(errnum, fname); }
inline lean_obj_res io_result_mk_uv_error(int errnum) { return io_result_mk_error(decode_uv_error(errnum, nullptr)); }
inline lean_obj_res io_result_mk_enomem() { return io_result_mk_error(decode_io_error(ENOMEM, nullptr)); }
// Whether `str` contains NUL bytes and so cannot be passed on as a C string.
LEAN_EXPORT bool string_has_nul(b_lean_obj_arg str);
LEAN_EXPORT lean_obj_res mk_embedded_nul_error(b_lean_obj_arg str);
// Copies the bytes of the `ByteArray` `bytes` into `out`, to pass them on as a C string. Returns the
// `IO` error to raise if they contain a NUL byte, which C would read as their end, and null otherwise.
LEAN_EXPORT lean_obj_res byte_array_to_cstr(b_lean_obj_arg bytes, std::string & out);
// Whether a variable can have the name `name`. `getenv` may match a name only up to its first `=`, so
// a name no variable has can find another variable instead.
LEAN_EXPORT bool is_env_var_name(char const * name);
LEAN_EXPORT lean_obj_res io_wrap_handle(FILE * hfile);
extern "C" [[noreturn]] LEAN_EXPORT lean_obj_res lean_io_exit(uint8_t code, uint32_t grace_period_ms);
// Ends the process with `code` without `exit()`, which must not run while other threads still use
// what it finalizes. Flushes standard output and error first.
[[noreturn]] LEAN_EXPORT void exit_without_finalization(int code);
// The default `gracePeriodMs` of `IO.Process.exit`, and how long pending writes get when `main` returns.
constexpr uint32_t g_exit_grace_period_ms = 2000;
void initialize_io();
void finalize_io();
}
