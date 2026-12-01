/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Marc Huisinga

SQLite binding for `Lean.Data.SQLite`.

This file includes the SQLite amalgamation, and the macros that follow configure it. The
amalgamation comes before the other includes, because it sets the feature macros for the system
headers.
*/
/* No SQLite symbol is visible outside of this translation unit, so other copies of SQLite in the
   same process, for example one that user code links, cannot clash with this one. */
#define SQLITE_API static
/* Serialized mode: each connection has a mutex. Lean code can share a connection between tasks,
   and the finalizer of a statement runs on the thread that drops its last reference. */
#define SQLITE_THREADSAFE 1
/* No SQL text and no API call can load a shared library into the process. The binding offers no
   extensions. */
#define SQLITE_OMIT_LOAD_EXTENSION 1
/* With memory statistics, each allocation of SQLite takes one global mutex, so threads with
   different connections wait for each other. The binding reads no statistics. */
#define SQLITE_DEFAULT_MEMSTATUS 0
/* Double quotes only quote identifiers. With the legacy behavior, a misspelled column name in
   double quotes becomes a string literal without an error. */
#define SQLITE_DQS 0
/* The symbol search of the reference index uses an FTS5 table with the trigram tokenizer. */
#define SQLITE_ENABLE_FTS5 1
/* The large-file macros make newer glibc headers redirect `fcntl` and `stat` to symbols of newer
   glibc versions (`fcntl64` needs glibc 2.28), which the glibc of the release toolchain lacks.
   `off_t` has 64 bits on the platforms that Lean supports anyway. */
#define SQLITE_DISABLE_LFS 1
/* A misuse of the API that SQLite can detect, for example a NULL pointer, gives `SQLITE_MISUSE`
   instead of undefined behavior. SQLite cannot detect a finalized statement: the binding itself
   refuses the statements of a closed connection (`lean_sqlite_enter_statement`). */
#define SQLITE_ENABLE_API_ARMOR 1

#if defined(__clang__)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"
#pragma clang diagnostic ignored "-Wunused-variable"
#elif defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"
#pragma GCC diagnostic ignored "-Wunused-variable"
#endif
#include "sqlite3.c"
#if defined(__clang__)
#pragma clang diagnostic pop
#elif defined(__GNUC__)
#pragma GCC diagnostic pop
#endif

#include <lean/lean.h>
#include <string.h>

/* Connections */

typedef struct lean_sqlite_statement lean_sqlite_statement;

/*
The state of a connection is a sum of these values: a close is requested, the close runs or is done,
and one unit for each call that uses the connection or one of its statements at this time
(`lean_sqlite_enter`). The close runs when a close is requested and no call uses the connection.
*/
#define LEAN_SQLITE_CLOSE_REQUESTED 1u
#define LEAN_SQLITE_CLOSED 2u
#define LEAN_SQLITE_USER 4u

typedef struct {
    /* NULL after the close. */
    sqlite3 * m_db;
    /* Atomic and without a lock, because each call of a statement reads and changes it. */
    _Atomic(uint32_t) m_state;
    /* Guards `m_statements`, and `m_stmt`, `m_prev` and `m_next` of the statements. */
    sqlite3_mutex * m_mutex;
    /* The statements of the connection that are not finalized, which the close finalizes. */
    lean_sqlite_statement * m_statements;
} lean_sqlite_connection;

struct lean_sqlite_statement {
    /* NULL after the close of the connection. Otherwise, the statement is in `m_statements`. */
    sqlite3_stmt * m_stmt;
    /* Keeps the connection object alive while the statement exists. */
    lean_object * m_conn;
    /* The neighbors in `m_statements` of the connection. */
    lean_sqlite_statement * m_prev;
    lean_sqlite_statement * m_next;
};

static lean_external_class * g_sqlite_connection_class = NULL;
static lean_external_class * g_sqlite_statement_class = NULL;

static void lean_sqlite_connection_finalize(void * ptr) {
    lean_sqlite_connection * c = (lean_sqlite_connection *)ptr;
    if (c->m_db) {
        /* Each statement holds a reference to its connection, so no statement exists here. */
        sqlite3_close_v2(c->m_db);
    }
    sqlite3_mutex_free(c->m_mutex);
    free(c);
}

/*
Closes the connection of `c` if a close is requested and no call uses the connection. It finalizes
the statements of `c` first, so that the close releases the file. Only one caller wins the exchange
of the state, so the close runs once.
*/
static void lean_sqlite_close_if_unused(lean_sqlite_connection * c) {
    uint32_t expected = LEAN_SQLITE_CLOSE_REQUESTED;
    if (!atomic_compare_exchange_strong(&c->m_state, &expected,
                                        LEAN_SQLITE_CLOSE_REQUESTED | LEAN_SQLITE_CLOSED)) {
        return;
    }
    sqlite3_mutex_enter(c->m_mutex);
    sqlite3 * db = c->m_db;
    c->m_db = NULL;
    lean_sqlite_statement * s = c->m_statements;
    c->m_statements = NULL;
    while (s) {
        lean_sqlite_statement * next = s->m_next;
        sqlite3_finalize(s->m_stmt);
        s->m_stmt = NULL;
        s->m_prev = NULL;
        s->m_next = NULL;
        s = next;
    }
    sqlite3_mutex_leave(c->m_mutex);
    sqlite3_close_v2(db);
}

static void lean_sqlite_leave(lean_sqlite_connection * c) {
    uint32_t state = atomic_fetch_sub(&c->m_state, LEAN_SQLITE_USER) - LEAN_SQLITE_USER;
    if (state == LEAN_SQLITE_CLOSE_REQUESTED) {
        lean_sqlite_close_if_unused(c);
    }
}

/*
The connection for one call, or NULL after a close. The caller must call `lean_sqlite_leave` for
each result that is not NULL. A close on another thread then waits for that call, so that the call
never uses a closed connection.
*/
static sqlite3 * lean_sqlite_enter(lean_sqlite_connection * c) {
    uint32_t old = atomic_fetch_add(&c->m_state, LEAN_SQLITE_USER);
    if (old & LEAN_SQLITE_CLOSE_REQUESTED) {
        lean_sqlite_leave(c);
        return NULL;
    }
    /* Only the close writes `m_db`, and it waits for this call. */
    return c->m_db;
}

static void lean_sqlite_statement_finalize(void * ptr) {
    lean_sqlite_statement * s = (lean_sqlite_statement *)ptr;
    lean_sqlite_connection * c = (lean_sqlite_connection *)lean_get_external_data(s->m_conn);
    sqlite3_mutex_enter(c->m_mutex);
    sqlite3_stmt * stmt = s->m_stmt;
    if (stmt) {
        if (s->m_prev) {
            s->m_prev->m_next = s->m_next;
        } else {
            c->m_statements = s->m_next;
        }
        if (s->m_next) {
            s->m_next->m_prev = s->m_prev;
        }
        uint32_t old = atomic_fetch_add(&c->m_state, LEAN_SQLITE_USER);
        if (old & LEAN_SQLITE_CLOSED) {
            /* The close runs on another thread and waits for the mutex. No call uses the
               connection, so this finalize does not wait. */
            atomic_fetch_sub(&c->m_state, LEAN_SQLITE_USER);
            sqlite3_finalize(stmt);
            stmt = NULL;
        }
    }
    sqlite3_mutex_leave(c->m_mutex);
    if (stmt) {
        /* The finalize counts as a call that uses the connection, so a close on another thread
           waits for it. The mutex is not held here: the finalize can wait for a long step of
           another thread. In serialized mode, SQLite holds the mutex of its connection, so the
           finalize is safe on any thread. */
        sqlite3_finalize(stmt);
        lean_sqlite_leave(c);
    }
    lean_dec(s->m_conn);
    free(s);
}

static void lean_sqlite_noop_foreach(void * ptr, b_lean_obj_arg f) {
    (void)ptr;
    (void)f;
}

/*
Applies `f` to the connection that the statement holds, so that `lean_mark_mt` also marks the
connection when the statement goes to another thread. Otherwise, the two threads would change its
reference count without atomic operations.
*/
static void lean_sqlite_statement_foreach(void * ptr, b_lean_obj_arg f) {
    lean_sqlite_statement * s = (lean_sqlite_statement *)ptr;
    lean_inc(f);
    lean_inc(s->m_conn);
    lean_dec(lean_apply_1(f, s->m_conn));
}

#ifdef _WIN32
/*
SQLite's Windows VFS opens files without `FILE_SHARE_DELETE`. Without it, no other process can
delete or replace a file while a connection holds it open.
*/
static HANDLE WINAPI lean_sqlite_create_file_w(LPCWSTR name, DWORD access, DWORD share,
                                               LPSECURITY_ATTRIBUTES sa, DWORD disposition,
                                               DWORD flags, HANDLE templ) {
    return CreateFileW(name, access, share | FILE_SHARE_DELETE, sa, disposition, flags, templ);
}
#endif

static int g_sqlite_initialized = 0;

static int lean_sqlite_init_once(void) {
    int rc = sqlite3_initialize();
    if (rc != SQLITE_OK) {
        return rc;
    }
    sqlite3_mutex * mutex = sqlite3_mutex_alloc(SQLITE_MUTEX_STATIC_APP1);
    sqlite3_mutex_enter(mutex);
    if (!g_sqlite_initialized) {
        g_sqlite_connection_class =
            lean_register_external_class(lean_sqlite_connection_finalize, lean_sqlite_noop_foreach);
        g_sqlite_statement_class = lean_register_external_class(
            lean_sqlite_statement_finalize, lean_sqlite_statement_foreach);
#ifdef _WIN32
        sqlite3_vfs * vfs = sqlite3_vfs_find(NULL);
        if (vfs && vfs->iVersion >= 3 && vfs->xSetSystemCall) {
            vfs->xSetSystemCall(vfs, "CreateFileW", (sqlite3_syscall_ptr)lean_sqlite_create_file_w);
        }
#endif
        g_sqlite_initialized = 1;
    }
    sqlite3_mutex_leave(mutex);
    return SQLITE_OK;
}

static inline lean_sqlite_connection * lean_sqlite_to_connection(b_lean_obj_arg o) {
    return (lean_sqlite_connection *)lean_get_external_data(o);
}

static inline lean_sqlite_statement * lean_sqlite_to_statement(b_lean_obj_arg o) {
    return (lean_sqlite_statement *)lean_get_external_data(o);
}

/*
`IO` functions return an IO result object, and `BaseIO` functions return their value directly.
Errors are `IO.Error.otherError code msg`, with the extended SQLite result code.
*/
static lean_obj_res lean_sqlite_mk_error(int code, char const * msg) {
    return lean_io_result_mk_error(lean_mk_io_error_other_error((uint32_t)code, lean_mk_string(msg)));
}

/*
The error object for a call on `db` that returned `code`, with `sql` as the SQL text of its
statement or NULL. The code and the message of a connection belong to its last call by any thread.
So the message of the connection, and its code, which can be more exact than `code`, count only if
the connection has the primary result code of `code`. Else the error has the general text of
`code`. The mutex of the connection keeps other threads from freeing the message during the copy.
*/
static lean_obj_res lean_sqlite_call_error(sqlite3 * db, int code, char const * sql) {
    if (!db) {
        return lean_sqlite_mk_error(code, sqlite3_errstr(code));
    }
    sqlite3_mutex * mutex = sqlite3_db_mutex(db);
    sqlite3_mutex_enter(mutex);
    int db_code = sqlite3_extended_errcode(db);
    int is_of_this_call = (db_code & 0xff) == (code & 0xff);
    int err_code = is_of_this_call ? db_code : code;
    char const * text = is_of_this_call ? sqlite3_errmsg(db) : sqlite3_errstr(code);
    lean_obj_res err;
    if (sql) {
        char * msg = sqlite3_mprintf("%s (in: %s)", text, sql);
        err = lean_sqlite_mk_error(err_code, msg ? msg : sqlite3_errstr(code));
        sqlite3_free(msg);
    } else {
        err = lean_sqlite_mk_error(err_code, text);
    }
    sqlite3_mutex_leave(mutex);
    return err;
}

static lean_obj_res lean_sqlite_db_error(sqlite3 * db, int code) {
    return lean_sqlite_call_error(db, code, NULL);
}

/* An error of `stmt`. The message includes the SQL text of the statement, without bound values. */
static lean_obj_res lean_sqlite_stmt_error(sqlite3_stmt * stmt, int code) {
    char const * sql = sqlite3_sql(stmt);
    return lean_sqlite_call_error(sqlite3_db_handle(stmt), code, sql ? sql : "");
}

static lean_obj_res lean_sqlite_closed_error(void) {
    return lean_sqlite_mk_error(SQLITE_MISUSE, "the SQLite connection is closed");
}

/* Whether `lean_sqlite_set_temp_directory` has set `sqlite3_temp_directory`. */
static int g_sqlite_temp_directory_set = 0;

LEAN_EXPORT lean_obj_res lean_sqlite_set_temp_directory(b_lean_obj_arg dir) {
    int rc = lean_sqlite_init_once();
    if (rc != SQLITE_OK) {
        return lean_sqlite_db_error(NULL, rc);
    }
    /* Only the first call sets the directory. When SQLite creates an `O_TMPFILE` file, it reads
       `sqlite3_temp_directory` without a lock (`unixOpen`), so a later change could race with it. */
    sqlite3_mutex * mutex = sqlite3MutexAlloc(SQLITE_MUTEX_STATIC_TEMPDIR);
    sqlite3_mutex_enter(mutex);
    rc = SQLITE_OK;
    if (!g_sqlite_temp_directory_set) {
        sqlite3_temp_directory = sqlite3_mprintf("%s", lean_string_cstr(dir));
        g_sqlite_temp_directory_set = sqlite3_temp_directory != NULL;
        rc = g_sqlite_temp_directory_set ? SQLITE_OK : SQLITE_NOMEM;
    }
    sqlite3_mutex_leave(mutex);
    if (rc != SQLITE_OK) {
        return lean_sqlite_db_error(NULL, rc);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_sqlite_open(b_lean_obj_arg uri, uint32_t flags) {
    int rc = lean_sqlite_init_once();
    if (rc != SQLITE_OK) {
        return lean_sqlite_db_error(NULL, rc);
    }
    sqlite3 * db = NULL;
    /* Each connection has its own mutex, so finalizers on other threads are safe. */
    /* Only the access flags of the caller count. `SQLITE_OPEN_NOMUTEX` would win over
       `SQLITE_OPEN_FULLMUTEX`. */
    int access = (int)flags & (SQLITE_OPEN_READONLY | SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE);
    int open_flags = access | SQLITE_OPEN_URI | SQLITE_OPEN_FULLMUTEX;
    rc = sqlite3_open_v2(lean_string_cstr(uri), &db, open_flags, NULL);
    if (rc != SQLITE_OK) {
        lean_obj_res err = lean_sqlite_db_error(db, rc);
        sqlite3_close_v2(db);
        return err;
    }
    sqlite3_extended_result_codes(db, 1);
    /* Index files can come from a download, so they never run code of their own. */
    sqlite3_db_config(db, SQLITE_DBCONFIG_DEFENSIVE, 1, (int *)NULL);
    sqlite3_db_config(db, SQLITE_DBCONFIG_TRUSTED_SCHEMA, 0, (int *)NULL);
    sqlite3_db_config(db, SQLITE_DBCONFIG_ENABLE_VIEW, 0, (int *)NULL);
    sqlite3_db_config(db, SQLITE_DBCONFIG_ENABLE_TRIGGER, 0, (int *)NULL);
    /* The last connection to a database in WAL mode deletes its WAL and its shared memory by name
       when it closes. On Windows, this also holds for a database that another process deleted, so
       the files of a new database at the same path would go. With a persistent WAL, no connection
       deletes them. */
    int persist_wal = 1;
    sqlite3_file_control(db, "main", SQLITE_FCNTL_PERSIST_WAL, &persist_wal);
    lean_sqlite_connection * c = (lean_sqlite_connection *)malloc(sizeof(lean_sqlite_connection));
    c->m_db = db;
    c->m_mutex = sqlite3_mutex_alloc(SQLITE_MUTEX_FAST);
    atomic_init(&c->m_state, 0);
    c->m_statements = NULL;
    return lean_io_result_mk_ok(lean_alloc_external(g_sqlite_connection_class, c));
}

LEAN_EXPORT lean_obj_res lean_sqlite_close(b_lean_obj_arg conn) {
    lean_sqlite_connection * c = lean_sqlite_to_connection(conn);
    atomic_fetch_or(&c->m_state, LEAN_SQLITE_CLOSE_REQUESTED);
    /* If another thread uses the connection, its call closes it (`lean_sqlite_leave`). */
    lean_sqlite_close_if_unused(c);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_sqlite_exec(b_lean_obj_arg conn, b_lean_obj_arg sql) {
    lean_sqlite_connection * c = lean_sqlite_to_connection(conn);
    sqlite3 * db = lean_sqlite_enter(c);
    if (!db) {
        return lean_sqlite_closed_error();
    }
    char * errmsg = NULL;
    int rc = sqlite3_exec(db, lean_string_cstr(sql), NULL, NULL, &errmsg);
    lean_obj_res result;
    if (rc != SQLITE_OK) {
        result = lean_sqlite_mk_error(sqlite3_extended_errcode(db),
                                      errmsg ? errmsg : sqlite3_errstr(rc));
        sqlite3_free(errmsg);
    } else {
        result = lean_io_result_mk_ok(lean_box(0));
    }
    lean_sqlite_leave(c);
    return result;
}

LEAN_EXPORT lean_obj_res lean_sqlite_prepare(b_lean_obj_arg conn, b_lean_obj_arg sql,
                                             uint8_t persistent) {
    lean_sqlite_connection * c = lean_sqlite_to_connection(conn);
    sqlite3 * db = lean_sqlite_enter(c);
    if (!db) {
        return lean_sqlite_closed_error();
    }
    sqlite3_stmt * stmt = NULL;
    unsigned int prep_flags = persistent ? SQLITE_PREPARE_PERSISTENT : 0;
    /* The length includes the final NUL, so that SQLite does not copy the text. */
    int rc = sqlite3_prepare_v3(db, lean_string_cstr(sql), (int)lean_string_size(sql), prep_flags,
                                &stmt, NULL);
    if (rc != SQLITE_OK) {
        lean_obj_res err = lean_sqlite_db_error(db, rc);
        lean_sqlite_leave(c);
        return err;
    }
    if (!stmt) {
        lean_sqlite_leave(c);
        return lean_sqlite_mk_error(SQLITE_MISUSE, "the SQL text contains no statement");
    }
    lean_sqlite_statement * s = (lean_sqlite_statement *)malloc(sizeof(lean_sqlite_statement));
    s->m_stmt = stmt;
    lean_inc(conn);
    s->m_conn = conn;
    sqlite3_mutex_enter(c->m_mutex);
    s->m_prev = NULL;
    s->m_next = c->m_statements;
    if (s->m_next) {
        s->m_next->m_prev = s;
    }
    c->m_statements = s;
    sqlite3_mutex_leave(c->m_mutex);
    /* A close that waited for this call finalizes the new statement, too. */
    lean_sqlite_leave(c);
    return lean_io_result_mk_ok(lean_alloc_external(g_sqlite_statement_class, s));
}

LEAN_EXPORT lean_obj_res lean_sqlite_busy_timeout(b_lean_obj_arg conn, uint32_t ms) {
    lean_sqlite_connection * c = lean_sqlite_to_connection(conn);
    sqlite3 * db = lean_sqlite_enter(c);
    if (!db) {
        return lean_sqlite_closed_error();
    }
    int rc = sqlite3_busy_timeout(db, (int)ms);
    lean_obj_res result =
        rc != SQLITE_OK ? lean_sqlite_db_error(db, rc) : lean_io_result_mk_ok(lean_box(0));
    lean_sqlite_leave(c);
    return result;
}

LEAN_EXPORT lean_obj_res lean_sqlite_interrupt(b_lean_obj_arg conn) {
    lean_sqlite_connection * c = lean_sqlite_to_connection(conn);
    sqlite3 * db = lean_sqlite_enter(c);
    if (db) {
        sqlite3_interrupt(db);
        lean_sqlite_leave(c);
    }
    return lean_box(0);
}

LEAN_EXPORT uint32_t lean_sqlite_limit(b_lean_obj_arg conn, uint32_t id, uint32_t value) {
    lean_sqlite_connection * c = lean_sqlite_to_connection(conn);
    sqlite3 * db = lean_sqlite_enter(c);
    if (!db) {
        return 0;
    }
    uint32_t result = (uint32_t)sqlite3_limit(db, (int)id, (int)value);
    lean_sqlite_leave(c);
    return result;
}

LEAN_EXPORT uint32_t lean_sqlite_error_code(b_lean_obj_arg conn) {
    lean_sqlite_connection * c = lean_sqlite_to_connection(conn);
    sqlite3 * db = lean_sqlite_enter(c);
    if (!db) {
        return 0;
    }
    uint32_t result = (uint32_t)(sqlite3_errcode(db) & 0xff);
    lean_sqlite_leave(c);
    return result;
}

LEAN_EXPORT uint64_t lean_sqlite_changes(b_lean_obj_arg conn) {
    lean_sqlite_connection * c = lean_sqlite_to_connection(conn);
    sqlite3 * db = lean_sqlite_enter(c);
    if (!db) {
        return 0;
    }
    uint64_t result = (uint64_t)sqlite3_changes64(db);
    lean_sqlite_leave(c);
    return result;
}

LEAN_EXPORT uint64_t lean_sqlite_last_insert_rowid(b_lean_obj_arg conn) {
    lean_sqlite_connection * c = lean_sqlite_to_connection(conn);
    sqlite3 * db = lean_sqlite_enter(c);
    if (!db) {
        return 0;
    }
    uint64_t result = (uint64_t)sqlite3_last_insert_rowid(db);
    lean_sqlite_leave(c);
    return result;
}

LEAN_EXPORT uint8_t lean_sqlite_get_autocommit(b_lean_obj_arg conn) {
    lean_sqlite_connection * c = lean_sqlite_to_connection(conn);
    sqlite3 * db = lean_sqlite_enter(c);
    if (!db) {
        return 1;
    }
    uint8_t result = sqlite3_get_autocommit(db) != 0;
    lean_sqlite_leave(c);
    return result;
}

/* Statements */

/*
The SQLite statement of `s` for one call, or NULL after the close of its connection. The caller must
call `lean_sqlite_leave_statement` for each result that is not NULL. A close on another thread then
waits for that call, so that the call never uses a finalized statement.
*/
static sqlite3_stmt * lean_sqlite_enter_statement(lean_sqlite_statement * s) {
    if (!lean_sqlite_enter(lean_sqlite_to_connection(s->m_conn))) {
        return NULL;
    }
    /* Only the close writes `m_stmt`, and it waits for this call. */
    return s->m_stmt;
}

static void lean_sqlite_leave_statement(lean_sqlite_statement * s) {
    lean_sqlite_leave(lean_sqlite_to_connection(s->m_conn));
}

static lean_obj_res lean_sqlite_bind_result(lean_sqlite_statement * s, sqlite3_stmt * st, int rc) {
    lean_obj_res result =
        rc != SQLITE_OK ? lean_sqlite_stmt_error(st, rc) : lean_io_result_mk_ok(lean_box(0));
    lean_sqlite_leave_statement(s);
    return result;
}

LEAN_EXPORT lean_obj_res lean_sqlite_bind_int64(b_lean_obj_arg stmt, uint32_t idx, uint64_t v) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return lean_sqlite_closed_error();
    }
    return lean_sqlite_bind_result(s, st, sqlite3_bind_int64(st, (int)idx, (sqlite3_int64)v));
}

LEAN_EXPORT lean_obj_res lean_sqlite_bind_double(b_lean_obj_arg stmt, uint32_t idx, double v) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return lean_sqlite_closed_error();
    }
    return lean_sqlite_bind_result(s, st, sqlite3_bind_double(st, (int)idx, v));
}

LEAN_EXPORT lean_obj_res lean_sqlite_bind_text(b_lean_obj_arg stmt, uint32_t idx, b_lean_obj_arg v) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return lean_sqlite_closed_error();
    }
    return lean_sqlite_bind_result(
        s, st,
        sqlite3_bind_text64(st, (int)idx, lean_string_cstr(v), lean_string_size(v) - 1,
                            SQLITE_TRANSIENT, SQLITE_UTF8));
}

LEAN_EXPORT lean_obj_res lean_sqlite_bind_blob(b_lean_obj_arg stmt, uint32_t idx, b_lean_obj_arg v) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return lean_sqlite_closed_error();
    }
    return lean_sqlite_bind_result(
        s, st,
        sqlite3_bind_blob64(st, (int)idx, lean_sarray_cptr(v), lean_sarray_size(v),
                            SQLITE_TRANSIENT));
}

LEAN_EXPORT lean_obj_res lean_sqlite_bind_null(b_lean_obj_arg stmt, uint32_t idx) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return lean_sqlite_closed_error();
    }
    return lean_sqlite_bind_result(s, st, sqlite3_bind_null(st, (int)idx));
}

/*
The functions without an error result give a default value after the close of the connection: no
columns, `NULL` columns, and a statement that changes nothing.
*/

LEAN_EXPORT uint8_t lean_sqlite_stmt_readonly(b_lean_obj_arg stmt) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return 1;
    }
    uint8_t result = sqlite3_stmt_readonly(st) != 0;
    lean_sqlite_leave_statement(s);
    return result;
}

LEAN_EXPORT lean_obj_res lean_sqlite_clear_bindings(b_lean_obj_arg stmt) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (st) {
        sqlite3_clear_bindings(st);
        lean_sqlite_leave_statement(s);
    }
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res lean_sqlite_step(b_lean_obj_arg stmt) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return lean_sqlite_closed_error();
    }
    int rc = sqlite3_step(st);
    lean_obj_res result;
    if (rc == SQLITE_ROW) {
        result = lean_io_result_mk_ok(lean_box(1));
    } else if (rc == SQLITE_DONE) {
        result = lean_io_result_mk_ok(lean_box(0));
    } else {
        result = lean_sqlite_stmt_error(st, rc);
        /* Leave the statement ready for the next use after an error. */
        sqlite3_reset(st);
    }
    lean_sqlite_leave_statement(s);
    return result;
}

LEAN_EXPORT lean_obj_res lean_sqlite_reset(b_lean_obj_arg stmt) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (st) {
        /* The result repeats the error of the last step, which `step` already reported. */
        sqlite3_reset(st);
        lean_sqlite_leave_statement(s);
    }
    return lean_box(0);
}

LEAN_EXPORT uint32_t lean_sqlite_column_count(b_lean_obj_arg stmt) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return 0;
    }
    uint32_t result = (uint32_t)sqlite3_column_count(st);
    lean_sqlite_leave_statement(s);
    return result;
}

LEAN_EXPORT uint8_t lean_sqlite_column_type(b_lean_obj_arg stmt, uint32_t idx) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return SQLITE_NULL;
    }
    uint8_t result = (uint8_t)sqlite3_column_type(st, (int)idx);
    lean_sqlite_leave_statement(s);
    return result;
}

LEAN_EXPORT uint64_t lean_sqlite_column_int64(b_lean_obj_arg stmt, uint32_t idx) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return 0;
    }
    uint64_t result = (uint64_t)sqlite3_column_int64(st, (int)idx);
    lean_sqlite_leave_statement(s);
    return result;
}

LEAN_EXPORT double lean_sqlite_column_double(b_lean_obj_arg stmt, uint32_t idx) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return 0.0;
    }
    double result = sqlite3_column_double(st, (int)idx);
    lean_sqlite_leave_statement(s);
    return result;
}

LEAN_EXPORT lean_obj_res lean_sqlite_column_text(b_lean_obj_arg stmt, uint32_t idx) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return lean_mk_string("");
    }
    unsigned char const * txt = sqlite3_column_text(st, (int)idx);
    int n = sqlite3_column_bytes(st, (int)idx);
    /* Files can be damaged or hostile, so this replaces invalid UTF-8. */
    lean_obj_res result =
        txt ? lean_mk_string_from_bytes((char const *)txt, (size_t)n) : lean_mk_string("");
    lean_sqlite_leave_statement(s);
    return result;
}

LEAN_EXPORT lean_obj_res lean_sqlite_column_blob(b_lean_obj_arg stmt, uint32_t idx) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return lean_alloc_sarray(1, 0, 0);
    }
    void const * data = sqlite3_column_blob(st, (int)idx);
    int n = sqlite3_column_bytes(st, (int)idx);
    lean_object * arr = lean_alloc_sarray(1, (size_t)n, (size_t)n);
    if (n > 0 && data) {
        memcpy(lean_sarray_cptr(arr), data, (size_t)n);
    }
    lean_sqlite_leave_statement(s);
    return arr;
}

/* See `Statement.runInt64Rows`, which makes sure that `rows` holds whole rows. */
LEAN_EXPORT lean_obj_res lean_sqlite_run_int64_rows(b_lean_obj_arg stmt, uint32_t ncols,
                                                    b_lean_obj_arg rows) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return lean_sqlite_closed_error();
    }
    size_t size = lean_sarray_size(rows);
    const uint8_t * data = lean_sarray_cptr(rows);
    size_t row_size = (size_t)ncols * 8;
    int rc = SQLITE_OK;
    for (size_t offset = 0; row_size != 0 && offset + row_size <= size; offset += row_size) {
        sqlite3_reset(st);
        for (uint32_t i = 0; i < ncols && rc == SQLITE_OK; i++) {
            const uint8_t * p = data + offset + (size_t)i * 8;
            uint64_t u = 0;
            for (int b = 7; b >= 0; b--) {
                u = (u << 8) | p[b];
            }
            int64_t v = (int64_t)u;
            rc = v == INT64_MIN ? sqlite3_bind_null(st, (int)i + 1)
                                : sqlite3_bind_int64(st, (int)i + 1, v);
        }
        if (rc != SQLITE_OK) {
            break;
        }
        do {
            rc = sqlite3_step(st);
        } while (rc == SQLITE_ROW);
        if (rc != SQLITE_DONE) {
            break;
        }
        rc = SQLITE_OK;
    }
    lean_obj_res result =
        rc != SQLITE_OK ? lean_sqlite_stmt_error(st, rc) : lean_io_result_mk_ok(lean_box(0));
    /* Also after an error, so that the statement is ready for its next use. */
    sqlite3_reset(st);
    lean_sqlite_leave_statement(s);
    return result;
}

/* See `Statement.stepInt64Rows`. */
LEAN_EXPORT lean_obj_res lean_sqlite_step_int64_rows(b_lean_obj_arg stmt, uint32_t ncols,
                                                     uint32_t max_rows) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    sqlite3_stmt * st = lean_sqlite_enter_statement(s);
    if (!st) {
        return lean_sqlite_closed_error();
    }
    size_t row_bytes = (size_t)ncols * 8;
    size_t capacity = row_bytes * (max_rows < 64 ? max_rows : 64);
    lean_object * arr = lean_alloc_sarray(1, 0, capacity);
    size_t size = 0;
    for (uint32_t row = 0; row < max_rows; row++) {
        int rc = sqlite3_step(st);
        if (rc == SQLITE_DONE) {
            break;
        }
        if (rc != SQLITE_ROW) {
            lean_dec(arr);
            lean_obj_res err = lean_sqlite_stmt_error(st, rc);
            sqlite3_reset(st);
            lean_sqlite_leave_statement(s);
            return err;
        }
        if (size + row_bytes > capacity) {
            size_t new_capacity = capacity * 2 < size + row_bytes ? size + row_bytes : capacity * 2;
            lean_object * new_arr = lean_alloc_sarray(1, size, new_capacity);
            memcpy(lean_sarray_cptr(new_arr), lean_sarray_cptr(arr), size);
            lean_dec(arr);
            arr = new_arr;
            capacity = new_capacity;
        }
        uint8_t * out = lean_sarray_cptr(arr) + size;
        for (uint32_t col = 0; col < ncols; col++) {
            uint64_t v = (uint64_t)sqlite3_column_int64(st, (int)col);
            for (int b = 0; b < 8; b++) {
                out[col * 8 + b] = (uint8_t)(v >> (8 * b));
            }
        }
        size += row_bytes;
        lean_to_sarray(arr)->m_size = size;
    }
    lean_sqlite_leave_statement(s);
    return lean_io_result_mk_ok(arr);
}
