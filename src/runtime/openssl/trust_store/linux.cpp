/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sofia Rodrigues
*/

// System roots outside macOS and Windows: the distribution's bundles and hash directories. A read that
// can be used is kept for the process, since parsing a bundle takes tens of milliseconds.

#if !defined(LEAN_EMSCRIPTEN) && !defined(__APPLE__) && !defined(LEAN_WINDOWS)

#include "runtime/openssl/trust_store/internal.h"

#include <openssl/pem.h>
#include <algorithm>
#include <cctype>
#include <cerrno>
#include <cstdio>
#include <dirent.h>
#include <iterator>
#include <memory>
#include <mutex>
#include <new>
#include <string>
#include <sys/stat.h>
#include <vector>

namespace lean {

static char const * const g_fallback_cert_files[] = {
    "/etc/ssl/certs/ca-certificates.crt", // Debian, Ubuntu, Arch, Alpine
    "/etc/pki/tls/certs/ca-bundle.crt", // Fedora, RHEL, CentOS
    "/etc/ssl/ca-bundle.pem", // openSUSE
    "/etc/pki/tls/cacert.pem", // OpenELEC
    "/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem", // CentOS, RHEL 7
    "/etc/ssl/cert.pem", // Alpine, FreeBSD
};

static char const * const g_fallback_cert_dirs[] = { "/etc/ssl/certs", "/etc/pki/tls/certs" };

// p11-kit leaves the certificates an administrator distrusts out of the bundles above, and rejects them
// only in its bundle of OpenSSL trust settings.
static char const * const g_trust_files[] = {
    "/etc/pki/ca-trust/extracted/openssl/ca-bundle.trust.crt", // Fedora, RHEL
    "/etc/ca-certificates/extracted/ca-bundle.trust.crt", // Arch
};

// Where the system's certificates are looked for.
struct root_paths {
    std::vector<std::string> bundles;  // copies of one another: the first holding a certificate is read
    std::string own_bundle;            // the linked OpenSSL's own, read as well ("" for none)
    std::vector<std::string> dirs;     // hash directories
    std::vector<std::string> trust_files;  // read only for their rejections
};

static root_paths system_root_paths() {
    root_paths paths{{std::begin(g_fallback_cert_files), std::end(g_fallback_cert_files)}, "",
                     {std::begin(g_fallback_cert_dirs), std::end(g_fallback_cert_dirs)},
                     {std::begin(g_trust_files), std::end(g_trust_files)}};
#if !defined(LEAN_STANDALONE)
    paths.own_bundle = X509_get_default_cert_file();
    std::string list = X509_get_default_cert_dir();
    for (size_t p = 0; p <= list.size();) {
        size_t end = std::min(list.find(':', p), list.size());
        if (end > p) paths.dirs.push_back(list.substr(p, end - p));
        p = end + 1;
    }
#endif
    return paths;
}

// `hhhhhhhh.N`, in the lowercase hex OpenSSL looks names up in.
static bool is_hashed_cert_name(char const * name) {
    size_t i = 0;
    while (i < 8 && isxdigit((unsigned char)name[i]) && !isupper((unsigned char)name[i])) i++;
    if (i != 8 || name[i] != '.') return false;

    size_t digits = ++i;
    while (isdigit((unsigned char)name[i])) i++;
    return i > digits && name[i] == '\0';
}

struct system_roots {
    x509_stack_ptr certs{sk_X509_new_null()};     // the bundles'
    x509_stack_ptr rejected{sk_X509_new_null()};  // see `read_pem_certs`
    std::vector<std::string> dirs;                // hash directories holding a certificate
    std::string failed;                           // what could not be read to its end, if anything
    bool usable() const { return failed.empty() && (sk_X509_num(certs.get()) > 0 || !dirs.empty()); }
    void note_failed(char const * path) { if (failed.empty()) failed = path; }
};

// Whether `error`, from opening a path, says that nothing is there for this process. A sandbox hides a
// path by denying access to it, which reads the same as a file's own permissions denying it. Anything else
// (no file descriptor or memory left, an I/O error) is a failed read.
static bool is_absent(int error) {
    return error == ENOENT || error == ENOTDIR || error == ELOOP || error == EACCES || error == EPERM;
}

// Appends the certificates of the PEM file `path` to `certs`, read as the store reads them (empty
// passphrase, `TRUSTED CERTIFICATE` blocks keep their trust settings), and returns how many. Those a
// block rejects for a TLS role are also pushed onto `roots->rejected` (see `system_rejections`). A read
// that stops before the end of the file (a corrupt block, a read error, or memory ran out) is noted in
// `roots->failed`, as a rejection may be among what was not read; so is a file that cannot be opened,
// unless it is absent (see `is_absent`). Unlike `X509_STORE_load_file`, this keeps the thread's queued
// errors.
static int read_pem_certs(system_roots * roots, char const * path, STACK_OF(X509) * certs) {
    FILE * file = fopen(path, "rb");
    if (file == nullptr) {
        if (!is_absent(errno)) roots->note_failed(path);
        return 0;
    }

    std::unique_ptr<BIO, released_by<BIO_free>> bio(BIO_new_fp(file, BIO_CLOSE));
    if (bio == nullptr) fclose(file);

    int count = 0;
    bool ok = bio != nullptr;
    while (ok) {
        // Every file read to its end queues an error.
        error_scope errors;
        X509 * cert = PEM_read_bio_X509_AUX(bio.get(), nullptr, nullptr, const_cast<char *>(""));
        if (cert == nullptr) {
            // OpenSSL also reports the end of the file for a read error, and for a line starting with a NUL
            // byte. Such a line is in bytes that are no PEM (a DER certificate among the files a
            // distribution's tools join into the bundle), and has been consumed: the read goes on past it,
            // as a rejection may follow.
            unsigned long error = errors.last();
            bool no_block = ERR_GET_LIB(error) == ERR_LIB_PEM && ERR_GET_REASON(error) == PEM_R_NO_START_LINE;
            if (no_block && feof(file) == 0 && ferror(file) == 0) continue;
            ok = no_block && feof(file) != 0;
            break;
        }

        if (sk_X509_push(certs, cert) <= 0) {
            X509_free(cert);
            ok = false;
            break;
        }

        count++;
        if (rejected_for(cert, X509_TRUST_SSL_SERVER) || rejected_for(cert, X509_TRUST_SSL_CLIENT)) {
            ok = push_ref(roots->rejected.get(), cert);
        }
    }

    if (!ok) roots->note_failed(path);
    return count;
}

// Whether the hash directory holds a certificate.
static bool scan_hash_dir(system_roots * roots, char const * path) {
    std::unique_ptr<DIR, released_by<closedir>> dir(opendir(path));
    if (dir == nullptr) {
        if (!is_absent(errno)) roots->note_failed(path);
        return false;
    }

    bool found = false;
    for (;;) {
        errno = 0;
        dirent * entry = readdir(dir.get());
        if (entry == nullptr) {
            if (errno != 0) roots->note_failed(path);
            break;
        }
        if (!is_hashed_cert_name(entry->d_name)) continue;

        std::string file = std::string(path) + "/" + entry->d_name;
        x509_stack_ptr certs(sk_X509_new_null());
        if (certs == nullptr) {
            roots->note_failed(file.c_str());
            break;
        }
        found = read_pem_certs(roots, file.c_str(), certs.get()) > 0 || found;
    }

    return found;
}

static bool same_file(char const * a, char const * b) {
    struct stat sa, sb;
    return stat(a, &sa) == 0 && stat(b, &sb) == 0 && sa.st_dev == sb.st_dev && sa.st_ino == sb.st_ino;
}

// The certificates found in `paths`, each bundle and directory once however many names reach it (Debian's
// OpenSSL names `/etc/ssl/certs` through a link, and a distribution's usually the bundle just read).
static std::unique_ptr<system_roots> read_system_roots(root_paths const & paths) {
    std::unique_ptr<system_roots> roots(new system_roots());
    if (roots->certs == nullptr || roots->rejected == nullptr) {
        roots->failed = "the certificate list";
        return roots;
    }

    std::string bundle;
    for (std::string const & file : paths.bundles) {
        if (read_pem_certs(roots.get(), file.c_str(), roots->certs.get()) > 0) {
            bundle = file;
            break;
        }
    }
    if (!paths.own_bundle.empty() && (bundle.empty() || !same_file(bundle.c_str(), paths.own_bundle.c_str()))) {
        read_pem_certs(roots.get(), paths.own_bundle.c_str(), roots->certs.get());
    }
    for (std::string const & file : paths.trust_files) {
        x509_stack_ptr ignored(sk_X509_new_null());
        if (ignored == nullptr) roots->note_failed(file.c_str());
        else read_pem_certs(roots.get(), file.c_str(), ignored.get());
    }

    for (std::string const & dir : paths.dirs) {
        bool seen = std::any_of(roots->dirs.begin(), roots->dirs.end(),
                                [&](std::string const & d) { return same_file(d.c_str(), dir.c_str()); });
        if (!seen && scan_hash_dir(roots.get(), dir.c_str())) roots->dirs.push_back(dir);
    }

    return roots;
}

// The context owns its record of the system's rejections.
static int system_rejections_index() {
    static int const index = SSL_CTX_get_ex_new_index(0, nullptr, nullptr, nullptr,
        [](void *, void * rejected, CRYPTO_EX_DATA *, int, long, void *) {
            free_x509_stack(static_cast<STACK_OF(X509) *>(rejected));
        });
    return index;
}

static system_trust add_system_roots(SSL_CTX * ctx, system_roots const & roots, std::string & detail) {
    bool usable = roots.usable();

    // Adding only takes references. The mark keeps the caller's queued errors. The rejections are recorded
    // even for roots that cannot be used, so a caller going on all the same still distrusts them.
    ERR_set_mark();
    X509_STORE * store = SSL_CTX_get_cert_store(ctx);
    x509_stack_ptr rejected(X509_chain_up_ref(roots.rejected.get()));
    STACK_OF(X509) * previous = system_rejections(ctx);
    bool ok = rejected != nullptr && SSL_CTX_set_ex_data(ctx, system_rejections_index(), rejected.get()) == 1;
    if (ok) {
        rejected.release();
        free_x509_stack(previous);
    }
    for (int i = 0; ok && usable && i < sk_X509_num(roots.certs.get()); i++) {
        ok = X509_STORE_add_cert(store, sk_X509_value(roots.certs.get(), i)) == 1;
    }
    for (size_t i = 0; ok && usable && i < roots.dirs.size(); i++) {
        ok = X509_STORE_load_path(store, roots.dirs[i].c_str()) == 1;
    }
    ERR_pop_to_mark();

    if (!ok) {
        detail = "could not add the system's certificates";
        return system_trust::failed;
    }
    if (!roots.failed.empty()) {
        detail = "could not read " + roots.failed + " to its end (it is corrupt or unreadable, or memory ran out)";
        return system_trust::failed;
    }
    if (!usable) {
        detail = OPENSSL_issetugid()
            ? "none of the usual system bundles could be read (list CA certificates in `trust`; "
              "SSL_CERT_FILE and SSL_CERT_DIR are ignored in a set-user-ID or set-group-ID program)"
            : "none of the usual system bundles could be read (list CA certificates in `trust`, or set "
              "SSL_CERT_FILE or SSL_CERT_DIR)";
        return system_trust::absent;
    }
    return system_trust::used;
}

// The roots of the first read that could be used. Never freed: OpenSSL may already be cleaned up when
// static destructors run.
struct system_roots_cache {
    std::mutex mutex;
    system_roots const * kept = nullptr;
};

// Adds the roots found in `paths` to `ctx`, read now unless `cache` keeps them. A read that cannot be used
// is not kept, so the next call reads again: what stopped it (no file descriptor or memory left, a bundle
// being replaced) may have passed.
static system_trust use_roots(system_roots_cache * cache, root_paths const & paths, SSL_CTX * ctx,
                              std::string & detail) {
    std::unique_ptr<system_roots> unusable;
    system_roots const * roots;
    {
        std::lock_guard<std::mutex> lock(cache->mutex);
        if (cache->kept == nullptr) {
            unusable = read_system_roots(paths);
            if (unusable->usable()) cache->kept = unusable.release();
        }
        roots = cache->kept != nullptr ? cache->kept : unusable.get();
    }
    return add_system_roots(ctx, *roots, detail);
}

STACK_OF(X509) * system_rejections(SSL_CTX * ctx) {
    return static_cast<STACK_OF(X509) *>(SSL_CTX_get_ex_data(ctx, system_rejections_index()));
}

system_trust use_system_trust_store(SSL_CTX * ctx, std::string & detail) {
    try {
        static system_roots_cache * const cache = new system_roots_cache();
        return use_roots(cache, system_root_paths(), ctx, detail);
    } catch (std::bad_alloc const &) {
        detail.assign("out of memory");  // short enough to need no allocation
        return system_trust::failed;
    }
}

}

#endif
