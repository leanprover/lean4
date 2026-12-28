/*
Tests of `runtime/openssl/trust_store/`, whose sources are included here since nothing in Lean calls
them yet; that also lets the tests reach their internals. Everything runs offline: certificates are
generated here and handshakes run over BIO pairs.

* Distrust follows the key: a chain through the key of a distrusted certificate is refused wherever on
  the chain it is, whether the caller passes the certificate or the store rejects it for the peer's
  role, also when it is added after the verifier, and even if that certificate is not on the chain.
* Without a trusted root a server chain gets OpenSSL's error, and with `platform` on macOS and Windows
  `X509_V_ERR_CERT_UNTRUSTED`. Name mismatches and client chains are not sent to the platform, and
  OpenSSL's reasons for refusing a chain it built survive the platform.
* A chain the platform accepts is verified again by OpenSSL: names, validity, purpose, key strength,
  distrust, and the session's verify callback and DANE records. No chain made here reaches a root the
  system trusts, so the verdict is planted in the verifier's cache, or a stand-in answers for the
  platform; on macOS the system also evaluates chains against a root given to it as an anchor.
* `use_system_trust_store` adds to the caller's CAs, keeps queued errors, loads nothing on macOS and
  Windows, and elsewhere shares the first read of the system's certificates that can be used, reads
  again after one that cannot, tells a system without certificates from one whose certificates could
  not be read, and records the rejections in its hash directories.

Each test can be run alone by passing its name.
*/
// `windows.cpp` first: `windows.h` must come before OpenSSL's headers.
#include "runtime/openssl/trust_store/windows.cpp"
#include "runtime/openssl/trust_store/macos.cpp"
#include "runtime/openssl/trust_store/linux.cpp"

#if defined(__APPLE__) || defined(LEAN_WINDOWS)
// The verifier asks the platform through `g_platform`, so that a test can answer in its place.
static decltype(&lean::platform_chain) g_platform = lean::platform_chain;
#define platform_chain g_platform
#endif
#include "runtime/openssl/trust_store/verifier.cpp"
#undef platform_chain

#include <openssl/bn.h>
#include <openssl/err.h>
#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/ocsp.h>
#include <openssl/param_build.h>
#include <openssl/pem.h>
#include <openssl/ssl.h>
#include <openssl/x509v3.h>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <functional>
#include <string>
#include <thread>
#include <vector>

#if !defined(LEAN_WINDOWS)
#include <fcntl.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <unistd.h>
#endif
#if defined(__APPLE__)
#include <malloc/malloc.h>
#endif

using namespace lean;

static int g_test_failures = 0;

#define CHECK(cond, what)                                                                     \
    do {                                                                                      \
        if (!(cond)) {                                                                        \
            std::printf("FAIL %s:%d: %s\n", __func__, __LINE__, what);                        \
            g_test_failures++;                                                                \
        }                                                                                     \
    } while (0)

struct test_case { char const * name; void (*run)(); };
static std::vector<test_case> & tests() { static std::vector<test_case> all; return all; }

#define TEST(name)                                                                            \
    static void name();                                                                       \
    [[maybe_unused]] static bool const name##_registered = (tests().push_back({#name, name}), true); \
    static void name()

#if defined(__APPLE__) || defined(LEAN_WINDOWS)
static constexpr bool has_platform = true;
#else
static constexpr bool has_platform = false;
#endif

using key_ptr = std::unique_ptr<EVP_PKEY, released_by<EVP_PKEY_free>>;
using cert_ptr = std::unique_ptr<X509, released_by<X509_free>>;
using ctx_ptr = std::unique_ptr<SSL_CTX, released_by<SSL_CTX_free>>;

static key_ptr ec_key() { return key_ptr(EVP_EC_gen("P-256")); }

static void add_ext(X509 * cert, X509 * issuer, int nid, char const * value) {
    X509V3_CTX v3;
    X509V3_set_ctx_nodb(&v3);
    X509V3_set_ctx(&v3, issuer, cert, nullptr, nullptr, 0);
    X509_EXTENSION * ext = X509V3_EXT_conf_nid(nullptr, &v3, nid, value);
    X509_add_ext(cert, ext, -1);
    X509_EXTENSION_free(ext);
}

struct leaf_opts {
    char const * san = "localhost";          // `DNS:` unless given
    char const * eku = "serverAuth,clientAuth";
    long not_before = -3600, not_after = 86400; // seconds from now
    char const * basic = nullptr;            // in place of the basic constraints the role implies
    char const * usage = nullptr;            // in place of the key usage the role implies
    char const * constraints = nullptr;      // name constraints, for a CA
    bool unknown_critical = false;           // a critical extension no verifier knows
    EVP_MD const * md = nullptr;             // the issuer's digest; SHA-256 unless given
};

// Signed by `issuer` (self-signed when null).
static cert_ptr make_cert(char const * cn, EVP_PKEY * key, X509 * issuer, EVP_PKEY * issuer_key, bool ca,
                          leaf_opts const & opts = {}) {
    static long serial = 1;
    cert_ptr cert(X509_new());
    X509_set_version(cert.get(), X509_VERSION_3);
    ASN1_INTEGER_set(X509_get_serialNumber(cert.get()), serial++);
    X509_gmtime_adj(X509_getm_notBefore(cert.get()), opts.not_before);
    X509_gmtime_adj(X509_getm_notAfter(cert.get()), opts.not_after);
    X509_set_pubkey(cert.get(), key);
    std::unique_ptr<X509_NAME, released_by<X509_NAME_free>> subject(X509_NAME_new());
    X509_NAME_add_entry_by_txt(subject.get(), "CN", MBSTRING_ASC, reinterpret_cast<unsigned char const *>(cn), -1, -1, 0);
    X509_set_subject_name(cert.get(), subject.get());
    X509 * signer = issuer != nullptr ? issuer : cert.get();
    X509_set_issuer_name(cert.get(), X509_get_subject_name(signer));

    add_ext(cert.get(), signer, NID_subject_key_identifier, "hash");
    add_ext(cert.get(), signer, NID_authority_key_identifier, "keyid:always");
    add_ext(cert.get(), signer, NID_basic_constraints,
            opts.basic != nullptr ? opts.basic : ca ? "critical,CA:TRUE" : "critical,CA:FALSE");
    add_ext(cert.get(), signer, NID_key_usage,
            opts.usage != nullptr ? opts.usage : ca ? "critical,keyCertSign,cRLSign" : "critical,digitalSignature");
    if (opts.constraints != nullptr) add_ext(cert.get(), signer, NID_name_constraints, opts.constraints);
    if (opts.unknown_critical) {
        std::unique_ptr<ASN1_OBJECT, released_by<ASN1_OBJECT_free>> oid(OBJ_txt2obj("1.3.6.1.4.1.99999.1", 1));
        std::unique_ptr<ASN1_OCTET_STRING, released_by<ASN1_OCTET_STRING_free>> value(ASN1_OCTET_STRING_new());
        unsigned char null_value[] = {0x05, 0x00};
        ASN1_OCTET_STRING_set(value.get(), null_value, sizeof null_value);
        X509_EXTENSION * ext = X509_EXTENSION_create_by_OBJ(nullptr, oid.get(), 1, value.get());
        X509_add_ext(cert.get(), ext, -1);
        X509_EXTENSION_free(ext);
    }
    if (!ca) {
        add_ext(cert.get(), signer, NID_ext_key_usage, opts.eku);
        std::string name = std::strchr(opts.san, ':') != nullptr ? opts.san : std::string("DNS:") + opts.san;
        add_ext(cert.get(), signer, NID_subject_alt_name, name.c_str());
    }

    X509_sign(cert.get(), issuer_key != nullptr ? issuer_key : key, opts.md != nullptr ? opts.md : EVP_sha256());
    return cert;
}

// A root, an intermediate and a leaf for `localhost`, each of which may be made faulty.
struct faulty_chain {
    key_ptr root_key = ec_key(), inter_key = ec_key(), leaf_key = ec_key();
    cert_ptr root, inter, leaf;
    faulty_chain(leaf_opts const & root_opts, leaf_opts const & inter_opts, leaf_opts const & leaf_opts_,
                 key_ptr key = nullptr) {
        if (key != nullptr) leaf_key = std::move(key);
        root = make_cert("Faulty Root", root_key.get(), nullptr, nullptr, true, root_opts);
        inter = make_cert("Faulty Intermediate", inter_key.get(), root.get(), root_key.get(), true, inter_opts);
        leaf = make_cert("localhost", leaf_key.get(), inter.get(), inter_key.get(), false, leaf_opts_);
    }
};

// Chains with a fault in one of their certificates, which the system may refuse.
struct fault { char const * what; leaf_opts root, inter, leaf; bool small_leaf_key; };
[[maybe_unused]] static std::vector<fault> faults() {
    return {
        {"an intermediate that is no CA", {}, {.basic = "critical,CA:FALSE"}, {}, false},
        {"an intermediate that may not sign certificates", {}, {.usage = "critical,digitalSignature"}, {}, false},
        {"a chain longer than its root allows", {.basic = "critical,CA:TRUE,pathlen:0"}, {}, {}, false},
        {"a name outside the permitted names", {}, {.constraints = "critical,permitted;DNS:example.org"}, {}, false},
        {"an excluded name", {}, {.constraints = "critical,excluded;DNS:localhost"}, {}, false},
        {"an unknown critical extension", {}, {}, {.unknown_critical = true}, false},
        {"a leaf whose key is too small", {}, {}, {}, true},
        {"a leaf signed with SHA-1", {}, {}, {.md = EVP_sha1()}, false},
        {"an intermediate signed with SHA-1", {}, {.md = EVP_sha1()}, {}, false},
    };
}

[[maybe_unused]] static faulty_chain make_faulty(fault const & f) {
    return faulty_chain(f.root, f.inter, f.leaf, f.small_leaf_key ? key_ptr(EVP_RSA_gen(1024)) : nullptr);
}

// Another self-signed CA certificate with `key`: distrusting either distrusts both.
static cert_ptr reissue(EVP_PKEY * key, char const * cn = "Old Root") {
    return make_cert(cn, key, nullptr, nullptr, true);
}

// A copy of `cert` that a `TRUSTED CERTIFICATE` block rejects for `nid` (server or client auth).
static cert_ptr rejected_copy(X509 * cert, int nid) {
    cert_ptr copy(X509_dup(cert));
    X509_add1_reject_object(copy.get(), OBJ_nid2obj(nid));
    return copy;
}

// A copy of `cert` that a `TRUSTED CERTIFICATE` block trusts for `nid` only, and rejects for nothing.
static cert_ptr trusted_copy(X509 * cert, int nid) {
    cert_ptr copy(X509_dup(cert));
    X509_add1_trust_object(copy.get(), OBJ_nid2obj(nid));
    return copy;
}

// A revocation list of `issuer` that revokes `revoked` (nothing if null).
[[maybe_unused]] static std::unique_ptr<X509_CRL, released_by<X509_CRL_free>> make_crl(X509 * issuer, EVP_PKEY * issuer_key, X509 * revoked) {
    std::unique_ptr<X509_CRL, released_by<X509_CRL_free>> crl(X509_CRL_new());
    std::unique_ptr<ASN1_TIME, released_by<ASN1_TIME_free>> time(ASN1_TIME_new());
    X509_CRL_set_version(crl.get(), X509_CRL_VERSION_2);
    X509_CRL_set_issuer_name(crl.get(), X509_get_subject_name(issuer));
    X509_gmtime_adj(time.get(), -3600);
    X509_CRL_set1_lastUpdate(crl.get(), time.get());
    if (revoked != nullptr) {
        X509_REVOKED * entry = X509_REVOKED_new();
        X509_REVOKED_set_serialNumber(entry, X509_get_serialNumber(revoked));
        X509_REVOKED_set_revocationDate(entry, time.get());
        X509_CRL_add0_revoked(crl.get(), entry);
    }
    X509_gmtime_adj(time.get(), 86400);
    X509_CRL_set1_nextUpdate(crl.get(), time.get());
    X509_CRL_sign(crl.get(), issuer_key, EVP_sha256());
    return crl;
}

static x509_stack_ptr stack(std::initializer_list<X509 *> certs) {
    x509_stack_ptr sk(sk_X509_new_null());
    for (X509 * cert : certs) push_ref(sk.get(), cert);
    return sk;
}

// A root signing a leaf for `localhost`, optionally through an intermediate.
struct pki {
    key_ptr root_key = ec_key(), inter_key = ec_key(), leaf_key = ec_key();
    cert_ptr root = make_cert("Test Root", root_key.get(), nullptr, nullptr, true);
    cert_ptr inter;
    cert_ptr leaf;

    explicit pki(bool intermediate = false, leaf_opts const & opts = {}, key_ptr key = nullptr) {
        if (key != nullptr) leaf_key = std::move(key);
        if (intermediate) inter = make_cert("Test Intermediate", inter_key.get(), root.get(), root_key.get(), true);
        X509 * issuer = intermediate ? inter.get() : root.get();
        leaf = make_cert("localhost", leaf_key.get(), issuer, intermediate ? inter_key.get() : root_key.get(), false,
                         opts);
    }
};

static ctx_ptr server_ctx(X509 * cert, EVP_PKEY * key, std::initializer_list<X509 *> extra = {}) {
    ctx_ptr ctx(SSL_CTX_new(TLS_server_method()));
    SSL_CTX_use_certificate(ctx.get(), cert);
    SSL_CTX_use_PrivateKey(ctx.get(), key);
    for (X509 * c : extra) SSL_CTX_add1_chain_cert(ctx.get(), c);
    return ctx;
}

static ctx_ptr server_ctx(pki & p) {
    if (p.inter == nullptr) return server_ctx(p.leaf.get(), p.leaf_key.get());
    return server_ctx(p.leaf.get(), p.leaf_key.get(), {p.inter.get()});
}

// A client trusting `roots`, without the chain verifier.
static ctx_ptr bare_client(std::initializer_list<X509 *> roots, int mode = SSL_VERIFY_PEER) {
    ctx_ptr ctx(SSL_CTX_new(TLS_client_method()));
    SSL_CTX_set_verify(ctx.get(), mode, nullptr);
    for (X509 * root : roots) X509_STORE_add_cert(SSL_CTX_get_cert_store(ctx.get()), root);
    return ctx;
}

// A client trusting `roots`, with the chain verifier installed.
static ctx_ptr client_ctx(std::initializer_list<X509 *> roots, bool platform, STACK_OF(X509) * given = nullptr,
                          int mode = SSL_VERIFY_PEER) {
    ctx_ptr ctx = bare_client(roots, mode);
    CHECK(install_chain_verifier(ctx.get(), SSL_CTX_get_cert_store(ctx.get()), X509_TRUST_SSL_SERVER, platform, given),
          "install failed");
    return ctx;
}

// Runs `work(t)` on `n` threads at once.
template<typename F> static void in_threads(int n, F && work) {
    std::vector<std::thread> threads;
    for (int t = 0; t < n; t++) threads.emplace_back([&work, t] { work(t); });
    for (std::thread & thread : threads) thread.join();
}

// A server requiring a client certificate, verifying it against `roots` for the client role.
static ctx_ptr client_verifying_server(pki & p, std::initializer_list<X509 *> roots, bool platform,
                                       STACK_OF(X509) * given = nullptr) {
    ctx_ptr ctx = server_ctx(p);
    SSL_CTX_set_verify(ctx.get(), SSL_VERIFY_PEER | SSL_VERIFY_FAIL_IF_NO_PEER_CERT, nullptr);
    X509_STORE * store = SSL_CTX_get_cert_store(ctx.get());
    for (X509 * root : roots) X509_STORE_add_cert(store, root);
    CHECK(install_chain_verifier(ctx.get(), store, X509_TRUST_SSL_CLIENT, platform, given), "install failed");
    return ctx;
}

static ctx_ptr presenting_client(X509 * cert, EVP_PKEY * key) {
    ctx_ptr ctx(SSL_CTX_new(TLS_client_method()));
    SSL_CTX_use_certificate(ctx.get(), cert);
    SSL_CTX_use_PrivateKey(ctx.get(), key);
    return ctx;
}

struct outcome {
    bool completed;
    long client_verify, server_verify;
    std::string peername;  // the name the client's verification matched
    int verified;          // the length of the client's verified chain
    unsigned long queued;  // an error a side's completed handshake left on the thread's queue
    bool raw_key;          // the server sent a raw public key in place of a certificate
};

// A handshake between fresh sessions of the two contexts over a BIO pair, the client expecting `host`
// (or the IP address `ip`; with neither, the names the client's context expects) once `prepare` has set
// its session up.
static outcome handshake_sessions(SSL * c, SSL * s, char const * host = "localhost", char const * ip = nullptr,
                                  std::function<void(SSL *)> const & prepare = {});

static outcome handshake(SSL_CTX * client, SSL_CTX * server, char const * host = "localhost",
                         char const * ip = nullptr, std::function<void(SSL *)> const & prepare = {}) {
    return handshake_sessions(SSL_new(client), SSL_new(server), host, ip, prepare);
}

// As `handshake`, on sessions it takes over.
static outcome handshake_sessions(SSL * c, SSL * s, char const * host, char const * ip,
                                  std::function<void(SSL *)> const & prepare) {
    BIO * cb = nullptr;
    BIO * sb = nullptr;
    BIO_new_bio_pair(&cb, 0, &sb, 0);
    SSL_set_bio(c, cb, cb);
    SSL_set_bio(s, sb, sb);
    SSL_set_connect_state(c);
    SSL_set_accept_state(s);
    // A name OpenSSL does not take would leave the peer's name unchecked.
    if (ip != nullptr) {
        CHECK(X509_VERIFY_PARAM_set1_ip_asc(SSL_get0_param(c), ip) == 1, "the address was not taken");
    } else if (host != nullptr) {
        SSL_set_tlsext_host_name(c, host);
        CHECK(X509_VERIFY_PARAM_set1_host(SSL_get0_param(c), host, 0) == 1, "the name was not taken");
    }
    if (prepare) prepare(c);

    // Every call starts by clearing the queue, so it is read after the call that completes each side.
    unsigned long queued = 0;
    bool done[2] = {false, false}, failed = false;
    SSL * sides[2] = {c, s};
    for (int round = 0; round < 64 && !failed && !(done[0] && done[1]); round++) {
        for (int i = 0; i < 2 && !failed; i++) {
            if (done[i]) continue;
            int r = SSL_do_handshake(sides[i]);
            int e = r == 1 ? SSL_ERROR_NONE : SSL_get_error(sides[i], r);
            done[i] = r == 1;
            if (done[i] && queued == 0) queued = ERR_peek_error();
            failed = e != SSL_ERROR_NONE && e != SSL_ERROR_WANT_READ && e != SSL_ERROR_WANT_WRITE;
        }
    }

    char const * peer = SSL_get0_peername(c);
#if OPENSSL_VERSION_NUMBER >= 0x30200000L
    bool raw_key = SSL_get_negotiated_server_cert_type(c) == TLSEXT_cert_type_rpk;
#else
    bool raw_key = false;
#endif
    outcome out{done[0] && done[1], SSL_get_verify_result(c), SSL_get_verify_result(s), peer != nullptr ? peer : "",
                sk_X509_num(SSL_get0_verified_chain(c)), queued, raw_key};
    SSL_free(c);
    SSL_free(s);
    ERR_clear_error();
    return out;
}

// Also that no error is left queued, which libssl would read as the next call's failure. `out` is
// evaluated once: it is usually a handshake.
#define EXPECT_OK(out, what)                                                                   \
    do {                                                                                       \
        outcome const & got_ = (out);                                                          \
        CHECK(got_.completed && got_.client_verify == X509_V_OK && got_.queued == 0, what);    \
    } while (0)
#define EXPECT_REFUSED(out, code, what)                                                        \
    do {                                                                                       \
        outcome const & got_ = (out);                                                          \
        CHECK(!got_.completed && got_.client_verify == (code), what);                          \
    } while (0)

[[maybe_unused]] static std::vector<unsigned char> der(X509 * cert) {
    unsigned char * bytes = nullptr;
    int n = i2d_X509(cert, &bytes);
    std::vector<unsigned char> out(bytes, bytes + n);
    OPENSSL_free(bytes);
    return out;
}

// The SHA-256 digest of `cert`'s public key, as a TLSA record with selector 1 and matching type 1 holds it.
static std::vector<unsigned char> key_digest(X509 * cert) {
    unsigned char * spki = nullptr;
    int n = i2d_X509_PUBKEY(X509_get_X509_PUBKEY(cert), &spki);
    std::vector<unsigned char> digest(32);
    EVP_Digest(spki, n, digest.data(), nullptr, EVP_sha256(), nullptr);
    OPENSSL_free(spki);
    return digest;
}

// `cert`'s public key as a TLSA record with selector 1 and matching type 0 holds it.
static std::vector<unsigned char> key_der(X509 * cert) {
    unsigned char * spki = nullptr;
    int n = i2d_X509_PUBKEY(X509_get_X509_PUBKEY(cert), &spki);
    std::vector<unsigned char> out(spki, spki + n);
    OPENSSL_free(spki);
    return out;
}

struct tlsa { uint8_t usage, selector, matching; std::vector<unsigned char> data; };

// Sets a session up to verify `localhost` under DANE with `records`; its context must have DANE enabled.
static std::function<void(SSL *)> with_dane(std::vector<tlsa> records) {
    return [records](SSL * ssl) {
        bool ok = SSL_dane_enable(ssl, "localhost") == 1;
        for (tlsa const & r : records) {
            ok = ok && SSL_dane_tlsa_add(ssl, r.usage, r.selector, r.matching, r.data.data(), r.data.size()) == 1;
        }
        CHECK(ok, "the TLSA records were not taken");
    };
}

#if defined(__APPLE__) || defined(LEAN_WINDOWS)
// A client that defers to the platform, with `root` in its store unless the platform is to supply it.
static ctx_ptr client_reaching(X509 * root, bool through_platform) {
    return through_platform ? client_ctx({}, true) : client_ctx({root}, true);
}

static chain_verifier * verifier_of(SSL_CTX * ctx) {
    return static_cast<chain_verifier *>(SSL_CTX_get_ex_data(ctx, chain_verifier_index()));
}

// Records in `ctx`'s verdict cache that the platform built `chain` (leaf first) for a peer sending `sent`
// and expected as `hosts` (none for a peer expected at an address), `age` ago.
static void plant_verdict(SSL_CTX * ctx, std::initializer_list<X509 *> sent, std::initializer_list<X509 *> chain,
                          std::initializer_list<char const *> hosts, std::chrono::steady_clock::duration age = {}) {
    std::unique_ptr<X509_VERIFY_PARAM, released_by<X509_VERIFY_PARAM_free>> param(X509_VERIFY_PARAM_new());
    for (char const * host : hosts) X509_VERIFY_PARAM_add1_host(param.get(), host, 0);
    verdict_key key;
    bool keyed = verifier_of(ctx) != nullptr && make_verdict_key(stack(sent).get(), param.get(), &key);
    CHECK(keyed, "could not plant a verdict");
    if (keyed) remember_verdict(verifier_of(ctx), key, stack(chain).get(), std::chrono::steady_clock::now() - age);
}

static STACK_OF(X509) * g_answer = nullptr;  // null: the stand-in refuses with `g_refusal`
static bool g_answer_follows_leaf = false;
static int g_refusal = 0;
static std::atomic<int> g_asked{0};

static STACK_OF(X509) * stand_in_platform(X509_STORE_CTX *, STACK_OF(X509) * candidates, int, int * error) {
    g_asked++;
    if (g_answer == nullptr) {
        *error = g_refusal;
        return nullptr;
    }
    if (!g_answer_follows_leaf) return X509_chain_up_ref(g_answer);
    x509_stack_ptr chain = stack({sk_X509_value(candidates, 0)});
    for (int i = 0; i < sk_X509_num(g_answer); i++) push_ref(chain.get(), sk_X509_value(g_answer, i));
    return chain.release();
}

// While it lives, a stand-in answers for the platform: with the chain `certs` for every peer (or, with
// `follows_leaf`, each peer's own leaf and then `certs`), or with a refusal. `g_asked` counts how often it
// was asked.
struct platform_answers {
    x509_stack_ptr chain;
    explicit platform_answers(std::initializer_list<X509 *> certs, bool follows_leaf = false) : chain(stack(certs)) {
        g_answer_follows_leaf = follows_leaf;
        install();
    }
    explicit platform_answers(int refusal) { g_refusal = refusal; install(); }
    ~platform_answers() { g_platform = lean::platform_chain; }
    void install() {
        g_answer = chain.get();
        g_asked = 0;
        g_platform = stand_in_platform;
    }
};
#endif

#if !defined(LEAN_WINDOWS)
// A fresh directory under the system's temporary directory, removed with its files.
struct temp_dir {
    std::string path;
    temp_dir() {
        std::string tmpl = (std::filesystem::temp_directory_path() / "lean-trust-XXXXXX").string();
        if (mkdtemp(tmpl.data()) == nullptr) {
            std::printf("could not create %s\n", tmpl.c_str());
            std::exit(2);
        }
        path = tmpl;
    }
    ~temp_dir() {
        std::error_code ignored;
        std::filesystem::remove_all(path, ignored);
    }
    std::string file(std::string const & name) const { return path + "/" + name; }
};

static void write_pem(std::string const & path, std::initializer_list<X509 *> certs, bool aux = false) {
    FILE * f = std::fopen(path.c_str(), "a");
    for (X509 * cert : certs) aux ? PEM_write_X509_AUX(f, cert) : PEM_write_X509(f, cert);
    std::fclose(f);
}

// The name a hash directory holds `cert` under, as its `n`-th certificate of that subject.
static std::string hashed_name(X509 * cert, int n = 0) {
    char name[32];
    std::snprintf(name, sizeof name, "%08lx.%d", X509_subject_name_hash(cert), n);
    return name;
}
#endif

// ---------------------------------------------------------------------------------------------------
// Distrust.

static int g_certs_freed = 0;

TEST(push_ref_takes_a_reference) {
    static int const index = X509_get_ex_new_index(0, nullptr, nullptr, nullptr,
                                                   [](void *, void *, CRYPTO_EX_DATA *, int, long, void *) { g_certs_freed++; });
    key_ptr key = ec_key();
    X509 * cert = reissue(key.get()).release();
    X509_set_ex_data(cert, index, &g_certs_freed);
    g_certs_freed = 0;
    stack({cert});  // freed at once
    CHECK(g_certs_freed == 0, "the stack freed a certificate it held no reference to");
    X509_free(cert);
    CHECK(g_certs_freed == 1, "the certificate was not freed with its last reference");
}

TEST(distrust_follows_the_key) {
    key_ptr shared = ec_key(), other = ec_key(), rsa(EVP_RSA_gen(2048));
    cert_ptr original = reissue(shared.get(), "Original"), reissued = reissue(shared.get(), "Reissued");
    cert_ptr unrelated = reissue(other.get(), "Unrelated"), rsa_cert = reissue(rsa.get(), "RSA");
    x509_stack_ptr distrusted = stack({original.get(), rsa_cert.get()});

    // An error already queued must survive, and comparing EC with RSA keys must add none.
    ERR_clear_error();
    ERR_raise(ERR_LIB_USER, 42);
    unsigned long marker = ERR_peek_last_error();
    CHECK(has_distrusted_key(distrusted.get(), reissued.get()), "re-issued certificate with the key not matched");
    CHECK(!has_distrusted_key(distrusted.get(), unrelated.get()), "certificate with another key matched");
    CHECK(ERR_peek_error() == marker && ERR_peek_last_error() == marker, "error queue changed by the comparison");
    ERR_clear_error();

    CHECK(!has_distrusted_key(stack({}).get(), reissued.get()), "matched against an empty list");

    // An older error of OpenSSL's own does not pass for a comparison that could not be made.
    ERR_raise(ERR_LIB_PEM, PEM_R_NO_START_LINE);
    CHECK(!has_distrusted_key(distrusted.get(), unrelated.get()), "an older queued error made different keys match");
    ERR_clear_error();
}

// One key has several encodings: an EC point compressed or not, an RSA key as RSA-PSS.
TEST(distrust_follows_the_key_across_encodings) {
    key_ptr ec = ec_key();
    key_ptr compressed(EVP_PKEY_dup(ec.get()));
    EVP_PKEY_set_utf8_string_param(compressed.get(), OSSL_PKEY_PARAM_EC_POINT_CONVERSION_FORMAT, "compressed");
    cert_ptr plain_ec = reissue(ec.get(), "EC"), compressed_ec = reissue(compressed.get(), "EC compressed");
    CHECK(ASN1_STRING_cmp(X509_get0_pubkey_bitstr(plain_ec.get()), X509_get0_pubkey_bitstr(compressed_ec.get())) != 0,
          "the point was not compressed");
    CHECK(has_distrusted_key(stack({compressed_ec.get()}).get(), plain_ec.get()), "a compressed point was not matched");

    key_ptr rsa(EVP_RSA_gen(2048));
    BIGNUM * n = nullptr, * e = nullptr;
    EVP_PKEY_get_bn_param(rsa.get(), OSSL_PKEY_PARAM_RSA_N, &n);
    EVP_PKEY_get_bn_param(rsa.get(), OSSL_PKEY_PARAM_RSA_E, &e);
    std::unique_ptr<OSSL_PARAM_BLD, released_by<OSSL_PARAM_BLD_free>> build(OSSL_PARAM_BLD_new());
    OSSL_PARAM_BLD_push_BN(build.get(), OSSL_PKEY_PARAM_RSA_N, n);
    OSSL_PARAM_BLD_push_BN(build.get(), OSSL_PKEY_PARAM_RSA_E, e);
    std::unique_ptr<OSSL_PARAM, released_by<OSSL_PARAM_free>> params(OSSL_PARAM_BLD_to_param(build.get()));
    std::unique_ptr<EVP_PKEY_CTX, released_by<EVP_PKEY_CTX_free>> pss_ctx(EVP_PKEY_CTX_new_from_name(nullptr, "RSA-PSS", nullptr));
    EVP_PKEY * pss_raw = nullptr;
    EVP_PKEY_fromdata_init(pss_ctx.get());
    EVP_PKEY_fromdata(pss_ctx.get(), &pss_raw, EVP_PKEY_PUBLIC_KEY, params.get());
    key_ptr pss(pss_raw);
    BN_free(n);
    BN_free(e);

    // Signed by another key: only the subject key matters.
    cert_ptr plain_rsa = reissue(rsa.get(), "RSA");
    cert_ptr pss_rsa = make_cert("RSA-PSS", pss.get(), plain_rsa.get(), rsa.get(), true);
    CHECK(pss != nullptr && EVP_PKEY_eq(X509_get0_pubkey(pss_rsa.get()), rsa.get()) != 1, "the keys compare equal");
    CHECK(has_distrusted_key(stack({pss_rsa.get()}).get(), plain_rsa.get()), "an RSA-PSS copy of the key was not matched");
    // The same for a key that comes without a certificate.
    CHECK(is_distrusted_bare_key(stack({plain_rsa.get()}).get(), pss.get()), "an RSA-PSS copy of the key was not matched bare");
    CHECK(is_distrusted_bare_key(stack({plain_ec.get()}).get(), compressed.get()), "a compressed point was not matched bare");
    CHECK(!is_distrusted_bare_key(stack({plain_ec.get()}).get(), rsa.get()), "another key was matched bare");
}

TEST(trusted_chains_verify) {
    for (bool intermediate : {false, true}) {
        pki p(intermediate);
        ctx_ptr server = server_ctx(p);
        for (bool platform : {false, true}) {
            ctx_ptr client = client_ctx({p.root.get()}, platform);
            EXPECT_OK(handshake(client.get(), server.get()), "a trusted chain was refused");
        }
    }
}

TEST(distrusted_keys_are_refused_anywhere_on_the_chain) {
    pki p(true);
    ctx_ptr server = server_ctx(p);
    key_ptr other_key = ec_key();
    cert_ptr other_root = reissue(other_key.get(), "Other Root");
    cert_ptr old_root = reissue(p.root_key.get());
    cert_ptr cross = make_cert("Cross Intermediate", p.inter_key.get(), other_root.get(), other_key.get(), true);

    for (X509 * distrusted : {old_root.get(), cross.get(), p.leaf.get()}) {
        x509_stack_ptr given = stack({distrusted});
        for (bool platform : {false, true}) {
            ctx_ptr client = client_ctx({p.root.get()}, platform, given.get());
            EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                           "a chain through a distrusted key completed");
        }
    }

    // The same context still accepts a chain through other keys.
    pki q;
    x509_stack_ptr given = stack({old_root.get()});
    ctx_ptr client = client_ctx({p.root.get(), q.root.get()}, false, given.get());
    ctx_ptr other_server = server_ctx(q);
    EXPECT_OK(handshake(client.get(), other_server.get()), "distrust spilled onto an unrelated chain");
}

TEST(distrust_applies_to_the_chain_not_to_what_the_peer_sends) {
    pki p;
    key_ptr other_key = ec_key();
    cert_ptr bystander = reissue(other_key.get(), "Bystander");
    x509_stack_ptr given = stack({bystander.get()});
    // The peer sends a certificate with a distrusted key that is not on the path to the root.
    ctx_ptr server = server_ctx(p.leaf.get(), p.leaf_key.get(), {bystander.get()});
    ctx_ptr client = client_ctx({p.root.get()}, false, given.get());
    EXPECT_OK(handshake(client.get(), server.get()), "a certificate off the chain was held against it");
}

// A peer padding its chain with unrelated certificates changes no verdict.
TEST(padded_chains_keep_their_verdicts) {
    pki p;
    std::vector<key_ptr> keys;
    std::vector<cert_ptr> padding;
    ctx_ptr server = server_ctx(p.leaf.get(), p.leaf_key.get());
    for (int i = 0; i < 20; i++) {
        keys.push_back(ec_key());
        padding.push_back(reissue(keys.back().get(), "Padding"));
        SSL_CTX_add1_chain_cert(server.get(), padding.back().get());
    }
    x509_stack_ptr given = stack({padding[0].get()});
    for (bool platform : {false, true}) {
        ctx_ptr trusting = client_ctx({p.root.get()}, platform, given.get());
        EXPECT_OK(handshake(trusting.get(), server.get()), "a padded chain to a trusted root was refused");
        ctx_ptr unknown = client_ctx({}, platform);
        EXPECT_REFUSED(handshake(unknown.get(), server.get()),
                       platform && has_platform ? X509_V_ERR_CERT_UNTRUSTED : X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY,
                       "a padded chain to an unknown root got another verdict");
    }
}

TEST(store_supplied_intermediates_are_checked) {
    pki p(true);
    ctx_ptr server = server_ctx(p.leaf.get(), p.leaf_key.get());  // the leaf alone
    for (bool platform : {false, true}) {
        ctx_ptr client = client_ctx({p.root.get(), p.inter.get()}, platform);
        EXPECT_OK(handshake(client.get(), server.get()), "a chain through the store's intermediate was refused");

        x509_stack_ptr given = stack({p.inter.get()});
        ctx_ptr wary = client_ctx({p.root.get(), p.inter.get()}, platform, given.get());
        EXPECT_REFUSED(handshake(wary.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                       "a distrusted intermediate from the store was used");
    }
}

TEST(store_rejections_count_before_and_after_install) {
    pki p;
    ctx_ptr server = server_ctx(p);
    cert_ptr rejected = rejected_copy(reissue(p.root_key.get()).get(), NID_server_auth);

    ctx_ptr before = client_ctx({p.root.get(), rejected.get()}, false);
    EXPECT_REFUSED(handshake(before.get(), server.get()), X509_V_ERR_CERT_REJECTED, "a store rejection was ignored");

    ctx_ptr after = client_ctx({p.root.get()}, false);
    EXPECT_OK(handshake(after.get(), server.get()), "baseline handshake failed");
    X509_STORE_add_cert(SSL_CTX_get_cert_store(after.get()), rejected.get());
    EXPECT_REFUSED(handshake(after.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                   "a rejection added after install was ignored");
}

// OpenSSL reads a rejection of any extended key usage as one of every role.
TEST(rejecting_any_usage_distrusts) {
    pki p;
    ctx_ptr server = server_ctx(p);
    cert_ptr rejected = rejected_copy(reissue(p.root_key.get()).get(), NID_anyExtendedKeyUsage);
    ctx_ptr client = client_ctx({p.root.get(), rejected.get()}, false);
    EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                   "a rejection for any usage was ignored");
}

// A block that trusts a certificate for some uses grants its own copy nothing for the others, which
// OpenSSL enforces for the copy the store holds. It rejects nothing, so it says nothing against the key.
TEST(blocks_trusting_other_uses_distrust_no_key) {
    pki p;
    ctx_ptr server = server_ctx(p);
    cert_ptr for_email = trusted_copy(reissue(p.root_key.get()).get(), NID_email_protect);
    ctx_ptr client = client_ctx({p.root.get(), for_email.get()}, false);
    EXPECT_OK(handshake(client.get(), server.get()), "a certificate trusted for e-mail only distrusted its key");

    ctx_ptr only = client_ctx({trusted_copy(p.root.get(), NID_email_protect).get()}, false);
    EXPECT_REFUSED(handshake(only.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                   "a root trusted for e-mail only was trusted for servers");
}

// libssl verifies against a separate verify store when one is set; its rejections count.
TEST(verify_store_rejections_count) {
    pki p;
    ctx_ptr server = server_ctx(p);
    cert_ptr rejected = rejected_copy(reissue(p.root_key.get()).get(), NID_server_auth);

    ctx_ptr client = client_ctx({}, false);
    X509_STORE * verify_store = X509_STORE_new();
    X509_STORE_add_cert(verify_store, p.root.get());
    SSL_CTX_set0_verify_cert_store(client.get(), verify_store);
    EXPECT_OK(handshake(client.get(), server.get()), "the verify store's root was not used");
    X509_STORE_add_cert(verify_store, rejected.get());
    EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                   "a rejection in the verify store was ignored");
}

#if !defined(LEAN_WINDOWS)
// A hash directory is read on lookup, so a verification can itself bring a rejection into its store.
TEST(rejections_read_during_the_verification_count) {
    temp_dir dir;
    pki p;
    ctx_ptr server = server_ctx(p);
    // Expired, so the lookup that reads both certificates never picks it over the root.
    cert_ptr old_root = make_cert("Test Root", p.root_key.get(), nullptr, nullptr, true,
                                  {.not_before = -7200, .not_after = -3600});
    write_pem(dir.file(hashed_name(p.root.get(), 0)), {p.root.get()});
    write_pem(dir.file(hashed_name(old_root.get(), 1)), {rejected_copy(old_root.get(), NID_server_auth).get()}, true);

    for (bool platform : {false, true}) {
        ctx_ptr client = client_ctx({}, platform);
        X509_STORE_load_path(SSL_CTX_get_cert_store(client.get()), dir.path.c_str());
        EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                       "a rejection the verification read was missed");
        EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                       "a rejection read by an earlier verification was missed");
    }
}
#endif

TEST(distrust_is_per_role) {
    pki p;
    cert_ptr old_root = reissue(p.root_key.get());
    cert_ptr for_servers = rejected_copy(old_root.get(), NID_server_auth);
    cert_ptr for_clients = rejected_copy(old_root.get(), NID_client_auth);
    ctx_ptr client = presenting_client(p.leaf.get(), p.leaf_key.get());

    ctx_ptr lenient = client_verifying_server(p, {p.root.get(), for_servers.get()}, false);
    outcome ok = handshake(client.get(), lenient.get());
    CHECK(ok.completed && ok.server_verify == X509_V_OK, "a server-auth rejection refused a client");

    ctx_ptr strict = client_verifying_server(p, {p.root.get(), for_clients.get()}, false);
    outcome refused = handshake(client.get(), strict.get());
    CHECK(!refused.completed && refused.server_verify == X509_V_ERR_CERT_REJECTED,
          "a client-auth rejection did not refuse the client");

    x509_stack_ptr given = stack({old_root.get()});
    ctx_ptr wary = client_verifying_server(p, {p.root.get()}, true, given.get());
    outcome distrusted = handshake(client.get(), wary.get());
    CHECK(!distrusted.completed && distrusted.server_verify == X509_V_ERR_CERT_REJECTED,
          "the caller's distrust did not apply to a client");

    // A rejection counts for the role the verifier was given and for the one the session's side implies.
    // Here the verifier of a session that accepts connections was told its peers are servers.
    for (X509 * rejection : {for_clients.get(), for_servers.get()}) {
        ctx_ptr mistaken = server_ctx(p);
        SSL_CTX_set_verify(mistaken.get(), SSL_VERIFY_PEER | SSL_VERIFY_FAIL_IF_NO_PEER_CERT, nullptr);
        X509_STORE * store = SSL_CTX_get_cert_store(mistaken.get());
        X509_STORE_add_cert(store, p.root.get());
        X509_STORE_add_cert(store, rejection);
        CHECK(install_chain_verifier(mistaken.get(), store, X509_TRUST_SSL_SERVER, false, nullptr), "install failed");
        outcome out = handshake(client.get(), mistaken.get());
        CHECK(!out.completed && out.server_verify == X509_V_ERR_CERT_REJECTED, "a rejection for one of the two roles was missed");
    }

    // And here a session that accepts connections does verify its peers as servers.
    ctx_ptr peer_to_peer = server_ctx(p);
    SSL_CTX_set_verify(peer_to_peer.get(), SSL_VERIFY_PEER | SSL_VERIFY_FAIL_IF_NO_PEER_CERT, nullptr);
    SSL_CTX_set_purpose(peer_to_peer.get(), X509_PURPOSE_SSL_SERVER);
    SSL_CTX_set_trust(peer_to_peer.get(), X509_TRUST_SSL_SERVER);
    X509_STORE * store = SSL_CTX_get_cert_store(peer_to_peer.get());
    X509_STORE_add_cert(store, p.root.get());
    CHECK(install_chain_verifier(peer_to_peer.get(), store, X509_TRUST_SSL_SERVER, false, nullptr), "install failed");
    outcome trusted = handshake(client.get(), peer_to_peer.get());
    CHECK(trusted.completed && trusted.server_verify == X509_V_OK, "a peer verified as a server was refused");
    X509_STORE_add_cert(store, for_servers.get());
    outcome as_server = handshake(client.get(), peer_to_peer.get());
    CHECK(!as_server.completed && as_server.server_verify == X509_V_ERR_CERT_REJECTED,
          "a server-auth rejection did not refuse a peer verified as a server");
}

TEST(non_verifying_session_records_distrust) {
    pki p;
    ctx_ptr server = server_ctx(p);
    x509_stack_ptr given = stack({reissue(p.root_key.get()).get()});
    ctx_ptr client = client_ctx({p.root.get()}, true, given.get(), SSL_VERIFY_NONE);
    outcome out = handshake(client.get(), server.get());
    CHECK(out.completed && out.client_verify == X509_V_ERR_CERT_REJECTED,
          "a non-verifying session failed or read as verified");
}

#if OPENSSL_VERSION_NUMBER >= 0x30200000L
// A peer may send a raw public key in place of a certificate (RFC 7250), which a DANE record establishes.
TEST(raw_public_keys_are_held_to_distrust) {
    pki p;
    ctx_ptr server = server_ctx(p);
    unsigned char types[] = {TLSEXT_cert_type_rpk, TLSEXT_cert_type_x509};
    SSL_CTX_set1_server_cert_type(server.get(), types, sizeof types);
    auto raw = [&](SSL * ssl) {
        with_dane({{3, 1, 1, key_digest(p.leaf.get())}})(ssl);
        SSL_set1_server_cert_type(ssl, types, sizeof types);
    };

    ctx_ptr client = client_ctx({}, false);
    SSL_CTX_dane_enable(client.get());
    outcome out = handshake(client.get(), server.get(), "localhost", nullptr, raw);
    CHECK(out.raw_key && out.completed && out.client_verify == X509_V_OK, "a raw public key its record matches was refused");

    x509_stack_ptr given = stack({reissue(p.leaf_key.get()).get()});
    ctx_ptr wary = client_ctx({}, false, given.get());
    SSL_CTX_dane_enable(wary.get());
    outcome refused = handshake(wary.get(), server.get(), "localhost", nullptr, raw);
    CHECK(refused.raw_key, "the server sent a certificate");
    EXPECT_REFUSED(refused, X509_V_ERR_CERT_REJECTED, "a distrusted key was accepted as a raw public key");

    // A key no record matches reaches the platform's turn without a certificate.
    pki other;
    auto unmatched = [&](SSL * ssl) {
        with_dane({{3, 1, 1, key_digest(other.leaf.get())}})(ssl);
        SSL_set1_server_cert_type(ssl, types, sizeof types);
    };
    for (bool platform : {false, true}) {
        ctx_ptr unknowing = client_ctx({}, platform);
        SSL_CTX_dane_enable(unknowing.get());
        outcome out = handshake(unknowing.get(), server.get(), "localhost", nullptr, unmatched);
        CHECK(out.raw_key, "the server sent a certificate");
        EXPECT_REFUSED(out, X509_V_ERR_DANE_NO_MATCH, "a raw public key no record matches was accepted");
    }
}
#endif

// A DANE record can name the key that signs the chain's last certificate, without a certificate for it.
TEST(keys_of_dane_records_are_held_to_distrust) {
    pki p;
    ctx_ptr server = server_ctx(p);
    auto records = with_dane({{2, 1, 0, key_der(p.root.get())}});
    x509_stack_ptr given = stack({reissue(p.root_key.get()).get()});

    for (bool platform : {false, true}) {
        ctx_ptr client = client_ctx({}, platform);
        SSL_CTX_dane_enable(client.get());
        outcome out = handshake(client.get(), server.get(), "localhost", nullptr, records);
        EXPECT_OK(out, "a chain signed by the record's key was refused");
        CHECK(out.verified == 1, "the root's certificate is on the chain (the case is not exercised)");

        ctx_ptr wary = client_ctx({}, platform, given.get());
        SSL_CTX_dane_enable(wary.get());
        EXPECT_REFUSED(handshake(wary.get(), server.get(), "localhost", nullptr, records), X509_V_ERR_CERT_REJECTED,
                       "a chain signed by a distrusted key from a record was accepted");

        // libssl tells the record's key only for a session whose recorded verdict is success.
        auto recorded_failure = [&](SSL * ssl) {
            records(ssl);
            SSL_set_verify_result(ssl, X509_V_ERR_UNSPECIFIED);
        };
        EXPECT_REFUSED(handshake(wary.get(), server.get(), "localhost", nullptr, recorded_failure), X509_V_ERR_CERT_REJECTED,
                       "a distrusted key from a record was missed after an earlier verdict");
    }
}

// Here the session's verify callback queues an error and lets the chain pass. A server shows it: on a
// client libssl clears the queue after the callback.
TEST(verifications_that_succeed_leave_no_error_queued) {
    pki p;
    ctx_ptr presenting = presenting_client(p.leaf.get(), p.leaf_key.get());
    ctx_ptr verifying = client_verifying_server(p, {p.root.get()}, false);
    SSL_CTX_set_verify(verifying.get(), SSL_VERIFY_PEER | SSL_VERIFY_FAIL_IF_NO_PEER_CERT, [](int ok, X509_STORE_CTX *) {
        ERR_raise(ERR_LIB_X509, X509_R_CERT_ALREADY_IN_HASH_TABLE);
        return ok;
    });
    outcome out = handshake(presenting.get(), verifying.get());
    CHECK(out.completed && out.server_verify == X509_V_OK, "a trusted client was refused");
    CHECK(out.queued == 0, "a verification that succeeded left an error queued");
}

// ---------------------------------------------------------------------------------------------------
// Refusals.

TEST(untrusted_servers_are_refused) {
    pki p;
    key_ptr key = ec_key();
    cert_ptr self = make_cert("localhost", key.get(), nullptr, nullptr, false);
    ctx_ptr self_signed = server_ctx(self.get(), key.get());
    ctx_ptr unknown_root = server_ctx(p);

    for (bool platform : {false, true}) {
        // With the platform, its refusal; without, OpenSSL's reason.
        bool asked = platform && has_platform;
        ctx_ptr client = client_ctx({}, platform);
        EXPECT_REFUSED(handshake(client.get(), self_signed.get()),
                       asked ? X509_V_ERR_CERT_UNTRUSTED : X509_V_ERR_DEPTH_ZERO_SELF_SIGNED_CERT,
                       "unexpected verdict for a self-signed server");
        EXPECT_REFUSED(handshake(client.get(), unknown_root.get()),
                       asked ? X509_V_ERR_CERT_UNTRUSTED : X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY,
                       "unexpected verdict for an unknown root");
    }
}

// A chain the store builds keeps OpenSSL's reason for refusing it, whatever the platform says.
TEST(store_reasons_survive_the_platform) {
    struct { leaf_opts opts; long code; } cases[] = {
        {{.not_before = -7200, .not_after = -3600}, X509_V_ERR_CERT_HAS_EXPIRED},
        {{.not_before = 3600, .not_after = 7200}, X509_V_ERR_CERT_NOT_YET_VALID},
        {{.eku = "clientAuth"}, X509_V_ERR_INVALID_PURPOSE},
    };
    for (auto const & c : cases) {
        pki p(false, c.opts);
        ctx_ptr server = server_ctx(p);
        for (bool platform : {false, true}) {
            ctx_ptr client = client_ctx({p.root.get()}, platform);
            EXPECT_REFUSED(handshake(client.get(), server.get()), c.code, "the store's reason was replaced");
        }
    }
}

#if defined(__APPLE__)
#if OPENSSL_VERSION_NUMBER < 0x40000000L  // OpenSSL 4 takes DNS names only, so no such name reaches the platform
// When the platform cannot judge the chain at all, OpenSSL's reason stands.
TEST(platform_failure_keeps_the_store_reason) {
    pki p;
    ctx_ptr server = server_ctx(p);
    ctx_ptr client = client_ctx({}, true);
    // Not UTF-8, so no policy of Apple's can name it.
    EXPECT_REFUSED(handshake(client.get(), server.get(), "\xff.example"), X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY,
                   "the store's reason was lost");
}
#endif

// The system parses fewer certificates than OpenSSL. One it cannot parse is left out, as OpenSSL leaves
// out a certificate it has no use for, and the rest is still judged.
TEST(certificates_the_platform_cannot_parse_are_left_out) {
    pki p;
    key_ptr key = ec_key();
    cert_ptr odd = reissue(key.get(), "Odd");
    BIGNUM * serial = BN_new();
    BN_set_bit(serial, 400);  // 51 bytes
    BN_to_ASN1_INTEGER(serial, X509_get_serialNumber(odd.get()));
    BN_free(serial);
    X509_sign(odd.get(), key.get(), EVP_sha256());

    cf_ptr<CFMutableArrayRef> certs(::CFArrayCreateMutable(nullptr, 0, &kCFTypeArrayCallBacks));
    CHECK(!append_sec_certificate(certs.get(), odd.get()), "the system parses the certificate (the case is not exercised)");

    ctx_ptr server = server_ctx(p.leaf.get(), p.leaf_key.get(), {odd.get()});
    ctx_ptr client = client_ctx({}, true);
    EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_UNTRUSTED,
                   "the platform did not judge a chain sent with a certificate it cannot parse");

    // Without its leaf the platform would judge the next certificate in its place.
    cert_ptr odd_leaf = make_cert("localhost", key.get(), p.root.get(), p.root_key.get(), false);
    serial = BN_new();
    BN_set_bit(serial, 400);
    BN_to_ASN1_INTEGER(serial, X509_get_serialNumber(odd_leaf.get()));
    BN_free(serial);
    X509_sign(odd_leaf.get(), p.root_key.get(), EVP_sha256());
    ctx_ptr odd_server = server_ctx(odd_leaf.get(), key.get(), {p.root.get()});
    EXPECT_OK(handshake(client_ctx({p.root.get()}, false).get(), odd_server.get()), "OpenSSL does not take the certificate");
    EXPECT_REFUSED(handshake(client.get(), odd_server.get()), X509_V_ERR_SELF_SIGNED_CERT_IN_CHAIN,
                   "the platform judged a chain without its leaf");
}

// The name Apple's policy checks for a peer expected as `hosts` and at `ip` ("" for none).
static std::string policy_name(std::initializer_list<char const *> hosts, char const * ip = nullptr) {
    std::unique_ptr<X509_VERIFY_PARAM, released_by<X509_VERIFY_PARAM_free>> param(X509_VERIFY_PARAM_new());
    for (char const * host : hosts) X509_VERIFY_PARAM_add1_host(param.get(), host, 0);
    if (ip != nullptr) X509_VERIFY_PARAM_set1_ip_asc(param.get(), ip);

    cf_ptr<SecPolicyRef> policy(copy_ssl_policy(param.get()));
    cf_ptr<CFDictionaryRef> properties(policy != nullptr ? SecPolicyCopyProperties(policy.get()) : nullptr);
    CFTypeRef name = properties != nullptr ? CFDictionaryGetValue(properties.get(), kSecPolicyName) : nullptr;
    char text[256] = "";
    if (name != nullptr) CFStringGetCString(static_cast<CFStringRef>(name), text, sizeof text, kCFStringEncodingUTF8);
    return text;
}

// Apple's policy takes one name, and OpenSSL gives back only the first of the addresses a peer is allowed:
// a policy naming that one would refuse a certificate for another. OpenSSL checks what the policy does not.
TEST(the_platform_policy_names_one_host_and_no_address) {
    std::string one = host_names_readable() ? "example.org" : "";
    CHECK(policy_name({"example.org"}) == one, "the policy does not name the peer's host");
    CHECK(policy_name({"example.org"}, "192.0.2.7") == one, "an address took the place of the peer's host");
    CHECK(policy_name({"example.org", "other.test"}).empty(), "the policy names one of several hosts");
    CHECK(policy_name({".example.org"}).empty(), "the policy names a suffix that stands for any subdomain");
    CHECK(policy_name({}, "192.0.2.7").empty(), "the policy names an address");
    CHECK(policy_name({}).empty(), "the policy names a peer that has no name");
}

// The system's evaluation of `leaf` (sent with `extra`) as a server expected as `host` (at an address if
// null), with `anchor` for its only root: the chain it builds, or its error for a chain the store refused
// as having no issuer.
struct evaluation { x509_stack_ptr chain; int error; };
static evaluation evaluate_anchored(X509 * leaf, X509 * anchor, char const * host,
                                    std::initializer_list<X509 *> extra = {}) {
    x509_stack_ptr candidates = stack({leaf});
    for (X509 * cert : extra) push_ref(candidates.get(), cert);
    std::unique_ptr<X509_VERIFY_PARAM, released_by<X509_VERIFY_PARAM_free>> param(X509_VERIFY_PARAM_new());
    if (host != nullptr) X509_VERIFY_PARAM_set1_host(param.get(), host, 0);
    else X509_VERIFY_PARAM_set1_ip_asc(param.get(), "127.0.0.1");
    cf_ptr<SecTrustRef> trust(copy_trust(candidates.get(), param.get()));
    cf_ptr<CFMutableArrayRef> anchors(::CFArrayCreateMutable(nullptr, 0, &kCFTypeArrayCallBacks));
    bool anchored = trust != nullptr && append_sec_certificate(anchors.get(), anchor) &&
                    ::SecTrustSetAnchorCertificates(trust.get(), anchors.get()) == errSecSuccess;
    CHECK(anchored, "could not prepare the evaluation");
    if (!anchored) return {nullptr, X509_V_OK};

    int error = X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY;
    x509_stack_ptr chain(evaluate(trust.get(), error, &error));
    Boolean fetches = true;
    CHECK(SecTrustGetNetworkFetchAllowed(trust.get(), &fetches) == errSecSuccess && !fetches,
          "the evaluation may fetch issuers from the network");
    return {std::move(chain), error};
}

TEST(the_systems_verdicts_are_read_back) {
    pki p;
    evaluation accepted = evaluate_anchored(p.leaf.get(), p.root.get(), "localhost");
    CHECK(sk_X509_num(accepted.chain.get()) == 2 && X509_cmp(sk_X509_value(accepted.chain.get(), 0), p.leaf.get()) == 0 &&
              X509_cmp(sk_X509_value(accepted.chain.get(), 1), p.root.get()) == 0,
          "the chain the system accepted is not the leaf and its root");

    // A chain to no anchor is untrusted whatever else is wrong with it.
    pki stranger, expired(false, {.not_before = -7200, .not_after = -3600});
    for (auto [leaf, host] : {std::pair{p.leaf.get(), "localhost"}, {p.leaf.get(), "example.org"}, {expired.leaf.get(), "localhost"}}) {
        evaluation unknown = evaluate_anchored(leaf, stranger.root.get(), host);
        CHECK(unknown.chain == nullptr && unknown.error == X509_V_ERR_CERT_UNTRUSTED, "a chain to no anchor was not untrusted");
    }

    // The use and the name come before the validity period, as in OpenSSL's own order. A refusal OpenSSL
    // has an error for is reported with it; the system's own rules for TLS servers (no more than 825 days)
    // have none.
    struct { leaf_opts opts; char const * host; int error; } cases[] = {
        {{.not_before = -7200, .not_after = -3600}, "localhost", X509_V_ERR_CERT_HAS_EXPIRED},
        {{.not_before = 3600, .not_after = 7200}, "localhost", X509_V_ERR_CERT_NOT_YET_VALID},
        {{.eku = "clientAuth"}, "localhost", X509_V_ERR_INVALID_PURPOSE},
        {{.eku = "clientAuth", .not_before = -7200, .not_after = -3600}, "localhost", X509_V_ERR_INVALID_PURPOSE},
        {{.not_after = 900L * 86400}, "localhost", X509_V_ERR_CERT_REJECTED},
        {{}, "example.org", X509_V_ERR_HOSTNAME_MISMATCH},
        {{.not_before = -7200, .not_after = -3600}, "example.org", X509_V_ERR_HOSTNAME_MISMATCH},
    };
    for (auto const & c : cases) {
        // Where the name cannot be read the policy is given none.
        if (!host_names_readable() && c.error == X509_V_ERR_HOSTNAME_MISMATCH) continue;
        pki q(false, c.opts);
        evaluation refused = evaluate_anchored(q.leaf.get(), q.root.get(), c.host);
        if (refused.chain != nullptr || refused.error != c.error) {
            std::printf("  expected as %s: got %d (%s), expected %d\n", c.host, refused.error,
                        refused.chain != nullptr ? "accepted" : "refused", c.error);
        }
        CHECK(refused.chain == nullptr && refused.error == c.error, "the system's refusal was not told apart");
    }

    // The certificate outside its validity period may be one the peer did not send.
    key_ptr late_key = ec_key();
    cert_ptr late_root = make_cert("Late Root", late_key.get(), nullptr, nullptr, true, {.not_before = 3600, .not_after = 7200});
    cert_ptr under_late = make_cert("localhost", p.leaf_key.get(), late_root.get(), late_key.get(), false);
    evaluation early = evaluate_anchored(under_late.get(), late_root.get(), "localhost");
    CHECK(early.chain == nullptr && early.error == X509_V_ERR_CERT_NOT_YET_VALID, "an anchor not valid yet was not told apart");

    // A peer without a name the policy can take is still judged as a TLS server.
    pki addressed(false, {.san = "IP:127.0.0.1"}), client_only(false, {.san = "IP:127.0.0.1", .eku = "clientAuth"});
    CHECK(sk_X509_num(evaluate_anchored(addressed.leaf.get(), addressed.root.get(), nullptr).chain.get()) == 2,
          "a server certificate was refused for a nameless peer");
    evaluation wrong_use = evaluate_anchored(client_only.leaf.get(), client_only.root.get(), nullptr);
    CHECK(wrong_use.chain == nullptr && wrong_use.error == X509_V_ERR_INVALID_PURPOSE,
          "a client certificate passed for a nameless server");

    pki shorter(false, {.not_after = 800L * 86400});
    CHECK(evaluate_anchored(shorter.leaf.get(), shorter.root.get(), "localhost").chain != nullptr,
          "a certificate valid for less than 825 days was refused");

    // The system also refuses some faults ahead of the chain's trust: a chain that reaches its root is
    // rejected for them, and one that does not is untrusted.
    for (fault const & f : faults()) {
        faulty_chain faulty = make_faulty(f);
        evaluation refused = evaluate_anchored(faulty.leaf.get(), faulty.root.get(), "localhost", {faulty.inter.get()});
        if (refused.chain != nullptr || refused.error != X509_V_ERR_CERT_REJECTED) {
            std::printf("  %s: got %d (%s)\n", f.what, refused.error, refused.chain != nullptr ? "accepted" : "refused");
        }
        CHECK(refused.chain == nullptr && refused.error == X509_V_ERR_CERT_REJECTED, "a faulty chain to its root was not rejected");
        evaluation unknown = evaluate_anchored(faulty.leaf.get(), stranger.root.get(), "localhost", {faulty.inter.get()});
        if (unknown.chain != nullptr || unknown.error != X509_V_ERR_CERT_UNTRUSTED) {
            std::printf("  %s, to no anchor: got %d\n", f.what, unknown.error);
        }
        CHECK(unknown.chain == nullptr && unknown.error == X509_V_ERR_CERT_UNTRUSTED, "a faulty chain to no anchor was not untrusted");
    }
}

static size_t bytes_in_use() {
    malloc_statistics_t stats;
    malloc_zone_statistics(nullptr, &stats);
    return stats.size_in_use;
}

// The system autoreleases what it reports a refusal with.
TEST(the_systems_refusals_keep_no_memory) {
    pki p;
    x509_stack_ptr candidates = stack({p.leaf.get()});
    std::unique_ptr<X509_STORE_CTX, released_by<X509_STORE_CTX_free>> ctx(X509_STORE_CTX_new());
    X509_STORE_CTX_init(ctx.get(), nullptr, p.leaf.get(), nullptr);
    X509_VERIFY_PARAM_set1_host(X509_STORE_CTX_get0_param(ctx.get()), "localhost", 0);
    auto refuse = [&](int times) {
        for (int i = 0; i < times; i++) {
            int error = X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY;
            x509_stack_ptr chain(lean::platform_chain(ctx.get(), candidates.get(), error, &error));
            CHECK(chain == nullptr && error == X509_V_ERR_CERT_UNTRUSTED, "a chain to no anchor was not untrusted");
        }
    };
    refuse(100);
    size_t before = bytes_in_use();
    refuse(400);
    bool kept = bytes_in_use() >= before + 100 * 1024;
#if __has_feature(address_sanitizer)
    kept = false;  // the sanitizer keeps freed memory back
#endif
    CHECK(!kept, "refusals keep memory");
}

TEST(host_names_are_read_where_openssl_terminates_them) {
    for (unsigned long version : {0x30000000UL, 0x30600020UL, 0x40000040UL, 0x40000050UL, 0x40100010UL, 0x40200000UL, 0x50000000UL}) {
        CHECK(host_names_readable(version), "names are not read from an OpenSSL that terminates them");
    }
    for (unsigned long version : {0x40000000UL, 0x40000030UL, 0x40100000UL}) {
        CHECK(!host_names_readable(version), "names are read from an OpenSSL that does not terminate them");
    }
}
#endif

#if defined(LEAN_WINDOWS)
// A chain engine that trusts `anchor` and no other root, as the user's own trusts the system's.
struct anchored_engine {
    HCERTSTORE roots = CertOpenStore(CERT_STORE_PROV_MEMORY, 0, 0, CERT_STORE_CREATE_NEW_FLAG, nullptr);
    HCERTCHAINENGINE engine = nullptr;

    explicit anchored_engine(X509 * anchor) {
        std::vector<unsigned char> bytes = der(anchor);
        CERT_CHAIN_ENGINE_CONFIG config = {};
        config.cbSize = sizeof(config);
        config.hExclusiveRoot = roots;
        bool made = roots != nullptr &&
                    CertAddEncodedCertificateToStore(roots, X509_ASN_ENCODING, bytes.data(), (DWORD)bytes.size(),
                                                     CERT_STORE_ADD_ALWAYS, nullptr) &&
                    CertCreateCertificateChainEngine(&config, &engine);
        CHECK(made, "could not make a chain engine");
    }
    ~anchored_engine() {
        if (engine != nullptr) CertFreeCertificateChainEngine(engine);
        if (roots != nullptr) CertCloseStore(roots, 0);
    }
};

// The system's evaluation of the certificates a server `sent`, with `anchor` for its only root: the chain
// it builds, or its error for a chain the store refused as having no issuer.
struct evaluation { x509_stack_ptr chain; int error; };
static evaluation evaluate_anchored(std::initializer_list<X509 *> sent, X509 * anchor) {
    anchored_engine trusting(anchor);
    int error = X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY;
    x509_stack_ptr chain(chain_from(trusting.engine, stack(sent).get(), error, &error));
    return {std::move(chain), error};
}

static HCERTCHAINENGINE g_engine = nullptr;
static STACK_OF(X509) * engine_platform(X509_STORE_CTX *, STACK_OF(X509) * candidates, int store_error, int * error) {
    return chain_from(g_engine, candidates, store_error, error);
}

// No certificate made here reaches a root the system trusts, so its own engine accepts none of them. An
// engine given a test root for its only anchor takes the same path, and accepts.
TEST(the_systems_verdicts_are_read_back) {
    pki p(true);
    evaluation accepted = evaluate_anchored({p.leaf.get(), p.inter.get()}, p.root.get());
    if (accepted.chain == nullptr) std::printf("  refused with %d\n", accepted.error);
    CHECK(sk_X509_num(accepted.chain.get()) == 3 && X509_cmp(sk_X509_value(accepted.chain.get(), 0), p.leaf.get()) == 0 &&
              X509_cmp(sk_X509_value(accepted.chain.get(), 1), p.inter.get()) == 0 &&
              X509_cmp(sk_X509_value(accepted.chain.get(), 2), p.root.get()) == 0,
          "the chain the system accepted is not the leaf, its issuer and their root");

    key_ptr stranger_key = ec_key();
    cert_ptr stranger = make_cert("Stranger Root", stranger_key.get(), nullptr, nullptr, true);
    evaluation unknown = evaluate_anchored({p.leaf.get(), p.inter.get()}, stranger.get());
    CHECK(unknown.chain == nullptr && unknown.error == X509_V_ERR_CERT_UNTRUSTED, "a chain to no anchor was not untrusted");

    struct { leaf_opts opts; int error; } cases[] = {
        {{.not_before = -7200, .not_after = -3600}, X509_V_ERR_CERT_HAS_EXPIRED},
        {{.not_before = 3600, .not_after = 7200}, X509_V_ERR_CERT_NOT_YET_VALID},
        {{.eku = "clientAuth"}, X509_V_ERR_INVALID_PURPOSE},
    };
    for (auto const & c : cases) {
        pki q(false, c.opts);
        evaluation refused = evaluate_anchored({q.leaf.get()}, q.root.get());
        if (refused.chain != nullptr || refused.error != c.error) {
            std::printf("  got %d (%s), expected %d\n", refused.error, refused.chain != nullptr ? "accepted" : "refused", c.error);
        }
        CHECK(refused.chain == nullptr && refused.error == c.error, "the system's refusal was not told apart");
    }

    // A chain that reaches its root and is refused for a fault of a certificate is rejected, or, for a key
    // usage, refused for a use the certificate does not allow. The system may accept a fault OpenSSL
    // refuses, which the OpenSSL pass along its chain then reports.
    for (fault const & f : faults()) {
        faulty_chain faulty = make_faulty(f);
        evaluation refused = evaluate_anchored({faulty.leaf.get(), faulty.inter.get()}, faulty.root.get());
        bool told = refused.error == X509_V_ERR_CERT_REJECTED ||
                    (refused.error == X509_V_ERR_INVALID_PURPOSE && f.inter.usage != nullptr);
        if (refused.chain == nullptr && !told) std::printf("  %s: got %d\n", f.what, refused.error);
        CHECK(refused.chain != nullptr || told, "a faulty chain to its root was not rejected");
        evaluation unknown = evaluate_anchored({faulty.leaf.get(), faulty.inter.get()}, stranger.get());
        CHECK(unknown.chain == nullptr && unknown.error == X509_V_ERR_CERT_UNTRUSTED, "a faulty chain to no anchor was not untrusted");
    }

    // A handshake whose chain the system accepts: OpenSSL verifies the peer again along it, name included.
    anchored_engine trusting(p.root.get());
    g_engine = trusting.engine;
    g_platform = engine_platform;
    ctx_ptr client = client_ctx({}, true), server = server_ctx(p);
    outcome out = handshake(client.get(), server.get());
    EXPECT_OK(out, "a server the system accepts was refused");
    CHECK(out.verified == 3 && out.peername == "localhost", "the system's chain was not verified again");
    EXPECT_REFUSED(handshake(client.get(), server.get(), "example.org"), X509_V_ERR_HOSTNAME_MISMATCH,
                   "a server the system accepts passed under another name");
    g_platform = lean::platform_chain;
    g_engine = nullptr;
}
#endif

TEST(names_are_checked_by_openssl) {
    pki p;
    cert_ptr ip_leaf = make_cert("127.0.0.1", p.leaf_key.get(), p.root.get(), p.root_key.get(), false,
                                 {.san = "IP:127.0.0.1"});
    ctx_ptr named = server_ctx(p);
    ctx_ptr addressed = server_ctx(ip_leaf.get(), p.leaf_key.get());
    // The store builds these chains, so its name error stands and the platform is not asked.
    ctx_ptr client = client_ctx({p.root.get()}, true);
#if defined(__APPLE__) || defined(LEAN_WINDOWS)
    platform_answers accepting({p.root.get()}, true);
#endif

    EXPECT_REFUSED(handshake(client.get(), named.get(), "example.org"), X509_V_ERR_HOSTNAME_MISMATCH,
                   "a certificate for another name was accepted");
    EXPECT_OK(handshake(client.get(), addressed.get(), nullptr, "127.0.0.1"), "a certificate for the peer's IP was refused");
    EXPECT_REFUSED(handshake(client.get(), named.get(), nullptr, "127.0.0.1"), X509_V_ERR_IP_ADDRESS_MISMATCH,
                   "a certificate without the peer's IP was accepted");
#if defined(__APPLE__) || defined(LEAN_WINDOWS)
    CHECK(g_asked == 0, "the platform was asked about a chain the store built");
#endif
}

TEST(platform_does_not_judge_clients) {
    pki p;
    key_ptr key = ec_key();
    cert_ptr stranger = make_cert("stranger", key.get(), nullptr, nullptr, false);
    ctx_ptr server = client_verifying_server(p, {p.root.get()}, true);
    ctx_ptr client = presenting_client(stranger.get(), key.get());
    outcome out = handshake(client.get(), server.get());
    // OpenSSL's own error on every platform: the platform was not asked.
    CHECK(!out.completed && out.server_verify == X509_V_ERR_DEPTH_ZERO_SELF_SIGNED_CERT,
          "an unknown client did not get the store's error");
}

TEST(non_verifying_session_completes) {
    key_ptr key = ec_key();
    cert_ptr self = make_cert("localhost", key.get(), nullptr, nullptr, false);
    ctx_ptr server = server_ctx(self.get(), key.get());
    ctx_ptr client = client_ctx({}, true, nullptr, SSL_VERIFY_NONE);
    outcome out = handshake(client.get(), server.get());
    // OpenSSL's reason: the platform is not asked about a verdict the session ignores.
    CHECK(out.completed && out.client_verify == X509_V_ERR_DEPTH_ZERO_SELF_SIGNED_CERT,
          "a non-verifying session failed or did not record the store's reason");
}

// Lean's contexts let any certificate in the store end a chain.
TEST(partial_chains_end_at_the_store) {
    pki p(true);
    ctx_ptr server = server_ctx(p);
    cert_ptr old_root = reissue(p.root_key.get());
    x509_stack_ptr root_distrusted = stack({old_root.get()});
    x509_stack_ptr inter_distrusted = stack({p.inter.get()});

    for (bool platform : {false, true}) {
        // The chain ends at the intermediate, so the root's key is not on it.
        ctx_ptr client = client_ctx({p.inter.get()}, platform, root_distrusted.get());
        X509_VERIFY_PARAM_set_flags(SSL_CTX_get0_param(client.get()), X509_V_FLAG_PARTIAL_CHAIN);
        EXPECT_OK(handshake(client.get(), server.get()), "a chain ending at a trusted intermediate was refused");

        ctx_ptr wary = client_ctx({p.inter.get()}, platform, inter_distrusted.get());
        X509_VERIFY_PARAM_set_flags(SSL_CTX_get0_param(wary.get()), X509_V_FLAG_PARTIAL_CHAIN);
        EXPECT_REFUSED(handshake(wary.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                       "a chain ending at a distrusted intermediate was accepted");
    }
}

// ---------------------------------------------------------------------------------------------------
// Chains the platform accepts.

#if defined(__APPLE__) || defined(LEAN_WINDOWS)

TEST(platform_chains_are_verified_again) {
    pki p;
    ctx_ptr server = server_ctx(p);

    ctx_ptr client = client_ctx({}, true);
    plant_verdict(client.get(), {p.leaf.get()}, {p.leaf.get(), p.root.get()}, {"localhost"});
    outcome out = handshake(client.get(), server.get());
    EXPECT_OK(out, "a chain the platform accepted was refused");
    CHECK(out.peername == "localhost", "the matched name was not recorded");
    CHECK(out.verified == 2, "the verified chain is not the platform's");

    // The verdict is for the name the platform checked.
    plant_verdict(client.get(), {p.leaf.get()}, {p.leaf.get(), p.root.get()}, {"example.org"});
    EXPECT_REFUSED(handshake(client.get(), server.get(), "example.org"), X509_V_ERR_HOSTNAME_MISMATCH,
                   "OpenSSL did not check the name along the platform's chain");

    // An anchor the platform trusts below the root.
    pki q(true);
    ctx_ptr inter_server = server_ctx(q);
    ctx_ptr inter_client = client_ctx({}, true);
    plant_verdict(inter_client.get(), {q.leaf.get(), q.inter.get()}, {q.leaf.get(), q.inter.get()}, {"localhost"});
    outcome partial = handshake(inter_client.get(), inter_server.get());
    EXPECT_OK(partial, "a chain ending at an intermediate the platform trusts was refused");
    CHECK(partial.verified == 2, "the verified chain does not end at the platform's anchor");
}

TEST(platform_chains_are_checked_for_validity_purpose_and_strength) {
    struct { leaf_opts opts; bool rsa; long code; } cases[] = {
        {{.not_before = -7200, .not_after = -3600}, false, X509_V_ERR_CERT_HAS_EXPIRED},
        {{.eku = "clientAuth"}, false, X509_V_ERR_INVALID_PURPOSE},
        {{}, true, X509_V_ERR_EE_KEY_TOO_SMALL},
    };
    for (auto const & c : cases) {
        pki p(false, c.opts, c.rsa ? key_ptr(EVP_RSA_gen(2048)) : nullptr);
        ctx_ptr server = server_ctx(p);
        ctx_ptr client = client_ctx({}, true);
        if (c.rsa) SSL_CTX_set_security_level(client.get(), 3);  // 128 bits; RSA-2048 has 112
        plant_verdict(client.get(), {p.leaf.get()}, {p.leaf.get(), p.root.get()}, {"localhost"});
        EXPECT_REFUSED(handshake(client.get(), server.get()), c.code, "OpenSSL's check of the platform's chain was skipped");
    }
}

// The caller's verification settings bind the platform's chain as they bind the store's.
TEST(verification_settings_apply_to_the_platform_chain) {
    pki p(true);
    cert_ptr wild = make_cert("wildcard", p.leaf_key.get(), p.inter.get(), p.inter_key.get(), false,
                              {.san = "*.example.org"});
    ctx_ptr server = server_ctx(p);
    ctx_ptr wild_server = server_ctx(wild.get(), p.leaf_key.get(), {p.inter.get()});

    for (bool through_platform : {false, true}) {
        auto client_for = [&](X509 * leaf, char const * host) {
            ctx_ptr ctx = client_reaching(p.root.get(), through_platform);
            if (through_platform) plant_verdict(ctx.get(), {leaf, p.inter.get()}, {leaf, p.inter.get(), p.root.get()}, {host});
            return ctx;
        };

        ctx_ptr shallow = client_for(p.leaf.get(), "localhost");
        SSL_CTX_set_verify_depth(shallow.get(), 0);
        EXPECT_REFUSED(handshake(shallow.get(), server.get()), X509_V_ERR_CERT_CHAIN_TOO_LONG, "the depth limit was ignored");

        ctx_ptr wildcards = client_for(wild.get(), "a.example.org");
        EXPECT_OK(handshake(wildcards.get(), wild_server.get(), "a.example.org"), "a wildcard name was refused");
        ctx_ptr no_wildcards = client_for(wild.get(), "a.example.org");
        X509_VERIFY_PARAM_set_hostflags(SSL_CTX_get0_param(no_wildcards.get()), X509_CHECK_FLAG_NO_WILDCARDS);
        EXPECT_REFUSED(handshake(no_wildcards.get(), wild_server.get(), "a.example.org"), X509_V_ERR_HOSTNAME_MISMATCH,
                       "a wildcard matched though the caller forbade wildcards");
    }
}

// A peer allowed several names: the verdict is kept for exactly those names, and OpenSSL records the one
// that matched.
TEST(platform_verdicts_for_several_names) {
    pki p;
    ctx_ptr server = server_ctx(p);
    ctx_ptr client = client_ctx({}, true);
    X509_VERIFY_PARAM * param = SSL_CTX_get0_param(client.get());
    X509_VERIFY_PARAM_set1_host(param, "other.test", 0);
    X509_VERIFY_PARAM_add1_host(param, "localhost", 0);
    plant_verdict(client.get(), {p.leaf.get()}, {p.leaf.get(), p.root.get()}, {"other.test", "localhost"});

    outcome out = handshake(client.get(), server.get(), nullptr);
    EXPECT_OK(out, "a verdict for several names was not used");
    CHECK(out.peername == "localhost", "the matching name was not recorded");
    if (host_names_readable()) {
        EXPECT_REFUSED(handshake(client.get(), server.get(), "localhost"), X509_V_ERR_CERT_UNTRUSTED,
                       "a verdict for several names was reused for one");
        EXPECT_REFUSED(handshake(client.get(), server.get(), "other.test"), X509_V_ERR_CERT_UNTRUSTED,
                       "a verdict for several names was reused for the first");
    }
}

TEST(platform_chains_through_distrusted_keys_are_refused) {
    pki p;
    ctx_ptr server = server_ctx(p);
    cert_ptr old_root = reissue(p.root_key.get());

    x509_stack_ptr given = stack({old_root.get()});
    ctx_ptr wary = client_ctx({}, true, given.get());
    plant_verdict(wary.get(), {p.leaf.get()}, {p.leaf.get(), p.root.get()}, {"localhost"});
    EXPECT_REFUSED(handshake(wary.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                   "the platform's chain through a distrusted key was accepted");

    cert_ptr rejected = rejected_copy(old_root.get(), NID_server_auth);
    ctx_ptr rejecting = client_ctx({rejected.get()}, true);
    plant_verdict(rejecting.get(), {p.leaf.get()}, {p.leaf.get(), p.root.get()}, {"localhost"});
    EXPECT_REFUSED(handshake(rejecting.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                   "the platform's chain through a key the store rejects was accepted");
}

// The platform may trust a certificate for one name only (pinning, per-host Keychain settings), so a
// verdict is not reused for another name the certificate covers. It is given no address, so a verdict
// for a peer expected at one holds for any, and OpenSSL checks the address.
TEST(platform_verdicts_are_kept_per_name_and_for_five_minutes) {
    pki p;
    cert_ptr leaf = make_cert("localhost", p.leaf_key.get(), p.root.get(), p.root_key.get(), false,
                              {.san = "DNS:localhost,DNS:other.test,IP:127.0.0.1,IP:127.0.0.2"});
    ctx_ptr server = server_ctx(leaf.get(), p.leaf_key.get());

    ctx_ptr by_name = client_ctx({}, true);
    plant_verdict(by_name.get(), {leaf.get()}, {leaf.get(), p.root.get()}, {"localhost"});
    EXPECT_OK(handshake(by_name.get(), server.get()), "a fresh verdict was not reused");
    if (host_names_readable()) {
        EXPECT_REFUSED(handshake(by_name.get(), server.get(), "other.test"), X509_V_ERR_CERT_UNTRUSTED,
                       "a verdict for one name was reused for another");
        EXPECT_REFUSED(handshake(by_name.get(), server.get(), nullptr, "127.0.0.1"), X509_V_ERR_CERT_UNTRUSTED,
                       "a verdict for a name was reused for an address");
    } else {
        // The platform was given no name, so its verdict holds for any; OpenSSL checks this one.
        EXPECT_OK(handshake(by_name.get(), server.get(), "other.test"), "a name-less verdict was not reused");
        EXPECT_OK(handshake(by_name.get(), server.get(), nullptr, "127.0.0.1"), "a name-less verdict was not reused");
    }

    ctx_ptr by_ip = client_ctx({}, true);
    plant_verdict(by_ip.get(), {leaf.get()}, {leaf.get(), p.root.get()}, {});
    EXPECT_OK(handshake(by_ip.get(), server.get(), nullptr, "127.0.0.1"), "a verdict for an address was not reused");
    EXPECT_OK(handshake(by_ip.get(), server.get(), nullptr, "127.0.0.2"),
              "a verdict was not reused for another address the certificate covers");
    EXPECT_REFUSED(handshake(by_ip.get(), server.get(), nullptr, "127.0.0.3"), X509_V_ERR_IP_ADDRESS_MISMATCH,
                   "an address the certificate does not cover was accepted");
    if (host_names_readable()) {
        EXPECT_REFUSED(handshake(by_ip.get(), server.get()), X509_V_ERR_CERT_UNTRUSTED,
                       "a verdict for an address was reused for a name");
    }

    ctx_ptr aged = client_ctx({}, true);
    plant_verdict(aged.get(), {leaf.get()}, {leaf.get(), p.root.get()}, {"localhost"},
                  std::chrono::minutes(5) - std::chrono::seconds(10));
    EXPECT_OK(handshake(aged.get(), server.get()), "a verdict younger than five minutes was not reused");
    ctx_ptr stale = client_ctx({}, true);
    plant_verdict(stale.get(), {leaf.get()}, {leaf.get(), p.root.get()}, {"localhost"},
                  std::chrono::minutes(5) + std::chrono::seconds(10));
    EXPECT_REFUSED(handshake(stale.get(), server.get()), X509_V_ERR_CERT_UNTRUSTED, "a stale verdict was reused");

    // Another context does not see this one's verdicts.
    ctx_ptr other = client_ctx({}, true);
    EXPECT_REFUSED(handshake(other.get(), server.get()), X509_V_ERR_CERT_UNTRUSTED, "verdicts leaked across contexts");
}

// The certificates offered to the platform: the peer's, then the store's from its partial chain, but none
// the store rejects, which the platform's path building would otherwise use.
TEST(rejected_store_certificates_are_not_offered_to_the_platform) {
    pki p(true);
    cert_ptr root_rejected = rejected_copy(p.root.get(), NID_server_auth);
    std::unique_ptr<X509_STORE, released_by<X509_STORE_free>> store(X509_STORE_new());
    X509_STORE_add_cert(store.get(), p.inter.get());
    X509_STORE_add_cert(store.get(), root_rejected.get());

    std::unique_ptr<X509_STORE_CTX, released_by<X509_STORE_CTX_free>> ctx(X509_STORE_CTX_new());
    x509_stack_ptr sent = stack({p.leaf.get()});
    X509_STORE_CTX_init(ctx.get(), store.get(), p.leaf.get(), sent.get());
    X509_STORE_CTX_set_default(ctx.get(), "ssl_server");
    CHECK(X509_verify_cert(ctx.get()) <= 0, "the store established a chain through a rejected root");

    x509_stack_ptr candidates(candidate_certificates(ctx.get()));
    CHECK(sk_X509_num(candidates.get()) == 2 && X509_cmp(sk_X509_value(candidates.get(), 0), p.leaf.get()) == 0 &&
              X509_cmp(sk_X509_value(candidates.get(), 1), p.inter.get()) == 0,
          "the candidates are not the leaf and the store's intermediate");
}

// The second pass has the store's revocation lists, and none of its certificates for a trusted one.
TEST(the_store_lends_the_platform_chain_its_revocation_lists_only) {
    pki p(true);
    ctx_ptr server = server_ctx(p);
    platform_answers accepting({p.leaf.get(), p.inter.get(), p.root.get()});
    auto inter_crl = make_crl(p.inter.get(), p.inter_key.get(), nullptr);
    auto inter_crl_revoking = make_crl(p.inter.get(), p.inter_key.get(), p.leaf.get());

    for (bool through_platform : {false, true}) {
        for (bool revoked : {false, true}) {
            ctx_ptr client = client_reaching(p.root.get(), through_platform);
            X509_STORE_add_crl(SSL_CTX_get_cert_store(client.get()), (revoked ? inter_crl_revoking : inter_crl).get());
            X509_VERIFY_PARAM_set_flags(SSL_CTX_get0_param(client.get()), X509_V_FLAG_CRL_CHECK);
            outcome out = handshake(client.get(), server.get());
            if (revoked) EXPECT_REFUSED(out, X509_V_ERR_CERT_REVOKED, "a certificate the store's list revokes was accepted");
            else EXPECT_OK(out, "a certificate the store's list clears was refused");
        }
    }

    // The store's intermediate would end the chain under the second pass's partial-chain flag.
    ctx_ptr client = client_ctx({p.inter.get()}, true);
    outcome out = handshake(client.get(), server.get());
    EXPECT_OK(out, "a chain the platform accepted was refused");
    CHECK(out.verified == 3, "the verified chain ends at a store certificate, not at the platform's anchor");
}

#if OPENSSL_VERSION_NUMBER >= 0x30600000L && !defined(OPENSSL_NO_OCSP)  // the first to check stapled responses
// A response of `issuer` saying that `cert` is good, or revoked.
static std::vector<unsigned char> ocsp_response(X509 * cert, X509 * issuer, EVP_PKEY * issuer_key, bool revoked) {
    OCSP_CERTID * id = OCSP_cert_to_id(EVP_sha1(), cert, issuer);
    OCSP_BASICRESP * basic = OCSP_BASICRESP_new();
    ASN1_TIME * since = X509_gmtime_adj(nullptr, -600), * next = X509_gmtime_adj(nullptr, 3600);
    OCSP_basic_add1_status(basic, id, revoked ? V_OCSP_CERTSTATUS_REVOKED : V_OCSP_CERTSTATUS_GOOD,
                           OCSP_REVOKED_STATUS_KEYCOMPROMISE, revoked ? since : nullptr, since, next);
    OCSP_basic_sign(basic, issuer, issuer_key, EVP_sha256(), nullptr, 0);
    OCSP_RESPONSE * response = OCSP_response_create(OCSP_RESPONSE_STATUS_SUCCESSFUL, basic);
    unsigned char * bytes = nullptr;
    int n = i2d_OCSP_RESPONSE(response, &bytes);
    std::vector<unsigned char> out(bytes, bytes + n);
    OPENSSL_free(bytes);
    OCSP_RESPONSE_free(response);
    OCSP_BASICRESP_free(basic);
    OCSP_CERTID_free(id);
    ASN1_TIME_free(since);
    ASN1_TIME_free(next);
    return out;
}

// Staples the response `arg` points to.
static int staple(SSL * ssl, void * arg) {
    auto const & response = *static_cast<std::vector<unsigned char> const *>(arg);
    unsigned char * copy = static_cast<unsigned char *>(OPENSSL_memdup(response.data(), response.size()));
    SSL_set_tlsext_status_ocsp_resp(ssl, copy, static_cast<long>(response.size()));
    return SSL_TLSEXT_ERR_OK;
}

// OpenSSL cannot verify a stapled response along the system's chain, and would go on to the store's
// revocation lists, which here clear the certificate the response revokes.
TEST(sessions_checking_stapled_responses_keep_the_stores_verdict) {
    pki p;
    std::vector<unsigned char> good = ocsp_response(p.leaf.get(), p.root.get(), p.root_key.get(), false);
    std::vector<unsigned char> revoked = ocsp_response(p.leaf.get(), p.root.get(), p.root_key.get(), true);
    auto crl = make_crl(p.root.get(), p.root_key.get(), nullptr);
    platform_answers accepting({p.leaf.get(), p.root.get()});

    auto verdict = [&](std::vector<unsigned char> & response, bool store_root, unsigned long flags, bool alone = false) {
        ctx_ptr server = server_ctx(p);
        SSL_CTX_set_tlsext_status_cb(server.get(), staple);
        SSL_CTX_set_tlsext_status_arg(server.get(), &response);
        ctx_ptr client = alone ? bare_client({p.root.get()}) : store_root ? client_ctx({p.root.get()}, true) : client_ctx({}, true);
        X509_STORE_add_crl(SSL_CTX_get_cert_store(client.get()), crl.get());
        X509_VERIFY_PARAM_set_flags(SSL_CTX_get0_param(client.get()), flags);
        return handshake(client.get(), server.get(), "localhost", nullptr,
                         [](SSL * ssl) { SSL_set_tlsext_status_type(ssl, TLSEXT_STATUSTYPE_ocsp); });
    };

    for (unsigned long flags : {X509_V_FLAG_OCSP_RESP_CHECK, X509_V_FLAG_OCSP_RESP_CHECK | X509_V_FLAG_CRL_CHECK}) {
        EXPECT_OK(verdict(good, true, flags), "a store chain whose stapled response is good was refused");
        outcome refused = verdict(revoked, true, flags), expected = verdict(revoked, true, flags, true);
        CHECK(!expected.completed && expected.client_verify != X509_V_OK, "OpenSSL alone accepted a revoking response");
        EXPECT_REFUSED(refused, expected.client_verify, "a store chain whose stapled response revokes it was not refused as OpenSSL refuses it");
        for (std::vector<unsigned char> * response : {&good, &revoked}) {
            EXPECT_REFUSED(verdict(*response, false, flags), X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY,
                           "a session checking stapled responses was deferred to the platform");
        }
    }
    CHECK(g_asked == 0, "the platform was asked by a session checking stapled responses");

    // The same session without the check is deferred.
    EXPECT_OK(verdict(revoked, false, X509_V_FLAG_CRL_CHECK), "a chain the platform accepted was refused");
}
#endif

// A chain the store built and refused for its name, a client's chain and a non-verifying session's are
// never shown to the platform, nor is the peer of a session that accepts connections.
TEST(the_platform_is_asked_about_verified_servers_only) {
    pki p;
    ctx_ptr named = server_ctx(p);
    platform_answers accepting({p.leaf.get(), p.root.get()});

    ctx_ptr client = client_ctx({p.root.get()}, true);
    EXPECT_REFUSED(handshake(client.get(), named.get(), "example.org"), X509_V_ERR_HOSTNAME_MISMATCH, "wrong verdict for another name");
    EXPECT_REFUSED(handshake(client.get(), named.get(), nullptr, "127.0.0.1"), X509_V_ERR_IP_ADDRESS_MISMATCH,
                   "wrong verdict for an address");
    CHECK(g_asked == 0, "the platform was asked about a chain the store refused for its name");

    ctx_ptr presenting = presenting_client(p.leaf.get(), p.leaf_key.get());
    ctx_ptr verifying = client_verifying_server(p, {}, true);
    outcome out = handshake(presenting.get(), verifying.get());
    CHECK(!out.completed && out.server_verify == X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY, "an unknown client did not get the store's error");
    CHECK(g_asked == 0, "the platform was asked about a client");

    // The verifier was told its peers are servers.
    ctx_ptr mistaken = server_ctx(p);
    SSL_CTX_set_verify(mistaken.get(), SSL_VERIFY_PEER | SSL_VERIFY_FAIL_IF_NO_PEER_CERT, nullptr);
    CHECK(install_chain_verifier(mistaken.get(), SSL_CTX_get_cert_store(mistaken.get()), X509_TRUST_SSL_SERVER, true, nullptr),
          "install failed");
    outcome wrong_role = handshake(presenting.get(), mistaken.get());
    CHECK(!wrong_role.completed && wrong_role.server_verify == X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY,
          "a client was accepted by a verifier for servers");
    CHECK(g_asked == 0, "the platform was asked about the peer of a session that accepts connections");

    // And the verifier of a session that connects, that its peers are clients.
    ctx_ptr for_clients = bare_client({});
    CHECK(install_chain_verifier(for_clients.get(), SSL_CTX_get_cert_store(for_clients.get()), X509_TRUST_SSL_CLIENT, true, nullptr),
          "install failed");
    EXPECT_REFUSED(handshake(for_clients.get(), named.get()), X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY,
                   "a verifier for clients deferred to the platform");
    CHECK(g_asked == 0, "the platform was asked by a verifier for clients");

    ctx_ptr lax = client_ctx({}, true, nullptr, SSL_VERIFY_NONE);
    outcome ignored = handshake(lax.get(), named.get());
    CHECK(ignored.completed && ignored.client_verify == X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY,
          "a non-verifying session lost the store's reason");
    CHECK(g_asked == 0, "the platform was asked about a verdict the session ignores");

    // libssl holds a client to the verdict under any mode but none.
    ctx_ptr odd_mode = client_ctx({}, true, nullptr, SSL_VERIFY_FAIL_IF_NO_PEER_CERT);
    EXPECT_OK(handshake(odd_mode.get(), named.get()), "a verifying client's chain was not shown to the platform");
    EXPECT_REFUSED(handshake(odd_mode.get(), named.get(), "example.org"), X509_V_ERR_HOSTNAME_MISMATCH,
                   "a client under that mode is not held to the verdict (the case is not exercised)");
    // Where the names cannot be read they are not part of what a verdict is remembered for.
    CHECK(g_asked == (host_names_readable() ? 2 : 1), "the platform was not asked once for each name");
}

// The platform's refusal takes the place of every reason that only says the store had no anchor.
TEST(platform_refusals_replace_the_reasons_for_a_missing_anchor) {
    pki p(true);
    ctx_ptr leaf_only = server_ctx(p.leaf.get(), p.leaf_key.get());
    ctx_ptr sends_root = server_ctx(p.leaf.get(), p.leaf_key.get(), {p.inter.get(), p.root.get()});

    // The store holds the intermediate and not its issuer; then the peer sends its root.
    EXPECT_REFUSED(handshake(client_ctx({p.inter.get()}, false).get(), leaf_only.get()), X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT,
                   "OpenSSL's reason is not the one this case is about");
    EXPECT_REFUSED(handshake(client_ctx({p.inter.get()}, true).get(), leaf_only.get()), X509_V_ERR_CERT_UNTRUSTED,
                   "a missing issuer of a store certificate was not reported as the platform's refusal");
    EXPECT_REFUSED(handshake(client_ctx({}, false).get(), sends_root.get()), X509_V_ERR_SELF_SIGNED_CERT_IN_CHAIN,
                   "OpenSSL's reason is not the one this case is about");
    EXPECT_REFUSED(handshake(client_ctx({}, true).get(), sends_root.get()), X509_V_ERR_CERT_UNTRUSTED,
                   "a root the peer sent was not reported as the platform's refusal");

    for (int code : {X509_V_OK, X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT, X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY,
                     X509_V_ERR_UNABLE_TO_VERIFY_LEAF_SIGNATURE, X509_V_ERR_DEPTH_ZERO_SELF_SIGNED_CERT,
                     X509_V_ERR_SELF_SIGNED_CERT_IN_CHAIN}) {
        CHECK(untrusted_by_platform(code) == X509_V_ERR_CERT_UNTRUSTED, "a reason that only says the store had no anchor was kept");
    }
    for (int code : {X509_V_ERR_CERT_HAS_EXPIRED, X509_V_ERR_INVALID_PURPOSE, X509_V_ERR_CERT_REJECTED, X509_V_ERR_DANE_NO_MATCH,
                     X509_V_ERR_CERT_SIGNATURE_FAILURE, X509_V_ERR_INVALID_CA, X509_V_ERR_CERT_CHAIN_TOO_LONG}) {
        CHECK(untrusted_by_platform(code) == code, "a reason that says something about the chain was replaced");
    }

    // A platform that refuses without a reason does not leave the session reading as verified.
    platform_answers refusing(X509_V_OK);
    outcome out = handshake(client_ctx({}, true).get(), leaf_only.get());
    CHECK(g_asked == 1 && !out.completed && out.client_verify != X509_V_OK, "a refused session reads as verified");
}

// The names in a verdict's key are kept apart.
TEST(verdict_keys_tell_two_names_from_their_concatenation) {
    if (!host_names_readable()) return;
    pki p;
    std::unique_ptr<X509_VERIFY_PARAM, released_by<X509_VERIFY_PARAM_free>> two(X509_VERIFY_PARAM_new()), one(X509_VERIFY_PARAM_new());
    CHECK(X509_VERIFY_PARAM_set1_host(two.get(), "a.test", 0) == 1 && X509_VERIFY_PARAM_add1_host(two.get(), "b.test", 0) == 1 &&
              X509_VERIFY_PARAM_set1_host(one.get(), "a.testb.test", 0) == 1,
          "the names were not taken");
    verdict_key key_two, key_one;
    x509_stack_ptr sent = stack({p.leaf.get()});
    CHECK(make_verdict_key(sent.get(), two.get(), &key_two) && make_verdict_key(sent.get(), one.get(), &key_one), "no key");
    CHECK(key_two != key_one, "two names and their concatenation share a verdict");
}

// Refuses the leaf once OpenSSL has no complaint of its own, as a callback pinning a key does.
static int vetoing_callback(int ok, X509_STORE_CTX * ctx) {
    if (!ok || X509_STORE_CTX_get_error_depth(ctx) != 0) return ok;
    bool session = X509_STORE_CTX_get_ex_data(ctx, SSL_get_ex_data_X509_STORE_CTX_idx()) != nullptr;
    X509_STORE_CTX_set_error(ctx, session ? X509_V_ERR_APPLICATION_VERIFICATION : X509_V_ERR_UNSPECIFIED);
    return 0;
}

// The session's verify callback binds the platform's chain as it binds the store's.
TEST(verify_callbacks_bind_the_platform_chain) {
    pki p;
    ctx_ptr server = server_ctx(p);
    platform_answers accepting({p.leaf.get(), p.root.get()});
    for (bool through_platform : {false, true}) {
        ctx_ptr client = client_reaching(p.root.get(), through_platform);
        EXPECT_OK(handshake(client.get(), server.get()), "baseline handshake failed");
        SSL_CTX_set_verify(client.get(), SSL_VERIFY_PEER, vetoing_callback);
        EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_APPLICATION_VERIFICATION,
                       "the callback's veto was ignored, or it could not reach its session");
    }
}

// A callback may add to the settings of the verification it is called for, and let an error pass. Here it
// lets the leaf's purpose pass, and the peer's name is another.
static std::vector<X509_STORE_CTX *> g_adjusted;
static int adjusting_callback(int ok, X509_STORE_CTX * ctx) {
    if (std::find(g_adjusted.begin(), g_adjusted.end(), ctx) == g_adjusted.end()) {
        g_adjusted.push_back(ctx);
        std::unique_ptr<X509_VERIFY_PARAM, released_by<X509_VERIFY_PARAM_free>> more(X509_VERIFY_PARAM_new());
        X509_VERIFY_PARAM_set_depth(more.get(), 5);
        X509_VERIFY_PARAM_set1(X509_STORE_CTX_get0_param(ctx), more.get());
    }
    return ok || X509_STORE_CTX_get_error(ctx) == X509_V_ERR_INVALID_PURPOSE;
}

TEST(settings_a_callback_adds_keep_the_others_along_the_platform_chain) {
    pki p(false, {.eku = "clientAuth"});
    ctx_ptr server = server_ctx(p);
    platform_answers accepting({p.leaf.get(), p.root.get()});
    for (bool through_platform : {false, true}) {
        ctx_ptr client = client_reaching(p.root.get(), through_platform);
        SSL_CTX_set_verify(client.get(), SSL_VERIFY_PEER, adjusting_callback);
        g_adjusted.clear();
        outcome tolerated = handshake(client.get(), server.get());
        CHECK(tolerated.completed && tolerated.client_verify == X509_V_ERR_INVALID_PURPOSE, "the callback's leave was not taken");
        g_adjusted.clear();
        EXPECT_REFUSED(handshake(client.get(), server.get(), "example.org"), X509_V_ERR_HOSTNAME_MISMATCH,
                       "the peer's name was dropped when the callback added a setting");
    }
    CHECK(g_asked > 0, "the platform was not asked (the case is not exercised)");
    g_adjusted.clear();
}

// A callback can also mark the settings of its verification as taking nothing from others, which is not
// to keep the pass along the platform's chain from taking them.
static int locking_callback(int ok, X509_STORE_CTX * ctx) {
    X509_VERIFY_PARAM_set_inh_flags(X509_STORE_CTX_get0_param(ctx), X509_VP_FLAG_LOCKED);
    return ok;
}

TEST(settings_a_callback_locks_still_bind_the_platform_chain) {
    pki p;
    ctx_ptr server = server_ctx(p);
    platform_answers accepting({p.leaf.get(), p.root.get()});
    ctx_ptr client = client_ctx({}, true);
    SSL_CTX_set_verify(client.get(), SSL_VERIFY_PEER, locking_callback);
    X509_VERIFY_PARAM_set_time(SSL_CTX_get0_param(client.get()), time(nullptr) + 3 * 86400);
    EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_HAS_EXPIRED,
                   "the time to verify for was dropped along the platform's chain");

    ctx_ptr named = client_ctx({}, true);
    SSL_CTX_set_verify(named.get(), SSL_VERIFY_PEER, locking_callback);
    EXPECT_REFUSED(handshake(named.get(), server.get(), "example.org"), X509_V_ERR_HOSTNAME_MISMATCH,
                   "the peer's name was dropped along the platform's chain");
    EXPECT_OK(handshake(named.get(), server.get()), "a chain the platform accepted was refused");
    CHECK(g_asked > 0, "the platform was not asked (the case is not exercised)");
}

// A callback that lets the store's failure pass keeps the platform from being asked.
static int accepting_callback(int, X509_STORE_CTX *) { return 1; }

TEST(callbacks_that_accept_the_stores_failure_are_not_deferred) {
    pki p;
    ctx_ptr server = server_ctx(p);
    platform_answers accepting({p.leaf.get(), p.root.get()});
    ctx_ptr client = client_ctx({}, true);
    SSL_CTX_set_verify(client.get(), SSL_VERIFY_PEER, accepting_callback);
    outcome out = handshake(client.get(), server.get());
    ctx_ptr alone = bare_client({});
    SSL_CTX_set_verify(alone.get(), SSL_VERIFY_PEER, accepting_callback);
    outcome expected = handshake(alone.get(), server.get());
    CHECK(expected.completed && expected.client_verify != X509_V_OK, "OpenSSL alone recorded no failure");
    CHECK(out.completed && out.client_verify == expected.client_verify && g_asked == 0,
          "the platform was asked, or the store's reason lost");
}

// So do its DANE records.
TEST(dane_records_bind_the_platform_chain) {
    pki p, other;
    ctx_ptr server = server_ctx(p);
    platform_answers accepting({p.leaf.get(), p.root.get()});
    for (bool through_platform : {false, true}) {
        auto client = [&] {
            ctx_ptr ctx = client_reaching(p.root.get(), through_platform);
            SSL_CTX_dane_enable(ctx.get());
            return ctx;
        };
        // PKIX-EE (1): the chain must verify and the leaf's key match. DANE-EE (3): the key alone.
        EXPECT_OK(handshake(client().get(), server.get(), "localhost", nullptr, with_dane({{1, 1, 1, key_digest(p.leaf.get())}})),
                  "a record for the leaf's key refused the chain");
        for (uint8_t usage : {1, 3}) {
            EXPECT_REFUSED(handshake(client().get(), server.get(), "localhost", nullptr,
                                     with_dane({{usage, 1, 1, key_digest(other.leaf.get())}})),
                           X509_V_ERR_DANE_NO_MATCH, "a record for another key was ignored");
        }
    }
}

// A record can hold a whole certificate, which the verified chain then goes through though the platform's
// does not.
TEST(certificates_from_dane_records_are_held_to_distrust) {
    pki p(true);
    key_ptr other_key = ec_key();
    cert_ptr other = make_cert("Other Issuer", other_key.get(), p.root.get(), p.root_key.get(), true);
    cert_ptr other_inter = make_cert("Test Intermediate", p.inter_key.get(), other.get(), other_key.get(), true);
    ctx_ptr server = server_ctx(p);
    platform_answers accepting({p.leaf.get(), p.inter.get(), p.root.get()});
    auto records = with_dane({{0, 0, 0, der(other_inter.get())}, {0, 0, 0, der(other.get())}});

    ctx_ptr client = client_ctx({}, true);
    SSL_CTX_dane_enable(client.get());
    outcome out = handshake(client.get(), server.get(), "localhost", nullptr, records);
    EXPECT_OK(out, "a chain through the records' certificates was refused");
    CHECK(out.verified == 4, "the verified chain does not go through the records' certificates");

    x509_stack_ptr given = stack({reissue(other_key.get()).get()});
    ctx_ptr wary = client_ctx({}, true, given.get());
    SSL_CTX_dane_enable(wary.get());
    EXPECT_REFUSED(handshake(wary.get(), server.get(), "localhost", nullptr, records), X509_V_ERR_CERT_REJECTED,
                   "a chain through a distrusted key from a record was accepted");
}

// The platform's chain is held to distrust also above the certificate OpenSSL's pass ends at: here a
// record for the intermediate, which the peer does not send and the platform supplies.
TEST(platform_chains_are_held_to_distrust_above_a_dane_trust_anchor) {
    pki p(true);
    ctx_ptr server = server_ctx(p.leaf.get(), p.leaf_key.get());
    platform_answers accepting({p.leaf.get(), p.inter.get(), p.root.get()});
    auto records = with_dane({{2, 1, 1, key_digest(p.inter.get())}});

    ctx_ptr client = client_ctx({}, true);
    SSL_CTX_dane_enable(client.get());
    outcome out = handshake(client.get(), server.get(), "localhost", nullptr, records);
    EXPECT_OK(out, "a chain to the record's trust anchor was refused");
    CHECK(out.verified == 2 && g_asked == 1, "the verified chain does not end at the record's trust anchor");

    x509_stack_ptr given = stack({reissue(p.root_key.get()).get()});
    ctx_ptr wary = client_ctx({}, true, given.get());
    SSL_CTX_dane_enable(wary.get());
    EXPECT_REFUSED(handshake(wary.get(), server.get(), "localhost", nullptr, records), X509_V_ERR_CERT_REJECTED,
                   "the platform's chain through a distrusted root was accepted below a DANE trust anchor");
}

TEST(accepted_chains_are_remembered_and_refusals_are_not) {
    pki p;
    ctx_ptr server = server_ctx(p);
    {
        ctx_ptr client = client_ctx({}, true);
        platform_answers accepting({p.leaf.get(), p.root.get()});
        outcome first = handshake(client.get(), server.get());
        EXPECT_OK(first, "a chain the platform accepted was refused");
        CHECK(first.verified == 2 && first.peername == "localhost", "the verified chain or name is not the platform's");
        EXPECT_OK(handshake(client.get(), server.get()), "a remembered chain was refused");
        CHECK(g_asked == 1, "the platform was asked again about a chain it had just accepted");

        // Past five minutes it is asked again, and its answer takes the place of the old one.
        auto age = [&](std::chrono::steady_clock::duration by) {
            for (platform_verdict & verdict : verifier_of(client.get())->verdicts) verdict.at -= by;
        };
        age(std::chrono::minutes(5) - std::chrono::seconds(10));
        EXPECT_OK(handshake(client.get(), server.get()), "a remembered chain was refused before five minutes");
        CHECK(g_asked == 1, "the platform was asked again before five minutes");
        age(std::chrono::seconds(20));
        EXPECT_OK(handshake(client.get(), server.get()), "a chain the platform accepted again was refused");
        EXPECT_OK(handshake(client.get(), server.get()), "a renewed chain was refused");
        CHECK(g_asked == 2, "a stale verdict was reused, or a renewed one was not");
        CHECK(verifier_of(client.get())->next_verdict == 1, "one chain took two slots");
    }

    ctx_ptr client = client_ctx({}, true);
    platform_answers refusing(X509_V_ERR_CERT_REVOKED);
    for (int i = 0; i < 2; i++) {
        EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_REVOKED, "the platform's refusal was not reported");
    }
    CHECK(g_asked == 2, "a refusal was remembered");
}

// The platform's verdict is on the first certificate of its chain: one without a certificate, or for
// another certificate than the peer's, is none on the peer.
TEST(a_platform_chain_for_another_certificate_is_refused) {
    pki p;
    cert_ptr sibling = make_cert("localhost", p.leaf_key.get(), p.root.get(), p.root_key.get(), false);
    ctx_ptr server = server_ctx(p);
    for (int shape = 0; shape < 3; shape++) {
        ctx_ptr client = client_ctx({}, true);
        platform_answers other(shape == 0 ? std::initializer_list<X509 *>{}
                             : shape == 1 ? std::initializer_list<X509 *>{sibling.get(), p.root.get()}
                                          : std::initializer_list<X509 *>{p.root.get()});
        for (int i = 0; i < 2; i++) {
            EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY,
                           "a chain that does not start with the peer's certificate did not leave the store's reason");
        }
        CHECK(g_asked == 2, "a chain that does not start with the peer's certificate was remembered");
    }
}

// A session can replace the store's settings in place of adding to them; the pass along the platform's
// chain then runs under the session's alone, as the store's pass does. Here the store ignores validity
// periods and the session does not.
TEST(sessions_that_replace_the_stores_settings_bind_the_platform_chain) {
    pki p(false, {.not_before = -7200, .not_after = -3600});
    ctx_ptr server = server_ctx(p);
    platform_answers accepting({p.leaf.get(), p.root.get()});
    for (bool through_platform : {false, true}) {
        for (bool replaces : {false, true}) {
            ctx_ptr client = client_reaching(p.root.get(), through_platform);
            X509_STORE_set_flags(SSL_CTX_get_cert_store(client.get()), X509_V_FLAG_NO_CHECK_TIME);
            outcome out = handshake(client.get(), server.get(), "localhost", nullptr, [&](SSL * ssl) {
                if (replaces) X509_VERIFY_PARAM_set_inh_flags(SSL_get0_param(ssl), X509_VP_FLAG_RESET_FLAGS);
            });
            if (replaces) EXPECT_REFUSED(out, X509_V_ERR_CERT_HAS_EXPIRED, "the store's flags came back along the platform's chain");
            else EXPECT_OK(out, "the store's flags did not apply");
        }
    }
}

// The cache holds a fixed number of verdicts, a new one taking the place of the oldest.
TEST(the_verdict_cache_reuses_its_slots) {
    pki p;
    ctx_ptr client = client_ctx({}, true);
    int capacity = static_cast<int>(verifier_of(client.get())->verdicts.size());
    std::vector<cert_ptr> leaves;
    std::vector<ctx_ptr> servers;
    for (int i = 0; i <= capacity; i++) {
        leaves.push_back(make_cert("localhost", p.leaf_key.get(), p.root.get(), p.root_key.get(), false));
        servers.push_back(server_ctx(leaves.back().get(), p.leaf_key.get()));
    }

    platform_answers accepting({p.root.get()}, true);
    for (ctx_ptr & server : servers) EXPECT_OK(handshake(client.get(), server.get()), "an accepted chain was refused");
    CHECK(g_asked == capacity + 1, "the platform was not asked once for each chain");
    EXPECT_OK(handshake(client.get(), servers[1].get()), "a remembered chain was refused");
    EXPECT_OK(handshake(client.get(), servers[capacity].get()), "a remembered chain was refused");
    CHECK(g_asked == capacity + 1, "a verdict was dropped before its slot was needed");
    EXPECT_OK(handshake(client.get(), servers[0].get()), "an accepted chain was refused");
    CHECK(g_asked == capacity + 2, "the oldest verdict outlived its slot");
}

TEST(concurrent_handshakes_fill_the_verdict_cache) {
    pki p;
    ctx_ptr client = client_ctx({}, true);
    std::vector<cert_ptr> leaves;
    std::vector<ctx_ptr> servers;
    for (int i = 0; i < 80; i++) {
        leaves.push_back(make_cert("localhost", p.leaf_key.get(), p.root.get(), p.root_key.get(), false));
        servers.push_back(server_ctx(leaves.back().get(), p.leaf_key.get()));
    }

    platform_answers accepting({p.root.get()}, true);
    std::atomic<int> wrong{0};
    in_threads(8, [&](int t) {
        for (int i = 0; i < 80; i++) {
            if (!handshake(client.get(), servers[(i * 7 + t) % 80].get()).completed) wrong++;
        }
    });
    CHECK(wrong == 0, "a concurrent handshake was refused");
}

TEST(concurrent_handshakes_share_the_verdicts) {
    pki p, q;
    ctx_ptr accepted = server_ctx(p), refused = server_ctx(q);
    ctx_ptr client = client_ctx({}, true);
    plant_verdict(client.get(), {p.leaf.get()}, {p.leaf.get(), p.root.get()}, {"localhost"});

    std::atomic<int> wrong{0};
    in_threads(8, [&](int) {
        for (int i = 0; i < 10; i++) {
            if (handshake(client.get(), accepted.get()).client_verify != X509_V_OK) wrong++;
            if (handshake(client.get(), refused.get()).client_verify != X509_V_ERR_CERT_UNTRUSTED) wrong++;
        }
    });
    CHECK(wrong == 0, "a concurrent handshake got the wrong verdict");
}

#endif

// ---------------------------------------------------------------------------------------------------
// Every combination of the peer's role, what it sends, what the store holds (plain or rejected, in either
// order), what the caller distrusts, partial chains and the platform's verdict, against a model: OpenSSL's
// own verdict, then the verifier's rules on top. A chain the store builds is refused with
// `X509_V_ERR_CERT_REJECTED` if it goes through a distrusted key (the caller's, or one the store holds
// rejected for the peer's role); a server chain the store cannot build goes to the platform, whose chain
// is held to the same distrust. The model's rules are written out here rather than taken from the
// verifier, so that a mistake in the verifier's own is not shared by the model.

// A `TRUSTED CERTIFICATE` block's rejection of the role's use, or of any use.
static bool model_rejects(X509 * cert, int trust) {
    int use = trust == X509_TRUST_SSL_CLIENT ? NID_client_auth : NID_server_auth;
    for (int i = 0; i < sk_ASN1_OBJECT_num(X509_get0_reject_objects(cert)); i++) {
        int nid = OBJ_obj2nid(sk_ASN1_OBJECT_value(X509_get0_reject_objects(cert), i));
        if (nid == use || nid == NID_anyExtendedKeyUsage) return true;
    }
    return false;
}

// Whether a certificate on `chain`, the leaf included, has the key of one in `distrusted`. Every key made
// here is a P-256 key in the same encoding.
static bool model_distrusts(STACK_OF(X509) * distrusted, STACK_OF(X509) * chain) {
    for (int i = 0; i < sk_X509_num(chain); i++) {
        for (int j = 0; j < sk_X509_num(distrusted); j++) {
            if (EVP_PKEY_eq(X509_get0_pubkey(sk_X509_value(chain, i)), X509_get0_pubkey(sk_X509_value(distrusted, j))) == 1) {
                return true;
            }
        }
    }
    return false;
}

// The platform's refusal of a chain to no root it trusts replaces OpenSSL's reason when that reason only
// says the store held no anchor.
[[maybe_unused]] static long model_untrusted(long store_error) {
    bool no_anchor = store_error == X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT ||
                     store_error == X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY ||
                     store_error == X509_V_ERR_UNABLE_TO_VERIFY_LEAF_SIGNATURE ||
                     store_error == X509_V_ERR_DEPTH_ZERO_SELF_SIGNED_CERT ||
                     store_error == X509_V_ERR_SELF_SIGNED_CERT_IN_CHAIN;
    return no_anchor ? X509_V_ERR_CERT_UNTRUSTED : store_error;
}

TEST(verdicts_match_the_model_in_every_configuration) {
    pki p(true);
    key_ptr other_key = ec_key(), unrelated_key = ec_key();
    cert_ptr other_root = reissue(other_key.get(), "Other Root");
    cert_ptr old_root = reissue(p.root_key.get());
    cert_ptr cross = make_cert("Cross Intermediate", p.inter_key.get(), other_root.get(), other_key.get(), true);
    cert_ptr unrelated = reissue(unrelated_key.get(), "Unrelated");
    // The root and intermediate themselves, same encoding, rejected for servers.
    cert_ptr root_rejected = rejected_copy(p.root.get(), NID_server_auth);
    cert_ptr inter_rejected = rejected_copy(p.inter.get(), NID_server_auth);
    X509 * distrustable[] = {old_root.get(), cross.get(), p.leaf.get(), unrelated.get()};
    int old_root_rejections[] = {0, NID_server_auth, NID_client_auth, NID_anyExtendedKeyUsage};
    int mismatches = 0;

    for (int client_role = 0; client_role < 2; client_role++)
    for (int sends_inter = 0; sends_inter < 2; sends_inter++)
    for (int store_root = 0; store_root < 4; store_root++)    // none, plain, rejected, plain then rejected
    for (int store_inter = 0; store_inter < 4; store_inter++)  // the same
    for (int old : old_root_rejections)
    for (int given_mask : {0, 1, 2, 4, 8, 15})  // distrust is a union: none, each, all
    for (int partial = 0; partial < 2; partial++)
    for (int platform = 0; platform < 2; platform++)
    for (int planted = 0; planted < (platform && has_platform && !client_role ? 3 : 1); planted++) {  // none, to the root, to the intermediate
        int trust = client_role ? X509_TRUST_SSL_CLIENT : X509_TRUST_SSL_SERVER;
        cert_ptr old_rejected = old != 0 ? rejected_copy(old_root.get(), old) : nullptr;
        auto fill = [&](X509_STORE * store) {
            if (store_root == 1 || store_root == 3) X509_STORE_add_cert(store, p.root.get());
            if (store_root == 2 || store_root == 3) X509_STORE_add_cert(store, root_rejected.get());
            if (store_inter == 1 || store_inter == 3) X509_STORE_add_cert(store, p.inter.get());
            if (store_inter == 2 || store_inter == 3) X509_STORE_add_cert(store, inter_rejected.get());
            if (old_rejected != nullptr) X509_STORE_add_cert(store, old_rejected.get());
            if (partial) X509_STORE_set_flags(store, X509_V_FLAG_PARTIAL_CHAIN);
        };
        x509_stack_ptr given(sk_X509_new_null());
        for (int i = 0; i < 4; i++) if (given_mask & (1 << i)) push_ref(given.get(), distrustable[i]);
        x509_stack_ptr system_chain = planted == 1 ? stack({p.leaf.get(), p.inter.get(), p.root.get()})
                                                   : stack({p.leaf.get(), p.inter.get()});

        // OpenSSL's verdict.
        std::unique_ptr<X509_STORE, released_by<X509_STORE_free>> store(X509_STORE_new());
        fill(store.get());
        std::unique_ptr<X509_STORE_CTX, released_by<X509_STORE_CTX_free>> check(X509_STORE_CTX_new());
        x509_stack_ptr sent = sends_inter ? stack({p.inter.get()}) : stack({});
        X509_STORE_CTX_init(check.get(), store.get(), p.leaf.get(), sent.get());
        X509_STORE_CTX_set_default(check.get(), client_role ? "ssl_client" : "ssl_server");
        if (!client_role) X509_VERIFY_PARAM_set1_host(X509_STORE_CTX_get0_param(check.get()), "localhost", 0);
        bool built = X509_verify_cert(check.get()) > 0;
        long store_error = X509_STORE_CTX_get_error(check.get());

        x509_stack_ptr distrusted(X509_chain_up_ref(given.get()));
        x509_stack_ptr held(X509_STORE_get1_all_certs(store.get()));
        for (int i = 0; i < sk_X509_num(held.get()); i++) {
            if (model_rejects(sk_X509_value(held.get(), i), trust)) push_ref(distrusted.get(), sk_X509_value(held.get(), i));
        }
        auto verdict = [&](STACK_OF(X509) * chain) {
            return model_distrusts(distrusted.get(), chain) ? X509_V_ERR_CERT_REJECTED : X509_V_OK;
        };

        long expected = store_error;
        if (built) {
            expected = verdict(X509_STORE_CTX_get0_chain(check.get()));
        } else if (platform && has_platform && !client_role) {
#if defined(__APPLE__) || defined(LEAN_WINDOWS)
            expected = planted != 0 ? verdict(system_chain.get()) : model_untrusted(store_error);
#endif
        }

        // The verifier's.
        ctx_ptr verifying, presenting;
        if (client_role) {
            verifying = server_ctx(p.leaf.get(), p.leaf_key.get());
            SSL_CTX_set_verify(verifying.get(), SSL_VERIFY_PEER | SSL_VERIFY_FAIL_IF_NO_PEER_CERT, nullptr);
            presenting = presenting_client(p.leaf.get(), p.leaf_key.get());
            if (sends_inter) SSL_CTX_add1_chain_cert(presenting.get(), p.inter.get());
        } else {
            verifying = bare_client({});
            presenting = sends_inter ? server_ctx(p) : server_ctx(p.leaf.get(), p.leaf_key.get());
        }
        fill(SSL_CTX_get_cert_store(verifying.get()));
        install_chain_verifier(verifying.get(), SSL_CTX_get_cert_store(verifying.get()), trust, platform, given.get());
#if defined(__APPLE__) || defined(LEAN_WINDOWS)
        std::unique_ptr<platform_answers> accepting;
        if (planted == 1) accepting.reset(new platform_answers({p.leaf.get(), p.inter.get(), p.root.get()}));
        if (planted == 2) accepting.reset(new platform_answers({p.leaf.get(), p.inter.get()}));
#endif
        outcome out = client_role ? handshake(presenting.get(), verifying.get()) : handshake(verifying.get(), presenting.get());
        long got = client_role ? out.server_verify : out.client_verify;
        bool agree = got == expected && out.completed == (expected == X509_V_OK) && (expected != X509_V_OK || out.queued == 0);
        if (!agree && mismatches++ < 10) {
            std::printf("  role=%s sends_inter=%d store_root=%d store_inter=%d old=%d given=%x partial=%d platform=%d "
                        "planted=%d: got %ld, expected %ld\n", client_role ? "client" : "server", sends_inter,
                        store_root, store_inter, old, given_mask, partial, platform, planted, got, expected);
        }
    }
    CHECK(mismatches == 0, "the verifier disagreed with the model");
}

// ---------------------------------------------------------------------------------------------------
// Installation.

TEST(install_without_a_store) {
    ctx_ptr ctx(SSL_CTX_new(TLS_client_method()));
    CHECK(install_chain_verifier(ctx.get(), nullptr, X509_TRUST_SSL_SERVER, false, nullptr), "install failed");
}

// An install that succeeds leaves the caller's errors as they were; `allocation_failures_fail_closed`
// also checks this where memory runs out along the way.
TEST(installing_keeps_the_error_queue) {
    pki p;
    cert_ptr rejected = rejected_copy(reissue(p.root_key.get()).get(), NID_server_auth);
    x509_stack_ptr given = stack({p.leaf.get()});
    ctx_ptr ctx(SSL_CTX_new(TLS_client_method()));
    X509_STORE * store = SSL_CTX_get_cert_store(ctx.get());
    X509_STORE_add_cert(store, p.root.get());
    X509_STORE_add_cert(store, rejected.get());
    ERR_clear_error();
    ERR_raise(ERR_LIB_USER, 5);
    unsigned long marker = ERR_peek_last_error();
    CHECK(install_chain_verifier(ctx.get(), store, X509_TRUST_SSL_SERVER, false, given.get()), "install failed");
    CHECK(ERR_peek_error() == marker && ERR_peek_last_error() == marker, "the error queue changed");
    ERR_clear_error();
}

TEST(reinstalling_replaces_the_verifier) {
    pki p;
    ctx_ptr server = server_ctx(p);
    cert_ptr old_root = reissue(p.root_key.get());
    x509_stack_ptr given = stack({old_root.get()});
    ctx_ptr client = client_ctx({p.root.get()}, false, given.get());

    // A session from before the replacement must not keep the freed verifier.
    SSL * early = SSL_new(client.get());
    CHECK(install_chain_verifier(client.get(), SSL_CTX_get_cert_store(client.get()), X509_TRUST_SSL_SERVER, true,
                                 nullptr),
          "second install failed");
    EXPECT_OK(handshake_sessions(early, SSL_new(server.get())), "a session from before the replacement kept the first verifier");
    EXPECT_OK(handshake(client.get(), server.get()), "the first verifier's distrust still applies");
}

TEST(concurrent_handshakes_share_a_verifier) {
    pki p, q;
    cert_ptr old_root = reissue(p.root_key.get());
    x509_stack_ptr given = stack({old_root.get()});
    ctx_ptr client = client_ctx({p.root.get(), q.root.get()}, true, given.get());
    ctx_ptr refused = server_ctx(p), accepted = server_ctx(q);

    std::atomic<int> wrong{0};
    in_threads(8, [&](int) {
        for (int i = 0; i < 20; i++) {
            if (handshake(client.get(), refused.get()).completed) wrong++;
            if (!handshake(client.get(), accepted.get()).completed) wrong++;
        }
    });
    CHECK(wrong == 0, "a concurrent handshake got the wrong verdict");
}

// ---------------------------------------------------------------------------------------------------
// The system's trust store.

// The first use, which reads the system's certificates, from several threads at once.
TEST(system_trust_store_first_use_is_shared) {
    std::vector<ctx_ptr> ctxs;
    for (int t = 0; t < 8; t++) ctxs.emplace_back(SSL_CTX_new(TLS_client_method()));
    std::atomic<int> succeeded{0};
    in_threads(8, [&](int t) {
        std::string detail;
        succeeded += use_system_trust_store(ctxs[t].get(), detail) == system_trust::used;
    });
    CHECK(succeeded == 0 || succeeded == 8, "threads got different answers");
    if (has_platform) CHECK(succeeded == 8, "the platform's store was refused");
}

TEST(system_trust_store_adds_to_the_store) {
    pki p;
    ctx_ptr client = bare_client({p.root.get()});
    X509_STORE * store = SSL_CTX_get_cert_store(client.get());

    ERR_clear_error();
    ERR_raise(ERR_LIB_USER, 7);
    unsigned long marker = ERR_peek_last_error();
    std::string detail;
    bool ok = use_system_trust_store(client.get(), detail) == system_trust::used;
    CHECK(ERR_peek_error() == marker && ERR_peek_last_error() == marker, "the error queue changed");
    ERR_clear_error();
    CHECK(ok || !detail.empty(), "failed without saying why");

    x509_stack_ptr certs(X509_STORE_get1_all_certs(store));
    if (has_platform) CHECK(ok && sk_X509_num(certs.get()) == 1, "loaded certificates where the platform decides");

    // Again on the same context: nothing changes.
    int count = sk_X509_num(certs.get());
    CHECK((use_system_trust_store(client.get(), detail) == system_trust::used) == ok, "a second call answered differently");
    certs.reset(X509_STORE_get1_all_certs(store));
    CHECK(sk_X509_num(certs.get()) == count, "a second call changed the store");

    CHECK(install_chain_verifier(client.get(), store, X509_TRUST_SSL_SERVER, ok, nullptr), "install failed");
    ctx_ptr server = server_ctx(p);
    EXPECT_OK(handshake(client.get(), server.get()), "the caller's CA stopped verifying");
}

#if !defined(__APPLE__) && !defined(LEAN_WINDOWS)
TEST(system_roots_are_read_once) {
    ctx_ptr a(SSL_CTX_new(TLS_client_method())), b(SSL_CTX_new(TLS_client_method()));
    std::string detail;
    CHECK(use_system_trust_store(a.get(), detail) == use_system_trust_store(b.get(), detail),
          "two contexts got different answers");

    // The very same objects: the second context parsed nothing.
    x509_stack_ptr certs_a(X509_STORE_get1_all_certs(SSL_CTX_get_cert_store(a.get())));
    x509_stack_ptr certs_b(X509_STORE_get1_all_certs(SSL_CTX_get_cert_store(b.get())));
    if (sk_X509_num(certs_a.get()) == 0) {
        std::printf("  skipped: the system has no bundle to read\n");
        return;
    }
    bool shared = sk_X509_num(certs_a.get()) == sk_X509_num(certs_b.get());
    for (int i = 0; shared && i < sk_X509_num(certs_b.get()); i++) {
        int j = sk_X509_find(certs_a.get(), sk_X509_value(certs_b.get(), i));
        shared = j >= 0 && sk_X509_value(certs_a.get(), j) == sk_X509_value(certs_b.get(), i);
    }
    CHECK(shared, "the system certificates were parsed again for the second context");
}
#endif

TEST(system_rejections_are_recorded) {
    ctx_ptr ctx(SSL_CTX_new(TLS_client_method()));
    CHECK(system_rejections(ctx.get()) == nullptr, "rejections recorded before the system store was used");
    std::string detail;
    use_system_trust_store(ctx.get(), detail);
    if (has_platform) {
        CHECK(system_rejections(ctx.get()) == nullptr, "rejections recorded where the platform decides");
    } else {
        // Also when the system's store cannot be used.
        CHECK(system_rejections(ctx.get()) != nullptr, "the system's rejections were not recorded");
    }
}

#if !defined(__APPLE__) && !defined(LEAN_WINDOWS)

static char const * const corrupt_block = "-----BEGIN CERTIFICATE-----\n!!!!\n-----END CERTIFICATE-----\n";  // not base64

static void write_text(std::string const & path, std::string const & text) {
    FILE * f = std::fopen(path.c_str(), "w");
    std::fwrite(text.data(), 1, text.size(), f);
    std::fclose(f);
}

static std::string read_text(std::string const & path) {
    std::string text;
    FILE * f = std::fopen(path.c_str(), "r");
    for (int c; (c = std::fgetc(f)) != EOF;) text.push_back(static_cast<char>(c));
    std::fclose(f);
    return text;
}

TEST(hashed_names_are_recognised) {
    for (char const * name : {"0123abcd.0", "ffffffff.12"}) CHECK(is_hashed_cert_name(name), name);
    for (char const * name : {"0123ABCD.0", "0123abc.0", "0123abcde.0", "0123abcd.", "0123abcd.r0", "0123abcd.0~",
                              "0123abcd.0.pem", "ca.pem", ""}) {
        CHECK(!is_hashed_cert_name(name), name);
    }
}

TEST(pem_files_are_read_as_the_store_reads_them) {
    temp_dir dir;
    pki p;
    std::string path = dir.file("bundle.pem");
    {
        FILE * f = std::fopen(path.c_str(), "w");
        std::fputs("# a comment before the first block\n", f);
        PEM_write_PrivateKey(f, p.leaf_key.get(), nullptr, nullptr, 0, nullptr, nullptr);
        std::fclose(f);
    }
    write_pem(path, {p.root.get()});
    write_pem(path, {rejected_copy(p.leaf.get(), NID_server_auth).get()}, true);

    ERR_clear_error();
    ERR_raise(ERR_LIB_USER, 9);
    unsigned long marker = ERR_peek_last_error();
    x509_stack_ptr certs(sk_X509_new_null());
    system_roots roots;
    ERR_set_mark();
    int n = read_pem_certs(&roots, path.c_str(), certs.get());
    CHECK(read_pem_certs(&roots, dir.file("missing.pem").c_str(), certs.get()) == 0, "read a missing file");
    ERR_pop_to_mark();
    CHECK(ERR_peek_error() == marker && ERR_peek_last_error() == marker, "the error queue was cleared");
    ERR_clear_error();

    CHECK(n == 2 && sk_X509_num(certs.get()) == 2, "other blocks were not skipped");
    CHECK(n == 2 && rejected_for(sk_X509_value(certs.get(), 1), X509_TRUST_SSL_SERVER), "trust settings were dropped");
    CHECK(sk_X509_num(roots.rejected.get()) == 1, "the rejection was not recorded");
    CHECK(roots.failed.empty(), "a file read to its end, or one that is missing, counted as a failed read");

    // A read error is not the end of a file. A directory opens, and then fails to read.
    ERR_set_mark();
    CHECK(read_pem_certs(&roots, dir.path.c_str(), certs.get()) == 0, "read a directory");
    ERR_pop_to_mark();
    CHECK(roots.failed == dir.path, "a read error passed for the end of the file");
}

TEST(hash_directories_are_scanned_for_rejections) {
    temp_dir dir;
    pki p(true);
    cert_ptr for_servers = rejected_copy(reissue(p.root_key.get()).get(), NID_server_auth);
    cert_ptr for_clients = rejected_copy(reissue(p.inter_key.get()).get(), NID_client_auth);
    write_pem(dir.file("0123abcd.0"), {p.root.get()});
    write_pem(dir.file("0123abcd.1"), {for_servers.get()}, true);
    write_pem(dir.file("89abcdef.0"), {for_clients.get()}, true);
    // Files the store never looks up.
    write_pem(dir.file("FEDCBA98.0"), {rejected_copy(p.leaf.get(), NID_server_auth).get()}, true);
    write_pem(dir.file("rejected.pem"), {rejected_copy(p.leaf.get(), NID_server_auth).get()}, true);

    system_roots roots;
    STACK_OF(X509) * rejected = roots.rejected.get();
    CHECK(scan_hash_dir(&roots, dir.path.c_str()), "a directory with certificates was not found");
    CHECK(sk_X509_num(rejected) == 2, "rejections were missed or files outside the lookup read");
    CHECK(has_distrusted_key(rejected, p.root.get()) && has_distrusted_key(rejected, p.inter.get()),
          "a rejection for either role was missed");

    temp_dir empty;
    write_pem(empty.file("notes.txt"), {p.root.get()});
    CHECK(!scan_hash_dir(&roots, empty.path.c_str()), "a directory without hashed names counted");
    CHECK(!scan_hash_dir(&roots, dir.file("missing").c_str()), "a missing directory counted");
    CHECK(roots.failed.empty(), "a sound directory counted as a failed read");
}

// The roots `read_system_roots` finds in `files` and `dirs`, and in `own_bundle` if given, with the
// rejections of `trust_files`.
static std::unique_ptr<system_roots> roots_from(std::vector<std::string> const & files,
                                                std::vector<std::string> const & dirs,
                                                std::string const & own_bundle = "",
                                                std::vector<std::string> const & trust_files = {}) {
    ERR_set_mark();
    std::unique_ptr<system_roots> roots(read_system_roots({files, own_bundle, dirs, trust_files}));
    ERR_pop_to_mark();
    return roots;
}

// A client trusting `roots` as the system's, after its own `cas`, with the chain verifier installed.
static ctx_ptr system_client(system_roots const & roots, std::initializer_list<X509 *> cas = {}) {
    ctx_ptr ctx = bare_client(cas);
    std::string detail;
    CHECK(add_system_roots(ctx.get(), roots, detail) == system_trust::used, "could not add the roots");
    CHECK(install_chain_verifier(ctx.get(), SSL_CTX_get_cert_store(ctx.get()), X509_TRUST_SSL_SERVER, false, nullptr),
          "install failed");
    return ctx;
}

static int count_with_key(STACK_OF(X509) * certs, X509 * cert) {
    int n = 0;
    for (int i = 0; i < sk_X509_num(certs); i++) n += has_distrusted_key(stack({sk_X509_value(certs, i)}).get(), cert);
    return n;
}

// A read that stops before the end of a file makes the system's store unusable: a rejection may follow.
TEST(reads_that_stop_short_fail_the_system_store) {
    temp_dir dir;
    pki p;
    std::string whole = dir.file("whole.pem");
    write_pem(whole, {p.root.get()});
    write_pem(whole, {rejected_copy(reissue(p.root_key.get()).get(), NID_server_auth).get()}, true);
    std::string text = read_text(whole);

    // Cut inside the second block, and a first block that is not base64.
    std::string truncated = dir.file("truncated.pem"), corrupt = dir.file("corrupt.pem");
    write_text(truncated, text.substr(0, text.size() - 80));
    write_text(corrupt, corrupt_block + text);

    // OpenSSL takes a line that starts with a NUL byte for the end of the file. Bytes that are no PEM hold
    // such lines (a DER or UTF-16 certificate among the files Debian's tools join into the bundle, each
    // ended by a newline), and the read goes on past them to the blocks that follow.
    std::string nul = dir.file("nul.pem"), wide = dir.file("wide.pem");
    size_t second = text.find("-----BEGIN", 1);
    write_text(nul, text.substr(0, second) + std::string(1, '\0') + "\n" + text.substr(second));
    std::string utf16;
    for (char c : text.substr(0, second)) utf16 += std::string{c, '\0'};
    write_text(wide, text.substr(0, second) + utf16 + "\n" + text.substr(second));
    for (std::string const & path : {nul, wide}) {
        auto roots = roots_from({path}, {});
        CHECK(roots->failed.empty() && sk_X509_num(roots->certs.get()) == 2 &&
              count_with_key(roots->rejected.get(), p.root.get()) == 1, "the read stopped at bytes that are no PEM");
    }

    for (std::string const & path : {truncated, corrupt}) {
        auto roots = roots_from({path}, {});
        CHECK(roots->failed == path, "a read that stopped short was not noticed");
        ctx_ptr ctx(SSL_CTX_new(TLS_client_method()));
        std::string detail;
        CHECK(add_system_roots(ctx.get(), *roots, detail) == system_trust::failed, "a system store read in part did not fail");
        CHECK(detail.find(path) != std::string::npos, "the failure does not name the file");
    }

    // A block without data makes OpenSSL return without queuing an error. The verdict must not depend on
    // what the queue held before.
    std::string hollow = "-----BEGIN CERTIFICATE-----\n-----END CERTIFICATE-----\n";
    // Without a line end after it, only the queue tells the last block from the end of the file.
    std::string hollow_mid = dir.file("hollow-mid.pem"), hollow_end = dir.file("hollow-end.pem"), hollow_last = dir.file("hollow-last.pem");
    write_text(hollow_mid, text.substr(0, second) + hollow + text.substr(second));
    write_text(hollow_end, text + hollow);
    write_text(hollow_last, text + hollow.substr(0, hollow.size() - 1));
    for (std::string const & path : {hollow_mid, hollow_end, hollow_last}) {
        for (bool queued : {false, true}) {
            system_roots roots;
            ERR_clear_error();
            if (queued) ERR_raise(ERR_LIB_PEM, PEM_R_NO_START_LINE);
            read_pem_certs(&roots, path.c_str(), roots.certs.get());
            ERR_clear_error();
            CHECK(roots.failed == path, "a block without data was not noticed");
        }
    }

    // The same in a hash directory.
    temp_dir hashed;
    write_text(hashed.file("0123abcd.0"), text.substr(0, text.size() - 80));
    auto roots = roots_from({whole}, {hashed.path});
    CHECK(roots->failed == hashed.file("0123abcd.0"), "a hashed file read in part was not noticed");

    auto sound = roots_from({whole}, {});
    CHECK(sound->failed.empty() && count_with_key(sound->rejected.get(), p.root.get()) == 1, "a sound bundle was refused");

    // A caller that goes on with its own certificates still distrusts what was read before the failure.
    std::string late = dir.file("late.pem");
    write_pem(late, {rejected_copy(reissue(p.root_key.get()).get(), NID_server_auth).get()}, true);
    write_text(late, read_text(late) + corrupt_block);
    auto partial = roots_from({late}, {});
    ctx_ptr client = bare_client({p.root.get()});
    X509_STORE * store = SSL_CTX_get_cert_store(client.get());
    std::string detail;
    CHECK(add_system_roots(client.get(), *partial, detail) == system_trust::failed, "a system store read in part did not fail");
    CHECK(install_chain_verifier(client.get(), store, X509_TRUST_SSL_SERVER, false, nullptr), "install failed");
    ctx_ptr server = server_ctx(p);
    EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                   "a rejection read before the failure was dropped");
}

TEST(hash_directories_are_scanned_once) {
    temp_dir dir;
    pki p;
    write_pem(dir.file("0123abcd.0"), {rejected_copy(p.root.get(), NID_server_auth).get()}, true);
    std::string alias = dir.path + "-alias";
    CHECK(symlink(dir.path.c_str(), alias.c_str()) == 0, "could not link the directory");

    auto roots = roots_from({}, {dir.path, alias, dir.path + "/", dir.file("missing")});
    unlink(alias.c_str());
    int added = 0;
    for (std::string const & d : roots->dirs) added += same_file(d.c_str(), dir.path.c_str());
    CHECK(added == 1, "one directory was added under several names, or not at all");
    CHECK(count_with_key(roots->rejected.get(), p.root.get()) == 1,
          "one directory's rejections were recorded more than once");
}

// OpenSSL's queue holds sixteen errors, and every file read to its end raises one.
TEST(reading_many_files_keeps_queued_errors) {
    temp_dir dir;
    pki p;
    for (int i = 0; i < 40; i++) {
        char name[32];
        std::snprintf(name, sizeof name, "%08x.0", 0x1000 + i);
        write_pem(dir.file(name), {p.root.get()});
    }

    ERR_clear_error();
    ERR_raise(ERR_LIB_USER, 11);
    unsigned long marker = ERR_peek_last_error();
    std::unique_ptr<system_roots> roots(read_system_roots({{dir.file("00001000.0")}, "", {dir.path}}));
    CHECK(ERR_peek_error() == marker && ERR_peek_last_error() == marker, "the error queue changed");
    ERR_clear_error();
    CHECK(roots->failed.empty() && !roots->dirs.empty(), "the files were not read");
}

// Leaves the process without a free file descriptor for its lifetime.
struct no_descriptors {
    rlimit saved;
    std::vector<int> fds;
    no_descriptors() {
        getrlimit(RLIMIT_NOFILE, &saved);
        rlimit low = saved;
        if (low.rlim_cur > 64) low.rlim_cur = 64;
        setrlimit(RLIMIT_NOFILE, &low);
        for (int fd; (fd = open("/dev/null", O_RDONLY)) >= 0;) fds.push_back(fd);
    }
    ~no_descriptors() {
        for (int fd : fds) close(fd);
        setrlimit(RLIMIT_NOFILE, &saved);
    }
};

// Running out of file descriptors is not a missing file: a rejection may be in what could not be opened.
TEST(files_that_cannot_be_opened_for_lack_of_descriptors_fail) {
    temp_dir dir;
    pki p;
    std::string bundle = dir.file("bundle.pem");
    write_pem(bundle, {p.root.get()});
    write_pem(dir.file("0123abcd.0"), {p.root.get()});
    system_roots read, scanned;

    int count;
    bool found;
    {
        no_descriptors famine;
        count = read_pem_certs(&read, bundle.c_str(), read.certs.get());
        found = scan_hash_dir(&scanned, dir.path.c_str());
    }
    ERR_clear_error();
    CHECK(count == 0 && read.failed == bundle, "a file that could not be opened passed for a missing one");
    CHECK(!found && scanned.failed == dir.path, "a directory that could not be opened passed for a missing one");
}

// What stops a read may pass, so a read that cannot be used is made again by the next call. The first that
// can be used is kept.
TEST(system_reads_are_made_until_one_can_be_used) {
    temp_dir dir;
    pki p;
    std::string bundle = dir.file("bundle.pem");
    write_pem(bundle, {p.root.get()});
    system_roots_cache cache;
    root_paths paths{{bundle}, "", {}};
    std::string detail;

    ctx_ptr starved(SSL_CTX_new(TLS_client_method()));
    system_trust answer;
    {
        no_descriptors famine;
        answer = use_roots(&cache, paths, starved.get(), detail);
    }
    CHECK(answer == system_trust::failed && cache.kept == nullptr, "a read made without file descriptors did not fail");
    CHECK(detail.find(bundle) != std::string::npos, "the failure does not name the file");

    ctx_ptr first(SSL_CTX_new(TLS_client_method()));
    CHECK(use_roots(&cache, paths, first.get(), detail) == system_trust::used, "the read was not made again");
    system_roots const * kept = cache.kept;
    CHECK(kept != nullptr, "a read that can be used was not kept");

    // The file is gone, so only what was kept answers.
    std::remove(bundle.c_str());
    ctx_ptr second(SSL_CTX_new(TLS_client_method()));
    CHECK(use_roots(&cache, paths, second.get(), detail) == system_trust::used && cache.kept == kept, "the kept read was not used");
    x509_stack_ptr certs(X509_STORE_get1_all_certs(SSL_CTX_get_cert_store(second.get())));
    CHECK(count_with_key(certs.get(), p.root.get()) == 1, "the kept read lacks the bundle's certificate");

    delete kept;
    ERR_clear_error();
}

// A read that cannot be used is freed, and a context goes on distrusting what it rejected.
TEST(contexts_own_the_system_rejections) {
    temp_dir dir;
    pki p;
    std::string bundle = dir.file("bundle.pem");
    write_pem(bundle, {rejected_copy(reissue(p.root_key.get()).get(), NID_server_auth).get()}, true);
    std::string sound = read_text(bundle);
    write_text(bundle, sound + corrupt_block);
    system_roots_cache cache;
    root_paths paths{{bundle}, "", {}};
    std::string detail;

    ctx_ptr client = bare_client({p.root.get()});
    X509_STORE * store = SSL_CTX_get_cert_store(client.get());
    CHECK(use_roots(&cache, paths, client.get(), detail) == system_trust::failed && cache.kept == nullptr,
          "a corrupt bundle did not fail");
    CHECK(sk_X509_num(system_rejections(client.get())) == 1, "the rejection read before the failure was not recorded");
    CHECK(install_chain_verifier(client.get(), store, X509_TRUST_SSL_SERVER, false, nullptr), "install failed");
    ctx_ptr server = server_ctx(p);
    EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                   "a rejection was lost with the read that held it");

    // The bundle is repaired: the next call uses it, and a second call on a context replaces its record.
    write_text(bundle, sound);
    CHECK(use_roots(&cache, paths, client.get(), detail) == system_trust::used && cache.kept != nullptr,
          "a repaired bundle was not read");
    CHECK(sk_X509_num(system_rejections(client.get())) == 1, "the record was not replaced");
    EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_REJECTED, "the repaired bundle's rejection was lost");

    delete cache.kept;
    ERR_clear_error();
}

// The store keeps the first copy of a certificate, here the caller's; the bundle's rejection still counts.
TEST(bundle_rejections_count_against_the_callers_copy) {
    temp_dir dir;
    pki p;
    ctx_ptr server = server_ctx(p);
    write_pem(dir.file("bundle.pem"), {rejected_copy(p.root.get(), NID_server_auth).get()}, true);
    // The usual bundles are copies of one another, so only the first found is read.
    key_ptr other_key = ec_key();
    write_pem(dir.file("copy.pem"), {reissue(other_key.get()).get()});
    auto roots = roots_from({dir.file("missing.pem"), dir.file("bundle.pem"), dir.file("copy.pem")}, {});
    CHECK(count_with_key(roots->certs.get(), reissue(other_key.get()).get()) == 0, "a later bundle was read too");

    ctx_ptr client = system_client(*roots, {p.root.get()});
    EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_REJECTED, "the bundle's rejection was lost");
}

// p11-kit (Fedora, RHEL, Arch) leaves a certificate the administrator distrusts out of the TLS bundle, and
// rejects it only in the bundle of OpenSSL trust settings, which is read for its rejections alone.
TEST(rejections_of_the_trust_bundle_count) {
    temp_dir dir;
    pki p(true), q, r;
    write_pem(dir.file("tls-ca-bundle.pem"), {p.root.get(), q.root.get()});
    write_pem(dir.file("ca-bundle.trust.crt"), {trusted_copy(p.root.get(), NID_server_auth).get(),
                                                rejected_copy(p.inter.get(), NID_anyExtendedKeyUsage).get(),
                                                trusted_copy(q.root.get(), NID_server_auth).get(),
                                                trusted_copy(r.root.get(), NID_server_auth).get()}, true);

    auto roots = roots_from({dir.file("tls-ca-bundle.pem")}, {}, "", {dir.file("missing.crt"), dir.file("ca-bundle.trust.crt")});
    CHECK(roots->failed.empty() && sk_X509_num(roots->certs.get()) == 2, "the trust bundle was read as a bundle of roots");
    ctx_ptr client = system_client(*roots);
    ctx_ptr blocked = server_ctx(p), plain = server_ctx(q), absent = server_ctx(r);
    EXPECT_REFUSED(handshake(client.get(), blocked.get()), X509_V_ERR_CERT_REJECTED,
                   "an intermediate the trust bundle rejects was trusted");
    EXPECT_OK(handshake(client.get(), plain.get()), "a root of the TLS bundle was not trusted");
    EXPECT_REFUSED(handshake(client.get(), absent.get()), X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY,
                   "a certificate only in the trust bundle was trusted");

    std::string corrupt = dir.file("corrupt.crt");
    write_text(corrupt, read_text(dir.file("ca-bundle.trust.crt")) + corrupt_block);
    auto cut = roots_from({dir.file("tls-ca-bundle.pem")}, {}, "", {corrupt});
    CHECK(cut->failed == corrupt, "a trust bundle read in part was not noticed");
}

// The linked OpenSSL's own bundle is read besides the system's, once if it is the same file.
TEST(the_openssl_bundle_is_read_as_well) {
    temp_dir dir;
    pki p, q;
    write_pem(dir.file("system.pem"), {p.root.get()});
    write_pem(dir.file("own.pem"), {q.root.get()});
    std::string alias = dir.file("alias.pem");
    CHECK(symlink(dir.file("system.pem").c_str(), alias.c_str()) == 0, "could not link the bundle");

    auto both = roots_from({dir.file("system.pem")}, {}, dir.file("own.pem"));
    CHECK(sk_X509_num(both->certs.get()) == 2 && both->failed.empty(), "one of the two bundles was not read");
    auto same = roots_from({dir.file("system.pem")}, {}, alias);
    CHECK(sk_X509_num(same->certs.get()) == 1, "one bundle was read under two names");
    auto own_only = roots_from({dir.file("missing.pem")}, {}, dir.file("own.pem"));
    CHECK(count_with_key(own_only->certs.get(), q.root.get()) == 1, "OpenSSL's bundle alone was not read");
    auto missing = roots_from({dir.file("system.pem")}, {}, dir.file("missing.pem"));
    CHECK(sk_X509_num(missing->certs.get()) == 1 && missing->failed.empty(), "a missing bundle of OpenSSL's failed the read");
}

// A hash directory's certificates are found on lookup, and its rejections count though no lookup reads them.
TEST(hash_directories_are_trusted_and_their_rejections_count) {
    temp_dir dir;
    pki p, q;
    // Both roots are named `Test Root`, so they share a hash.
    write_pem(dir.file(hashed_name(p.root.get(), 0)), {p.root.get()});
    write_pem(dir.file(hashed_name(q.root.get(), 1)), {q.root.get()});
    cert_ptr old_root = rejected_copy(reissue(q.root_key.get()).get(), NID_server_auth);
    write_pem(dir.file(hashed_name(old_root.get())), {old_root.get()}, true);

    auto roots = roots_from({}, {dir.path});
    ctx_ptr client = system_client(*roots);
    ctx_ptr trusted = server_ctx(p), distrusted = server_ctx(q);
    EXPECT_OK(handshake(client.get(), trusted.get()), "a root in a hash directory was not found");
    EXPECT_REFUSED(handshake(client.get(), distrusted.get()), X509_V_ERR_CERT_REJECTED,
                   "a rejection in a hash directory was missed");
}

// Roots read in part do not enter the store: a rejection may be among what was not read.
TEST(failed_reads_add_nothing_to_the_store) {
    temp_dir dir, hashed;
    pki p, q;
    std::string bundle = dir.file("bundle.pem");
    write_pem(bundle, {p.root.get()});
    write_text(bundle, read_text(bundle) + corrupt_block);
    write_pem(hashed.file(hashed_name(q.root.get())), {q.root.get()});
    auto roots = roots_from({bundle}, {hashed.path});
    CHECK(roots->failed == bundle && sk_X509_num(roots->certs.get()) == 1 && roots->dirs.size() == 1,
          "the read is not the one this case is about");

    ctx_ptr client = bare_client({});
    X509_STORE * store = SSL_CTX_get_cert_store(client.get());
    std::string detail;
    CHECK(add_system_roots(client.get(), *roots, detail) == system_trust::failed, "a system store read in part did not fail");
    x509_stack_ptr certs(X509_STORE_get1_all_certs(store));
    CHECK(sk_X509_num(certs.get()) == 0, "certificates of a read that failed entered the store");
    CHECK(install_chain_verifier(client.get(), store, X509_TRUST_SSL_SERVER, false, nullptr), "install failed");
    ctx_ptr from_bundle = server_ctx(p), from_dir = server_ctx(q);
    EXPECT_REFUSED(handshake(client.get(), from_bundle.get()), X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY,
                   "a bundle read in part is trusted");
    EXPECT_REFUSED(handshake(client.get(), from_dir.get()), X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY,
                   "a hash directory of a read that failed is trusted");
}

// What the process is denied access to, and a path through a file, hold nothing; they are not failed reads.
TEST(denied_paths_are_absent) {
    if (geteuid() == 0) return;  // the superuser opens anything
    temp_dir dir;
    pki p;
    std::string hidden = dir.file("hidden.pem"), closed = dir.file("closed"), plain = dir.file("plain.pem");
    write_pem(hidden, {p.root.get()});
    write_pem(plain, {p.root.get()});
    CHECK(chmod(hidden.c_str(), 0) == 0 && mkdir(closed.c_str(), 0) == 0, "could not prepare the paths");

    ERR_set_mark();
    {
        system_roots roots;
        CHECK(read_pem_certs(&roots, hidden.c_str(), roots.certs.get()) == 0 && roots.failed.empty(), "a denied file is a failed read");
    }
    {
        system_roots roots;
        CHECK(!scan_hash_dir(&roots, closed.c_str()) && roots.failed.empty(), "a denied directory is a failed read");
    }
    {
        system_roots roots;
        CHECK(read_pem_certs(&roots, (plain + "/bundle.pem").c_str(), roots.certs.get()) == 0 && roots.failed.empty(),
              "a path through a file is a failed read");
    }
    {
        system_roots roots;
        CHECK(!scan_hash_dir(&roots, plain.c_str()) && roots.failed.empty(), "a file in place of a directory is a failed read");
    }
    ERR_pop_to_mark();
    chmod(closed.c_str(), 0700);
}

// A system may have hash directories and no bundle, or neither. With neither its roots are absent, which a
// caller with certificates of its own can go on from, unlike roots that are there and failed.
TEST(system_stores_need_a_certificate) {
    temp_dir dir;
    pki p;
    write_pem(dir.file(hashed_name(p.root.get())), {p.root.get()});

    system_roots dirs_only;
    dirs_only.dirs.push_back(dir.path);
    ctx_ptr client = system_client(dirs_only);
    ctx_ptr server = server_ctx(p);
    EXPECT_OK(handshake(client.get(), server.get()), "a hash directory alone was not used");

    system_roots none;
    ctx_ptr ctx(SSL_CTX_new(TLS_client_method()));
    std::string detail;
    X509_STORE * store = SSL_CTX_get_cert_store(ctx.get());
    X509_STORE_add_cert(store, p.root.get());
    CHECK(add_system_roots(ctx.get(), none, detail) == system_trust::absent && !detail.empty(),
          "an empty system store was not reported absent");
    x509_stack_ptr certs(X509_STORE_get1_all_certs(store));
    CHECK(sk_X509_num(certs.get()) == 1, "absent roots changed the store");

    system_roots unread;
    unread.note_failed("bundle.pem");
    CHECK(add_system_roots(ctx.get(), unread, detail) == system_trust::failed, "roots that could not be read passed for absent");

    // A hashed name alone does not make a directory a store.
    temp_dir hollow;
    write_text(hollow.file("0123abcd.0"), "");
    auto read = roots_from({}, {hollow.path});
    CHECK(read->failed.empty() && read->dirs.empty(), "a directory without a certificate counted, or failed the read");
    CHECK(add_system_roots(ctx.get(), *read, detail) == system_trust::absent, "a system without a certificate was not absent");
}


// The system's rejections apply to the peer's role only, and also when the system store is added after the
// verifier is installed.
TEST(system_rejections_apply_per_role_and_after_install) {
    temp_dir dir;
    pki p;
    write_pem(dir.file("0123abcd.0"), {rejected_copy(reissue(p.root_key.get()).get(), NID_client_auth).get()}, true);
    auto roots = roots_from({}, {dir.path});
    std::string detail;

    // A client verifying a server: a client-auth rejection does not apply.
    ctx_ptr client = bare_client({p.root.get()});
    CHECK(install_chain_verifier(client.get(), SSL_CTX_get_cert_store(client.get()), X509_TRUST_SSL_SERVER, false,
                                 nullptr), "install failed");
    CHECK(add_system_roots(client.get(), *roots, detail) == system_trust::used, "could not add the roots");
    ctx_ptr server = server_ctx(p);
    EXPECT_OK(handshake(client.get(), server.get()), "a client-auth rejection refused a server");

    // A server verifying a client: it does.
    ctx_ptr verifying = client_verifying_server(p, {p.root.get()}, false);
    CHECK(add_system_roots(verifying.get(), *roots, detail) == system_trust::used, "could not add the roots");
    ctx_ptr presenting = presenting_client(p.leaf.get(), p.leaf_key.get());
    outcome out = handshake(presenting.get(), verifying.get());
    CHECK(!out.completed && out.server_verify == X509_V_ERR_CERT_REJECTED, "a client-auth rejection did not refuse a client");
}

// NixOS's bundle lists a root twice: plainly, then in a block that trusts it for servers. The store keeps
// the first copy of a certificate, and a plain one is trusted for any use, so the order decides whether a
// client is verified, as it does for OpenSSL alone.
TEST(roots_listed_twice_are_trusted_as_openssl_trusts_them) {
    pki p;
    ctx_ptr server = server_ctx(p);
    ctx_ptr presenting = presenting_client(p.leaf.get(), p.leaf_key.get());
    cert_ptr for_servers = trusted_copy(p.root.get(), NID_server_auth);

    for (bool plain_first : {true, false}) {
        temp_dir dir;
        std::string bundle = dir.file("bundle.pem");
        if (plain_first) write_pem(bundle, {p.root.get()});
        write_pem(bundle, {for_servers.get()}, true);
        if (!plain_first) write_pem(bundle, {p.root.get()});
        auto roots = roots_from({bundle}, {});
        std::string detail;

        ctx_ptr client = system_client(*roots);
        EXPECT_OK(handshake(client.get(), server.get()), "a root trusted for servers refused a server");

        ctx_ptr alone = server_ctx(p);
        SSL_CTX_set_verify(alone.get(), SSL_VERIFY_PEER | SSL_VERIFY_FAIL_IF_NO_PEER_CERT, nullptr);
        CHECK(SSL_CTX_load_verify_file(alone.get(), bundle.c_str()) == 1, "OpenSSL could not read the bundle");
        outcome expected = handshake(presenting.get(), alone.get());
        CHECK(expected.completed == plain_first, "OpenSSL alone did not go by the first copy");

        ctx_ptr verifying = client_verifying_server(p, {}, false);
        CHECK(add_system_roots(verifying.get(), *roots, detail) == system_trust::used, "could not add the roots");
        outcome out = handshake(presenting.get(), verifying.get());
        CHECK(out.completed == expected.completed && out.server_verify == expected.server_verify,
              "a client was not verified as OpenSSL alone verifies it");
    }
}

#endif

// ---------------------------------------------------------------------------------------------------
// Allocation failures: `main` gives OpenSSL allocators that fail on demand. Wherever memory runs out, a
// chain that must be refused is refused, a chain reported verified has its verified chain and name, and a
// read of the system's certificates either notes its failure or has recorded every rejection.

static bool g_can_fail = false;  // the allocators are installed
static bool g_armed = false, g_fail_from = false;
static long g_allocations = 0, g_fail_at = -1, g_failures = 0;

static bool allocation_fails() {
    if (!g_armed) return false;
    long i = g_allocations++;
    bool fails = g_fail_from ? i >= g_fail_at : i == g_fail_at;
    g_failures += fails;
    return fails;
}

static void * failing_malloc(size_t n, char const *, int) { return allocation_fails() ? nullptr : std::malloc(n); }
static void * failing_realloc(void * p, size_t n, char const *, int) { return allocation_fails() ? nullptr : std::realloc(p, n); }
static void plain_free(void * p, char const *, int) { std::free(p); }

// Runs `attempt` with the allocation at each index failing, alone and then with every later one, until
// an attempt makes fewer allocations than that. `attempt` arms the allocators around what it tests and
// returns whether the outcome is acceptable.
template<typename F> static void with_each_allocation_failing(char const * what, F && attempt) {
    for (bool from : {false, true}) {
        for (long at = 0;; at++) {
            g_allocations = 0, g_failures = 0, g_fail_at = at, g_fail_from = from;
            bool acceptable = attempt();
            g_armed = false;
            if (g_failures == 0) break;
            if (!acceptable) {
                std::printf("FAIL %s: allocation %ld%s\n", what, at, from ? " and all later ones" : "");
                g_test_failures++;
                return;
            }
        }
    }
}

static int verify_chain_under_failure(X509_STORE_CTX * ctx, void * arg) {
    g_armed = true;
    int ok = verify_chain(ctx, arg);
    g_armed = false;
    return ok;
}

// A handshake whose verification runs with the allocators armed.
static outcome handshake_under_failure(SSL_CTX * client, SSL_CTX * server, std::function<void(SSL *)> const & prepare = {}) {
    SSL_CTX_set_cert_verify_callback(client, verify_chain_under_failure, SSL_CTX_get_ex_data(client, chain_verifier_index()));
    return handshake(client, server, "localhost", nullptr, prepare);
}

TEST(allocation_failures_fail_closed) {
    CHECK(g_can_fail, "the failing allocators could not be installed");
    if (!g_can_fail) return;
    pki p(true);
    ctx_ptr server = server_ctx(p);
    cert_ptr old_root = reissue(p.root_key.get());
    x509_stack_ptr given = stack({old_root.get()});
    cert_ptr rejected = rejected_copy(old_root.get(), NID_server_auth);
    auto refused = [](outcome const & out) { return !out.completed && out.client_verify != X509_V_OK; };
    auto whole = [](outcome const & out) {
        return out.completed ? out.client_verify == X509_V_OK && out.verified > 0 && out.peername == "localhost"
                             : out.client_verify != X509_V_OK;
    };

    with_each_allocation_failing("a trusted chain", [&] {
        ctx_ptr client = client_ctx({p.root.get()}, true);
        return whole(handshake_under_failure(client.get(), server.get()));
    });
    with_each_allocation_failing("a chain through a key the caller distrusts", [&] {
        ctx_ptr client = client_ctx({p.root.get()}, true, given.get());
        return refused(handshake_under_failure(client.get(), server.get()));
    });
    // The comparison of two encodings of one key allocates.
    key_ptr compressed(EVP_PKEY_dup(p.root_key.get()));
    EVP_PKEY_set_utf8_string_param(compressed.get(), OSSL_PKEY_PARAM_EC_POINT_CONVERSION_FORMAT, "compressed");
    x509_stack_ptr given_compressed = stack({reissue(compressed.get(), "Compressed").get()});
    with_each_allocation_failing("a chain through a key the caller distrusts in another encoding", [&] {
        ctx_ptr client = client_ctx({p.root.get()}, true, given_compressed.get());
        return refused(handshake_under_failure(client.get(), server.get()));
    });
    with_each_allocation_failing("a chain through a key the store rejects", [&] {
        ctx_ptr client = client_ctx({p.root.get(), rejected.get()}, true);
        return refused(handshake_under_failure(client.get(), server.get()));
    });
    // The record's key signs the intermediate, and is on no certificate of the chain.
    auto bare_root_key = with_dane({{2, 1, 0, key_der(p.root.get())}});
    with_each_allocation_failing("a chain under a DANE record's key the caller distrusts", [&] {
        ctx_ptr client = client_ctx({}, true, given.get());
        SSL_CTX_dane_enable(client.get());
        return refused(handshake_under_failure(client.get(), server.get(), bare_root_key));
    });
    with_each_allocation_failing("installing with distrust", [&] {
        ctx_ptr client = bare_client({p.root.get()});
        X509_STORE * store = SSL_CTX_get_cert_store(client.get());
        ERR_clear_error();
        ERR_raise(ERR_LIB_USER, 5);
        unsigned long marker = ERR_peek_last_error();
        g_armed = true;
        bool installed = install_chain_verifier(client.get(), store, X509_TRUST_SSL_SERVER, true, given.get());
        g_armed = false;
        // A failed install may report its cause; one that succeeded leaves the caller's errors alone.
        bool kept = !installed || (ERR_peek_error() == marker && ERR_peek_last_error() == marker);
        ERR_clear_error();
        return kept && (!installed || refused(handshake(client.get(), server.get())));
    });

#if defined(__APPLE__) || defined(LEAN_WINDOWS)
    platform_answers accepting({p.leaf.get(), p.inter.get(), p.root.get()});
    with_each_allocation_failing("a chain the platform accepts", [&] {
        ctx_ptr client = client_ctx({}, true);
        return whole(handshake_under_failure(client.get(), server.get()));
    });
    with_each_allocation_failing("a chain the platform accepted before", [&] {
        ctx_ptr client = client_ctx({}, true);
        plant_verdict(client.get(), {p.leaf.get(), p.inter.get()}, {p.leaf.get(), p.inter.get(), p.root.get()}, {"localhost"});
        return whole(handshake_under_failure(client.get(), server.get()));
    });
    with_each_allocation_failing("a platform chain through a key the caller distrusts", [&] {
        ctx_ptr client = client_ctx({}, true, given.get());
        return refused(handshake_under_failure(client.get(), server.get()));
    });
    with_each_allocation_failing("a platform chain through a key the store rejects", [&] {
        ctx_ptr client = client_ctx({rejected.get()}, true);
        return refused(handshake_under_failure(client.get(), server.get()));
    });
#else
    temp_dir dir;
    write_pem(dir.file("bundle.pem"), {p.root.get(), rejected.get()}, true);
    write_pem(dir.file("0123abcd.0"), {p.root.get(), rejected.get()}, true);
    auto read_whole = [&](system_roots const & roots) {
        return !roots.failed.empty() || count_with_key(roots.rejected.get(), p.root.get()) == 1;
    };
    with_each_allocation_failing("reading a bundle with a rejection", [&] {
        system_roots roots;
        ERR_set_mark();
        g_armed = true;
        read_pem_certs(&roots, dir.file("bundle.pem").c_str(), roots.certs.get());
        g_armed = false;
        ERR_pop_to_mark();
        return read_whole(roots);
    });
    with_each_allocation_failing("scanning a hash directory with a rejection", [&] {
        system_roots roots;
        ERR_set_mark();
        g_armed = true;
        scan_hash_dir(&roots, dir.path.c_str());
        g_armed = false;
        ERR_pop_to_mark();
        return read_whole(roots);
    });
    // With `used`, every root of the bundle and of the hash directory is trusted.
    temp_dir hashed;
    pki q;
    ctx_ptr from_dir = server_ctx(q);
    write_pem(hashed.file(hashed_name(q.root.get())), {q.root.get()});
    write_pem(dir.file("plain.pem"), {p.root.get()});
    with_each_allocation_failing("adding the system's roots", [&] {
        auto roots = roots_from({dir.file("plain.pem")}, {hashed.path});
        ctx_ptr client = bare_client({});
        X509_STORE * store = SSL_CTX_get_cert_store(client.get());
        std::string detail;
        g_armed = true;
        system_trust added = add_system_roots(client.get(), *roots, detail);
        g_armed = false;
        // Not `absent`, which would let a caller go on with a store that holds some of the roots.
        if (added != system_trust::used) return added == system_trust::failed;
        if (!install_chain_verifier(client.get(), store, X509_TRUST_SSL_SERVER, false, nullptr)) return true;
        outcome a = handshake(client.get(), server.get()), b = handshake(client.get(), from_dir.get());
        return a.completed && a.client_verify == X509_V_OK && b.completed && b.client_verify == X509_V_OK;
    });
    with_each_allocation_failing("adding the system's roots with a rejection", [&] {
        auto roots = roots_from({dir.file("bundle.pem")}, {});
        ctx_ptr client = bare_client({p.root.get()});
        X509_STORE * store = SSL_CTX_get_cert_store(client.get());
        std::string detail;
        g_armed = true;
        system_trust added = add_system_roots(client.get(), *roots, detail);
        g_armed = false;
        if (added != system_trust::used) return added == system_trust::failed;
        if (!install_chain_verifier(client.get(), store, X509_TRUST_SSL_SERVER, false, nullptr)) return true;
        return refused(handshake(client.get(), server.get()));
    });
#endif
}

int main(int argc, char ** argv) {
    // Before OpenSSL allocates anything, or it keeps its own allocators.
    g_can_fail = CRYPTO_set_mem_functions(failing_malloc, failing_realloc, plain_free) == 1;
#if defined(__APPLE__)
    // Some tests call past `platform_chain`, which loads them.
    CHECK(load_frameworks(), "the frameworks could not be loaded");
#endif
    bool ran = false;
    for (test_case const & t : tests()) {
        if (argc > 1 && std::strcmp(argv[1], t.name) != 0) continue;
        int before = g_test_failures;
        t.run();
        std::printf("%s %s\n", g_test_failures == before ? "ok" : "FAILED", t.name);
        ran = true;
    }
    if (!ran) {
        std::printf("unknown test %s\n", argv[1]);
        return 2;
    }
    return g_test_failures == 0 ? 0 : 1;
}
