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
* A chain the platform accepts (planted in the verdict cache, as no offline chain reaches a system root)
  is verified again by OpenSSL: names, validity, purpose, key strength and distrust.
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
#include "runtime/openssl/trust_store/verifier.cpp"

#include <openssl/bn.h>
#include <openssl/err.h>
#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/param_build.h>
#include <openssl/pem.h>
#include <openssl/ssl.h>
#include <openssl/x509v3.h>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <thread>
#include <vector>

#if !defined(LEAN_WINDOWS)
#include <fcntl.h>
#include <sys/resource.h>
#include <unistd.h>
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
    add_ext(cert.get(), signer, NID_basic_constraints, ca ? "critical,CA:TRUE" : "critical,CA:FALSE");
    add_ext(cert.get(), signer, NID_key_usage, ca ? "critical,keyCertSign,cRLSign" : "critical,digitalSignature");
    if (!ca) {
        add_ext(cert.get(), signer, NID_ext_key_usage, opts.eku);
        std::string name = std::strchr(opts.san, ':') != nullptr ? opts.san : std::string("DNS:") + opts.san;
        add_ext(cert.get(), signer, NID_subject_alt_name, name.c_str());
    }

    X509_sign(cert.get(), issuer_key != nullptr ? issuer_key : key, EVP_sha256());
    return cert;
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

// A client trusting `roots`, with the chain verifier installed.
static ctx_ptr client_ctx(std::initializer_list<X509 *> roots, bool platform, STACK_OF(X509) * given = nullptr,
                          int mode = SSL_VERIFY_PEER) {
    ctx_ptr ctx(SSL_CTX_new(TLS_client_method()));
    SSL_CTX_set_verify(ctx.get(), mode, nullptr);
    X509_STORE * store = SSL_CTX_get_cert_store(ctx.get());
    for (X509 * root : roots) X509_STORE_add_cert(store, root);
    CHECK(install_chain_verifier(ctx.get(), store, X509_TRUST_SSL_SERVER, platform, given), "install failed");
    return ctx;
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
    unsigned long queued;  // an error left on the thread's queue
};

// A handshake between fresh sessions of the two contexts over a BIO pair, the client expecting `host`
// (or the IP address `ip`; with neither, the names the client's context expects).
static outcome handshake(SSL_CTX * client, SSL_CTX * server, char const * host = "localhost",
                         char const * ip = nullptr) {
    SSL * c = SSL_new(client);
    SSL * s = SSL_new(server);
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

    bool done[2] = {false, false}, failed = false;
    SSL * sides[2] = {c, s};
    for (int round = 0; round < 64 && !failed && !(done[0] && done[1]); round++) {
        for (int i = 0; i < 2 && !failed; i++) {
            if (done[i]) continue;
            int r = SSL_do_handshake(sides[i]);
            int e = r == 1 ? SSL_ERROR_NONE : SSL_get_error(sides[i], r);
            done[i] = r == 1;
            failed = e != SSL_ERROR_NONE && e != SSL_ERROR_WANT_READ && e != SSL_ERROR_WANT_WRITE;
        }
    }

    char const * peer = SSL_get0_peername(c);
    outcome out{done[0] && done[1], SSL_get_verify_result(c), SSL_get_verify_result(s), peer != nullptr ? peer : "",
                sk_X509_num(SSL_get0_verified_chain(c)), ERR_peek_error()};
    SSL_free(c);
    SSL_free(s);
    ERR_clear_error();
    return out;
}

// Also that no error is left queued, which libssl would read as the next call's failure.
#define EXPECT_OK(out, what) CHECK((out).completed && (out).client_verify == X509_V_OK && (out).queued == 0, what)
#define EXPECT_REFUSED(out, code, what) CHECK(!(out).completed && (out).client_verify == (code), what)

#if defined(__APPLE__) || defined(LEAN_WINDOWS)
// Records in `ctx`'s verdict cache that the platform built `chain` (leaf first) for a peer sending `sent`
// and expected as `host` (null for a peer expected at an address), `age` ago.
static void plant_verdict(SSL_CTX * ctx, std::initializer_list<X509 *> sent, std::initializer_list<X509 *> chain,
                          char const * host, std::chrono::steady_clock::duration age = {}) {
    auto * verifier = static_cast<chain_verifier *>(SSL_CTX_get_ex_data(ctx, chain_verifier_index()));
    std::unique_ptr<X509_VERIFY_PARAM, released_by<X509_VERIFY_PARAM_free>> param(X509_VERIFY_PARAM_new());
    if (host != nullptr) X509_VERIFY_PARAM_set1_host(param.get(), host, 0);
    std::string key;
    CHECK(verifier != nullptr && verdict_key(stack(sent).get(), param.get(), &key), "could not plant a verdict");
    if (verifier != nullptr) verifier->verdicts[key] = platform_verdict{stack(chain), std::chrono::steady_clock::now() - age};
}
#endif

#if !defined(LEAN_WINDOWS)
// A fresh directory under the system's temporary directory, removed with its files.
struct temp_dir {
    std::string path;
    temp_dir() {
        char tmpl[] = "/tmp/lean-trust-XXXXXX";
        path = mkdtemp(tmpl);
    }
    ~temp_dir() { std::system(("rm -rf '" + path + "'").c_str()); }
    std::string file(char const * name) const { return path + "/" + name; }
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

TEST(push_ref_takes_a_reference) {
    key_ptr key = ec_key();
    X509 * cert = reissue(key.get()).release();
    stack({cert});  // freed at once; a missing up-ref shows as a use after free below
    CHECK(X509_get_subject_name(cert) != nullptr, "certificate unusable after the stack was freed");
    X509_free(cert);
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
    write_pem(dir.file(hashed_name(p.root.get(), 0).c_str()), {p.root.get()});
    write_pem(dir.file(hashed_name(old_root.get(), 1).c_str()), {rejected_copy(old_root.get(), NID_server_auth).get()}, true);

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
// When the platform cannot judge the chain at all, OpenSSL's reason stands.
TEST(platform_failure_keeps_the_store_reason) {
    // Not UTF-8, so no policy of Apple's can name it. OpenSSL 4 takes DNS names only, so there no such
    // name reaches the platform.
    char const * host = "\xff.example";
    std::unique_ptr<X509_VERIFY_PARAM, released_by<X509_VERIFY_PARAM_free>> param(X509_VERIFY_PARAM_new());
    if (X509_VERIFY_PARAM_set1_host(param.get(), host, 0) != 1) return;

    pki p;
    ctx_ptr server = server_ctx(p);
    ctx_ptr client = client_ctx({}, true);
    // Where the name cannot be read the policy is given none, and the platform refuses the chain itself.
    outcome out = handshake(client.get(), server.get(), host);
    EXPECT_REFUSED(out, host_names_readable() ? X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY : X509_V_ERR_CERT_UNTRUSTED,
                   "the store's reason was lost");
}
#endif

#if defined(__APPLE__)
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

    ctx_ptr server = server_ctx(p.leaf.get(), p.leaf_key.get(), {odd.get()});
    ctx_ptr client = client_ctx({}, true);
    EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_UNTRUSTED,
                   "the platform did not judge a chain sent with a certificate it cannot parse");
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
    CHECK(policy_name({}, "192.0.2.7").empty(), "the policy names an address");
    CHECK(policy_name({}).empty(), "the policy names a peer that has no name");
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

    EXPECT_REFUSED(handshake(client.get(), named.get(), "example.org"), X509_V_ERR_HOSTNAME_MISMATCH,
                   "a certificate for another name was accepted");
    EXPECT_OK(handshake(client.get(), addressed.get(), nullptr, "127.0.0.1"), "a certificate for the peer's IP was refused");
    EXPECT_REFUSED(handshake(client.get(), named.get(), nullptr, "127.0.0.1"), X509_V_ERR_IP_ADDRESS_MISMATCH,
                   "a certificate without the peer's IP was accepted");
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
    plant_verdict(client.get(), {p.leaf.get()}, {p.leaf.get(), p.root.get()}, "localhost");
    outcome out = handshake(client.get(), server.get());
    EXPECT_OK(out, "a chain the platform accepted was refused");
    CHECK(out.peername == "localhost", "the matched name was not recorded");
    CHECK(out.verified == 2, "the verified chain is not the platform's");

    // The verdict is for the name the platform checked.
    plant_verdict(client.get(), {p.leaf.get()}, {p.leaf.get(), p.root.get()}, "example.org");
    EXPECT_REFUSED(handshake(client.get(), server.get(), "example.org"), X509_V_ERR_HOSTNAME_MISMATCH,
                   "OpenSSL did not check the name along the platform's chain");

    // An anchor the platform trusts below the root.
    pki q(true);
    ctx_ptr inter_server = server_ctx(q);
    ctx_ptr inter_client = client_ctx({}, true);
    plant_verdict(inter_client.get(), {q.leaf.get(), q.inter.get()}, {q.leaf.get(), q.inter.get()}, "localhost");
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
        plant_verdict(client.get(), {p.leaf.get()}, {p.leaf.get(), p.root.get()}, "localhost");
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
            ctx_ptr ctx = client_ctx(through_platform ? std::initializer_list<X509 *>{} : std::initializer_list<X509 *>{p.root.get()}, true);
            if (through_platform) plant_verdict(ctx.get(), {leaf, p.inter.get()}, {leaf, p.inter.get(), p.root.get()}, host);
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

    std::string key;
    CHECK(verdict_key(stack({p.leaf.get()}).get(), param, &key), "no key");
    auto * verifier = static_cast<chain_verifier *>(SSL_CTX_get_ex_data(client.get(), chain_verifier_index()));
    verifier->verdicts[key] = platform_verdict{stack({p.leaf.get(), p.root.get()}), std::chrono::steady_clock::now()};

    outcome out = handshake(client.get(), server.get(), nullptr);
    EXPECT_OK(out, "a verdict for several names was not used");
    CHECK(out.peername == "localhost", "the matching name was not recorded");
    if (host_names_readable()) {
        EXPECT_REFUSED(handshake(client.get(), server.get(), "localhost"), X509_V_ERR_CERT_UNTRUSTED,
                       "a verdict for several names was reused for one");
    }
}

TEST(platform_chains_through_distrusted_keys_are_refused) {
    pki p;
    ctx_ptr server = server_ctx(p);
    cert_ptr old_root = reissue(p.root_key.get());

    x509_stack_ptr given = stack({old_root.get()});
    ctx_ptr wary = client_ctx({}, true, given.get());
    plant_verdict(wary.get(), {p.leaf.get()}, {p.leaf.get(), p.root.get()}, "localhost");
    EXPECT_REFUSED(handshake(wary.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                   "the platform's chain through a distrusted key was accepted");

    cert_ptr rejected = rejected_copy(old_root.get(), NID_server_auth);
    ctx_ptr rejecting = client_ctx({rejected.get()}, true);
    plant_verdict(rejecting.get(), {p.leaf.get()}, {p.leaf.get(), p.root.get()}, "localhost");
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
    plant_verdict(by_name.get(), {leaf.get()}, {leaf.get(), p.root.get()}, "localhost");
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
    plant_verdict(by_ip.get(), {leaf.get()}, {leaf.get(), p.root.get()}, nullptr);
    EXPECT_OK(handshake(by_ip.get(), server.get(), nullptr, "127.0.0.1"), "a verdict for an address was not reused");
    EXPECT_OK(handshake(by_ip.get(), server.get(), nullptr, "127.0.0.2"),
              "a verdict was not reused for another address the certificate covers");
    EXPECT_REFUSED(handshake(by_ip.get(), server.get(), nullptr, "127.0.0.3"), X509_V_ERR_IP_ADDRESS_MISMATCH,
                   "an address the certificate does not cover was accepted");
    if (host_names_readable()) {
        EXPECT_REFUSED(handshake(by_ip.get(), server.get()), X509_V_ERR_CERT_UNTRUSTED,
                       "a verdict for an address was reused for a name");
    }

    ctx_ptr stale = client_ctx({}, true);
    plant_verdict(stale.get(), {leaf.get()}, {leaf.get(), p.root.get()}, "localhost", std::chrono::minutes(6));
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

TEST(concurrent_handshakes_share_the_verdicts) {
    pki p, q;
    ctx_ptr accepted = server_ctx(p), refused = server_ctx(q);
    ctx_ptr client = client_ctx({}, true);
    plant_verdict(client.get(), {p.leaf.get()}, {p.leaf.get(), p.root.get()}, "localhost");

    std::atomic<int> wrong{0};
    std::vector<std::thread> threads;
    for (int t = 0; t < 8; t++) {
        threads.emplace_back([&] {
            for (int i = 0; i < 10; i++) {
                if (handshake(client.get(), accepted.get()).client_verify != X509_V_OK) wrong++;
                if (handshake(client.get(), refused.get()).client_verify != X509_V_ERR_CERT_UNTRUSTED) wrong++;
            }
        });
    }
    for (std::thread & t : threads) t.join();
    CHECK(wrong == 0, "a concurrent handshake got the wrong verdict");
}

#endif

// ---------------------------------------------------------------------------------------------------
// Every combination of the peer's role, what it sends, what the store holds (plain or rejected, in either
// order), what the caller distrusts, partial chains and the platform's verdict, against a model: OpenSSL's
// own verdict, then the verifier's rules on top. A chain the store builds is refused with
// `X509_V_ERR_CERT_REJECTED` if it goes through a distrusted key (the caller's, or one the store holds
// rejected for the peer's role); a server chain the store cannot build goes to the platform, whose chain
// is held to the same distrust.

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
        x509_stack_ptr platform_chain = planted == 1 ? stack({p.leaf.get(), p.inter.get(), p.root.get()})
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
            if (rejected_for(sk_X509_value(held.get(), i), trust)) push_ref(distrusted.get(), sk_X509_value(held.get(), i));
        }
        auto verdict = [&](STACK_OF(X509) * chain) {
            return chain_has_distrusted(distrusted.get(), chain) ? X509_V_ERR_CERT_REJECTED : X509_V_OK;
        };

        long expected = store_error;
        if (built) {
            expected = verdict(X509_STORE_CTX_get0_chain(check.get()));
        } else if (platform && has_platform && !client_role) {
#if defined(__APPLE__) || defined(LEAN_WINDOWS)
            expected = planted != 0 ? verdict(platform_chain.get()) : untrusted_by_platform(store_error);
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
            verifying.reset(SSL_CTX_new(TLS_client_method()));
            SSL_CTX_set_verify(verifying.get(), SSL_VERIFY_PEER, nullptr);
            presenting = sends_inter ? server_ctx(p) : server_ctx(p.leaf.get(), p.leaf_key.get());
        }
        fill(SSL_CTX_get_cert_store(verifying.get()));
        install_chain_verifier(verifying.get(), SSL_CTX_get_cert_store(verifying.get()), trust, platform, given.get());
#if defined(__APPLE__) || defined(LEAN_WINDOWS)
        if (planted != 0) {
            // Whichever candidates the store's partial chain leaves.
            X509 * l = p.leaf.get(), * i = p.inter.get(), * r = p.root.get();
            for (auto const & sent_certs : {stack({l}), stack({l, i}), stack({l, i, i}), stack({l, i, r}), stack({l, i, i, r})}) {
                std::string key;
                std::unique_ptr<X509_VERIFY_PARAM, released_by<X509_VERIFY_PARAM_free>> param(X509_VERIFY_PARAM_new());
                X509_VERIFY_PARAM_set1_host(param.get(), "localhost", 0);
                verdict_key(sent_certs.get(), param.get(), &key);
                auto * verifier = static_cast<chain_verifier *>(SSL_CTX_get_ex_data(verifying.get(), chain_verifier_index()));
                verifier->verdicts[key] = platform_verdict{x509_stack_ptr(X509_chain_up_ref(platform_chain.get())),
                                                           std::chrono::steady_clock::now()};
            }
        }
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

// Reading a certificate's trust for the first time can queue an error: here, for a repeated extension.
TEST(installing_keeps_the_error_queue) {
    key_ptr key = ec_key();
    cert_ptr odd = reissue(key.get(), "Odd");
    add_ext(odd.get(), odd.get(), NID_subject_key_identifier, "hash");
    X509_sign(odd.get(), key.get(), EVP_sha256());

    ctx_ptr ctx(SSL_CTX_new(TLS_client_method()));
    X509_STORE * store = SSL_CTX_get_cert_store(ctx.get());
    X509_STORE_add_cert(store, odd.get());
    ERR_clear_error();
    ERR_raise(ERR_LIB_USER, 5);
    unsigned long marker = ERR_peek_last_error();
    CHECK(install_chain_verifier(ctx.get(), store, X509_TRUST_SSL_SERVER, false, nullptr), "install failed");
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
    SSL_free(early);
    EXPECT_OK(handshake(client.get(), server.get()), "the first verifier's distrust still applies");
}

TEST(concurrent_handshakes_share_a_verifier) {
    pki p, q;
    cert_ptr old_root = reissue(p.root_key.get());
    x509_stack_ptr given = stack({old_root.get()});
    ctx_ptr client = client_ctx({p.root.get(), q.root.get()}, true, given.get());
    ctx_ptr refused = server_ctx(p), accepted = server_ctx(q);

    std::atomic<int> wrong{0};
    std::vector<std::thread> threads;
    for (int t = 0; t < 8; t++) {
        threads.emplace_back([&] {
            for (int i = 0; i < 20; i++) {
                if (handshake(client.get(), refused.get()).completed) wrong++;
                if (!handshake(client.get(), accepted.get()).completed) wrong++;
            }
        });
    }
    for (std::thread & t : threads) t.join();
    CHECK(wrong == 0, "a concurrent handshake got the wrong verdict");
}

// ---------------------------------------------------------------------------------------------------
// The system's trust store.

// The first use, which reads the system's certificates, from several threads at once.
TEST(system_trust_store_first_use_is_shared) {
    std::vector<ctx_ptr> ctxs;
    for (int t = 0; t < 8; t++) ctxs.emplace_back(SSL_CTX_new(TLS_client_method()));
    std::atomic<int> succeeded{0};
    std::vector<std::thread> threads;
    for (ctx_ptr & ctx : ctxs) {
        threads.emplace_back([&] {
            std::string detail;
            succeeded += use_system_trust_store(ctx.get(), &detail) == system_trust::used;
        });
    }
    for (std::thread & t : threads) t.join();
    CHECK(succeeded == 0 || succeeded == 8, "threads got different answers");
    if (has_platform) CHECK(succeeded == 8, "the platform's store was refused");
}

TEST(system_trust_store_adds_to_the_store) {
    pki p;
    ctx_ptr client(SSL_CTX_new(TLS_client_method()));
    SSL_CTX_set_verify(client.get(), SSL_VERIFY_PEER, nullptr);
    X509_STORE * store = SSL_CTX_get_cert_store(client.get());
    X509_STORE_add_cert(store, p.root.get());

    ERR_clear_error();
    ERR_raise(ERR_LIB_USER, 7);
    unsigned long marker = ERR_peek_last_error();
    std::string detail;
    bool ok = use_system_trust_store(client.get(), &detail) == system_trust::used;
    CHECK(ERR_peek_error() == marker && ERR_peek_last_error() == marker, "the error queue changed");
    ERR_clear_error();
    CHECK(ok || !detail.empty(), "failed without saying why");

    x509_stack_ptr certs(X509_STORE_get1_all_certs(store));
    if (has_platform) CHECK(ok && sk_X509_num(certs.get()) == 1, "loaded certificates where the platform decides");

    // Again on the same context: nothing changes.
    int count = sk_X509_num(certs.get());
    CHECK((use_system_trust_store(client.get(), &detail) == system_trust::used) == ok, "a second call answered differently");
    certs.reset(X509_STORE_get1_all_certs(store));
    CHECK(sk_X509_num(certs.get()) == count, "a second call changed the store");

    CHECK(install_chain_verifier(client.get(), store, X509_TRUST_SSL_SERVER, ok, nullptr), "install failed");
    ctx_ptr server = server_ctx(p);
    EXPECT_OK(handshake(client.get(), server.get()), "the caller's CA stopped verifying");
}

TEST(system_roots_are_read_once) {
    ctx_ptr a(SSL_CTX_new(TLS_client_method())), b(SSL_CTX_new(TLS_client_method()));
    std::string detail;
    CHECK(use_system_trust_store(a.get(), &detail) == use_system_trust_store(b.get(), &detail),
          "two contexts got different answers");

    // The very same objects: the second context parsed nothing.
    x509_stack_ptr certs_a(X509_STORE_get1_all_certs(SSL_CTX_get_cert_store(a.get())));
    x509_stack_ptr certs_b(X509_STORE_get1_all_certs(SSL_CTX_get_cert_store(b.get())));
    bool shared = sk_X509_num(certs_a.get()) == sk_X509_num(certs_b.get());
    for (int i = 0; shared && i < sk_X509_num(certs_b.get()); i++) {
        int j = sk_X509_find(certs_a.get(), sk_X509_value(certs_b.get(), i));
        shared = j >= 0 && sk_X509_value(certs_a.get(), j) == sk_X509_value(certs_b.get(), i);
    }
    CHECK(shared, "the system certificates were parsed again for the second context");
}

TEST(system_rejections_are_recorded) {
    ctx_ptr ctx(SSL_CTX_new(TLS_client_method()));
    CHECK(system_rejections(ctx.get()) == nullptr, "rejections recorded before the system store was used");
    std::string detail;
    use_system_trust_store(ctx.get(), &detail);
    if (has_platform) {
        CHECK(system_rejections(ctx.get()) == nullptr, "rejections recorded where the platform decides");
    } else {
        // Also when the system's store cannot be used.
        CHECK(system_rejections(ctx.get()) != nullptr, "the system's rejections were not recorded");
    }
}

#if !defined(__APPLE__) && !defined(LEAN_WINDOWS)

static system_roots no_roots() {
    return system_roots{x509_stack_ptr(sk_X509_new_null()), x509_stack_ptr(sk_X509_new_null()), {}, {}};
}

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
    system_roots roots = no_roots();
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

    system_roots roots = no_roots();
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

// The roots `read_system_roots` finds in `files` and `dirs`, besides the OpenSSL build's own defaults.
static std::unique_ptr<system_roots> roots_from(std::vector<std::string> const & files,
                                                std::vector<std::string> const & dirs) {
    ERR_set_mark();
    std::unique_ptr<system_roots> roots(read_system_roots(files, dirs));
    ERR_pop_to_mark();
    return roots;
}

// A client trusting `roots` as the system's, after its own `cas`, with the chain verifier installed.
static ctx_ptr system_client(system_roots const & roots, std::initializer_list<X509 *> cas = {}) {
    ctx_ptr ctx(SSL_CTX_new(TLS_client_method()));
    SSL_CTX_set_verify(ctx.get(), SSL_VERIFY_PEER, nullptr);
    X509_STORE * store = SSL_CTX_get_cert_store(ctx.get());
    for (X509 * ca : cas) X509_STORE_add_cert(store, ca);
    std::string detail;
    CHECK(add_system_roots(ctx.get(), roots, &detail) == system_trust::used, "could not add the roots");
    CHECK(install_chain_verifier(ctx.get(), store, X509_TRUST_SSL_SERVER, false, nullptr), "install failed");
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
    write_text(corrupt, "-----BEGIN CERTIFICATE-----\n!!!!\n-----END CERTIFICATE-----\n" + text);

    // OpenSSL takes a line that starts with a NUL byte for the end of the file.
    std::string nul = dir.file("nul.pem");
    size_t second = text.find("-----BEGIN", 1);
    write_text(nul, text.substr(0, second) + std::string(1, '\0') + "\n" + text.substr(second));

    for (std::string const & path : {truncated, corrupt, nul}) {
        auto roots = roots_from({path}, {});
        CHECK(roots->failed == path, "a read that stopped short was not noticed");
        ctx_ptr ctx(SSL_CTX_new(TLS_client_method()));
        std::string detail;
        CHECK(add_system_roots(ctx.get(), *roots, &detail) == system_trust::failed, "a system store read in part did not fail");
        CHECK(detail.find(path) != std::string::npos, "the failure does not name the file");
    }

    // A block without data makes OpenSSL return without queuing an error. The verdict must not depend on
    // what the queue held before.
    std::string hollow = "-----BEGIN CERTIFICATE-----\n-----END CERTIFICATE-----\n";
    std::string hollow_mid = dir.file("hollow-mid.pem"), hollow_end = dir.file("hollow-end.pem");
    write_text(hollow_mid, text.substr(0, second) + hollow + text.substr(second));
    write_text(hollow_end, text + hollow);
    for (std::string const & path : {hollow_mid, hollow_end}) {
        for (bool queued : {false, true}) {
            system_roots roots = no_roots();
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
    write_text(late, read_text(late) + "-----BEGIN CERTIFICATE-----\n!!!!\n-----END CERTIFICATE-----\n");
    auto partial = roots_from({late}, {});
    ctx_ptr client(SSL_CTX_new(TLS_client_method()));
    SSL_CTX_set_verify(client.get(), SSL_VERIFY_PEER, nullptr);
    X509_STORE * store = SSL_CTX_get_cert_store(client.get());
    X509_STORE_add_cert(store, p.root.get());
    std::string detail;
    CHECK(add_system_roots(client.get(), *partial, &detail) == system_trust::failed, "a system store read in part did not fail");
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
    std::unique_ptr<system_roots> roots(read_system_roots({dir.file("00001000.0")}, {dir.path}));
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
    system_roots read = no_roots(), scanned = no_roots();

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
    std::string detail;

    ctx_ptr starved(SSL_CTX_new(TLS_client_method()));
    system_trust answer;
    {
        no_descriptors famine;
        answer = use_roots(&cache, {bundle}, {}, starved.get(), &detail);
    }
    CHECK(answer == system_trust::failed && cache.kept == nullptr, "a read made without file descriptors did not fail");
    CHECK(detail.find(bundle) != std::string::npos, "the failure does not name the file");

    ctx_ptr first(SSL_CTX_new(TLS_client_method()));
    CHECK(use_roots(&cache, {bundle}, {}, first.get(), &detail) == system_trust::used, "the read was not made again");
    system_roots const * kept = cache.kept;
    CHECK(kept != nullptr, "a read that can be used was not kept");

    // The file is gone, so only what was kept answers.
    std::remove(bundle.c_str());
    ctx_ptr second(SSL_CTX_new(TLS_client_method()));
    CHECK(use_roots(&cache, {bundle}, {}, second.get(), &detail) == system_trust::used && cache.kept == kept, "the kept read was not used");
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
    write_text(bundle, sound + "-----BEGIN CERTIFICATE-----\n!!!!\n-----END CERTIFICATE-----\n");
    system_roots_cache cache;
    std::string detail;

    ctx_ptr client(SSL_CTX_new(TLS_client_method()));
    SSL_CTX_set_verify(client.get(), SSL_VERIFY_PEER, nullptr);
    X509_STORE * store = SSL_CTX_get_cert_store(client.get());
    X509_STORE_add_cert(store, p.root.get());
    CHECK(use_roots(&cache, {bundle}, {}, client.get(), &detail) == system_trust::failed && cache.kept == nullptr,
          "a corrupt bundle did not fail");
    CHECK(sk_X509_num(system_rejections(client.get())) == 1, "the rejection read before the failure was not recorded");
    CHECK(install_chain_verifier(client.get(), store, X509_TRUST_SSL_SERVER, false, nullptr), "install failed");
    ctx_ptr server = server_ctx(p);
    EXPECT_REFUSED(handshake(client.get(), server.get()), X509_V_ERR_CERT_REJECTED,
                   "a rejection was lost with the read that held it");

    // The bundle is repaired: the next call uses it, and a second call on a context replaces its record.
    write_text(bundle, sound);
    CHECK(use_roots(&cache, {bundle}, {}, client.get(), &detail) == system_trust::used && cache.kept != nullptr,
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

// A hash directory's certificates are found on lookup, and its rejections count though no lookup reads them.
TEST(hash_directories_are_trusted_and_their_rejections_count) {
    temp_dir dir;
    pki p, q;
    // Both roots are named `Test Root`, so they share a hash.
    write_pem(dir.file(hashed_name(p.root.get(), 0).c_str()), {p.root.get()});
    write_pem(dir.file(hashed_name(q.root.get(), 1).c_str()), {q.root.get()});
    cert_ptr old_root = rejected_copy(reissue(q.root_key.get()).get(), NID_server_auth);
    write_pem(dir.file(hashed_name(old_root.get()).c_str()), {old_root.get()}, true);

    auto roots = roots_from({}, {dir.path});
    ctx_ptr client = system_client(*roots);
    ctx_ptr trusted = server_ctx(p), distrusted = server_ctx(q);
    EXPECT_OK(handshake(client.get(), trusted.get()), "a root in a hash directory was not found");
    EXPECT_REFUSED(handshake(client.get(), distrusted.get()), X509_V_ERR_CERT_REJECTED,
                   "a rejection in a hash directory was missed");
}

// A system may have hash directories and no bundle, or neither. With neither its roots are absent, which a
// caller with certificates of its own can go on from, unlike roots that are there and failed.
TEST(system_stores_need_a_certificate) {
    temp_dir dir;
    pki p;
    write_pem(dir.file(hashed_name(p.root.get()).c_str()), {p.root.get()});

    system_roots dirs_only = no_roots();
    dirs_only.dirs.push_back(dir.path);
    ctx_ptr client = system_client(dirs_only);
    ctx_ptr server = server_ctx(p);
    EXPECT_OK(handshake(client.get(), server.get()), "a hash directory alone was not used");

    system_roots none = no_roots();
    ctx_ptr ctx(SSL_CTX_new(TLS_client_method()));
    std::string detail;
    X509_STORE * store = SSL_CTX_get_cert_store(ctx.get());
    X509_STORE_add_cert(store, p.root.get());
    CHECK(add_system_roots(ctx.get(), none, &detail) == system_trust::absent && !detail.empty(),
          "an empty system store was not reported absent");
    x509_stack_ptr certs(X509_STORE_get1_all_certs(store));
    CHECK(sk_X509_num(certs.get()) == 1, "absent roots changed the store");

    system_roots unread = no_roots();
    unread.note_failed("bundle.pem");
    CHECK(add_system_roots(ctx.get(), unread, &detail) == system_trust::failed, "roots that could not be read passed for absent");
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
    ctx_ptr client(SSL_CTX_new(TLS_client_method()));
    SSL_CTX_set_verify(client.get(), SSL_VERIFY_PEER, nullptr);
    X509_STORE_add_cert(SSL_CTX_get_cert_store(client.get()), p.root.get());
    CHECK(install_chain_verifier(client.get(), SSL_CTX_get_cert_store(client.get()), X509_TRUST_SSL_SERVER, false,
                                 nullptr), "install failed");
    CHECK(add_system_roots(client.get(), *roots, &detail) == system_trust::used, "could not add the roots");
    ctx_ptr server = server_ctx(p);
    EXPECT_OK(handshake(client.get(), server.get()), "a client-auth rejection refused a server");

    // A server verifying a client: it does.
    ctx_ptr verifying = client_verifying_server(p, {p.root.get()}, false);
    CHECK(add_system_roots(verifying.get(), *roots, &detail) == system_trust::used, "could not add the roots");
    ctx_ptr presenting = presenting_client(p.leaf.get(), p.leaf_key.get());
    outcome out = handshake(presenting.get(), verifying.get());
    CHECK(!out.completed && out.server_verify == X509_V_ERR_CERT_REJECTED, "a client-auth rejection did not refuse a client");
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
static outcome handshake_under_failure(SSL_CTX * client, SSL_CTX * server) {
    SSL_CTX_set_cert_verify_callback(client, verify_chain_under_failure, SSL_CTX_get_ex_data(client, chain_verifier_index()));
    return handshake(client, server);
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
    with_each_allocation_failing("installing with distrust", [&] {
        ctx_ptr client(SSL_CTX_new(TLS_client_method()));
        SSL_CTX_set_verify(client.get(), SSL_VERIFY_PEER, nullptr);
        X509_STORE * store = SSL_CTX_get_cert_store(client.get());
        X509_STORE_add_cert(store, p.root.get());
        g_armed = true;
        bool installed = install_chain_verifier(client.get(), store, X509_TRUST_SSL_SERVER, true, given.get());
        g_armed = false;
        return !installed || refused(handshake(client.get(), server.get()));
    });

#if defined(__APPLE__) || defined(LEAN_WINDOWS)
    auto platform_client = [&](STACK_OF(X509) * distrusted, std::initializer_list<X509 *> roots) {
        ctx_ptr client = client_ctx(roots, true, distrusted);
        plant_verdict(client.get(), {p.leaf.get(), p.inter.get()}, {p.leaf.get(), p.inter.get(), p.root.get()}, "localhost");
        return client;
    };
    with_each_allocation_failing("a chain the platform accepts", [&] {
        ctx_ptr client = platform_client(nullptr, {});
        return whole(handshake_under_failure(client.get(), server.get()));
    });
    with_each_allocation_failing("a platform chain through a key the caller distrusts", [&] {
        ctx_ptr client = platform_client(given.get(), {});
        return refused(handshake_under_failure(client.get(), server.get()));
    });
    with_each_allocation_failing("a platform chain through a key the store rejects", [&] {
        ctx_ptr client = platform_client(nullptr, {rejected.get()});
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
        system_roots roots = no_roots();
        ERR_set_mark();
        g_armed = true;
        read_pem_certs(&roots, dir.file("bundle.pem").c_str(), roots.certs.get());
        g_armed = false;
        ERR_pop_to_mark();
        return read_whole(roots);
    });
    with_each_allocation_failing("scanning a hash directory with a rejection", [&] {
        system_roots roots = no_roots();
        ERR_set_mark();
        g_armed = true;
        scan_hash_dir(&roots, dir.path.c_str());
        g_armed = false;
        ERR_pop_to_mark();
        return read_whole(roots);
    });
    with_each_allocation_failing("adding the system's roots", [&] {
        auto roots = roots_from({dir.file("bundle.pem")}, {});
        ctx_ptr client(SSL_CTX_new(TLS_client_method()));
        SSL_CTX_set_verify(client.get(), SSL_VERIFY_PEER, nullptr);
        X509_STORE * store = SSL_CTX_get_cert_store(client.get());
        X509_STORE_add_cert(store, p.root.get());
        std::string detail;
        g_armed = true;
        system_trust added = add_system_roots(client.get(), *roots, &detail);
        g_armed = false;
        // Not `absent`, which would let a caller go on with a store that holds some of the roots.
        if (added != system_trust::used) return added == system_trust::failed;
        if (!install_chain_verifier(client.get(), store, X509_TRUST_SSL_SERVER, false, nullptr)) return true;
        return refused(handshake(client.get(), server.get()));
    });
#endif
}

int main(int argc, char ** argv) {
    // Before OpenSSL allocates anything, or it keeps its own allocators.
    g_can_fail = CRYPTO_set_mem_functions(failing_malloc, failing_realloc, plain_free) == 1;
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
