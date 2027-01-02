/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sofia Rodrigues
*/

// Distrust by key and the verify callback, on every platform; on macOS and Windows the callback defers
// chains the store cannot establish to `platform_chain`, and verifies the peer again along its answer.

#include "runtime/openssl/trust_store/internal.h"

#ifndef LEAN_EMSCRIPTEN

#include <cstdint>
#include <cstring>
#include <memory>
#include <new>

#if defined(__APPLE__) || defined(LEAN_WINDOWS)
#include <array>
#include <chrono>
#include <mutex>
#endif

namespace lean {

bool push_ref(STACK_OF(X509) * sk, X509 * cert) {
    if (sk_X509_push(sk, cert) <= 0) return false;
    X509_up_ref(cert);
    return true;
}

// "Different" with an error queued is a comparison that could not be made (memory ran out): the keys are
// taken for the same. Keys of different types queue one too, but are not "different".
static bool same_decoded_key(EVP_PKEY * a, EVP_PKEY * b) {
    if (a == nullptr || b == nullptr) return false;
    error_scope errors;
    int equal = EVP_PKEY_eq(a, b);
    return equal == 1 || (equal == 0 && errors.last() != 0);
}

// Keys are compared rather than their encodings, which may differ for one key (RSA with or without NULL
// parameters); keys OpenSSL cannot compare still match on identical bits.
static bool same_key(X509_PUBKEY const * a, X509_PUBKEY const * b) {
    error_scope errors;  // a key that cannot be decoded queues an error
    if (same_decoded_key(X509_PUBKEY_get0(a), X509_PUBKEY_get0(b))) return true;

    unsigned char const * bits_a = nullptr, * bits_b = nullptr;
    int len_a = 0, len_b = 0;
    return X509_PUBKEY_get0_param(nullptr, &bits_a, &len_a, nullptr, a) == 1 &&
           X509_PUBKEY_get0_param(nullptr, &bits_b, &len_b, nullptr, b) == 1 &&
           len_a == len_b && (len_a == 0 || std::memcmp(bits_a, bits_b, len_a) == 0);
}

static bool is_distrusted_key(STACK_OF(X509) * distrusted, X509_PUBKEY const * key) {
    for (int i = 0; i < sk_X509_num(distrusted); i++) {
        if (same_key(key, X509_get_X509_PUBKEY(sk_X509_value(distrusted, i)))) return true;
    }
    return false;
}

bool has_distrusted_key(STACK_OF(X509) * distrusted, X509 * cert) {
    return is_distrusted_key(distrusted, X509_get_X509_PUBKEY(cert));
}

// Distrust follows the key, so a re-issued or cross-signed copy of a distrusted CA is distrusted too.
static bool chain_has_distrusted(STACK_OF(X509) * distrusted, STACK_OF(X509) * chain) {
    for (int i = 0; i < sk_X509_num(chain); i++) {
        if (has_distrusted_key(distrusted, sk_X509_value(chain, i))) return true;
    }
    return false;
}

// Whether `key`, which came without a certificate (null for none), is the key of one in `distrusted`.
static bool is_distrusted_bare_key(STACK_OF(X509) * distrusted, EVP_PKEY * key) {
    if (key == nullptr || sk_X509_num(distrusted) <= 0) return false;

    // A key that cannot be encoded to compare it (memory ran out) is taken for distrusted.
    error_scope errors;
    X509_PUBKEY * encoded = nullptr;
    if (X509_PUBKEY_set(&encoded, key) != 1) return true;
    std::unique_ptr<X509_PUBKEY, released_by<X509_PUBKEY_free>> owned(encoded);
    return is_distrusted_key(distrusted, encoded);
}

// The session whose peer `ctx` verifies (null outside a handshake).
static SSL * session_of(X509_STORE_CTX * ctx) {
    return static_cast<SSL *>(X509_STORE_CTX_get_ex_data(ctx, SSL_get_ex_data_X509_STORE_CTX_idx()));
}

// The key of the DANE record that the verification `ctx` just made ended its chain at, where the record
// holds a key that signs the chain's last certificate and no certificate of its own (null otherwise).
static EVP_PKEY * dane_anchor_key(X509_STORE_CTX * ctx) {
    SSL * ssl = session_of(ctx);
    if (ssl == nullptr) return nullptr;

    // libssl answers only for a session whose recorded verdict is success, and records this
    // verification's over it once the callback returns.
    SSL_set_verify_result(ssl, X509_V_OK);
    EVP_PKEY * key = nullptr;
    SSL_get0_dane_authority(ssl, nullptr, &key);
    return key;
}

// Whether what the verification `ctx` just made established goes through a distrusted key: its chain, the
// key of a DANE record above it, or the raw public key (RFC 7250) of a peer that sent no certificate.
static bool established_through_distrusted(X509_STORE_CTX * ctx, STACK_OF(X509) * distrusted) {
    if (chain_has_distrusted(distrusted, X509_STORE_CTX_get0_chain(ctx)) ||
        is_distrusted_bare_key(distrusted, dane_anchor_key(ctx))) return true;
#if OPENSSL_VERSION_NUMBER >= 0x30200000L
    if (is_distrusted_bare_key(distrusted, X509_STORE_CTX_get0_rpk(ctx))) return true;
#endif
    return false;
}

#if defined(__APPLE__) || defined(LEAN_WINDOWS)

STACK_OF(X509) * system_rejections(SSL_CTX *) {
    return nullptr;
}

system_trust use_system_trust_store(SSL_CTX *, std::string &) {
    // The platform decides every chain the store cannot (see `install_chain_verifier`).
    return system_trust::used;
}

using verdict_key = std::array<unsigned char, 32>;  // a SHA-256 digest, see `make_verdict_key`

// A chain the platform accepted, reused for `platform_verdict_ttl` so a reconnect skips the system's
// evaluation. OpenSSL still checks names, validity and distrust on every handshake.
struct platform_verdict {
    verdict_key key;
    x509_stack_ptr chain;  // null in a slot not used yet
    std::chrono::steady_clock::time_point at;
};

static constexpr std::chrono::minutes platform_verdict_ttl{5};

#endif

// ---------------------------------------------------------------------------------------------------
// The verify callback.

struct chain_verifier {
    SSL_CTX * owner = nullptr;         // owns this verifier
    x509_stack_ptr given;              // the caller's distrusted certificates
    int trust_id = 0;                  // the peer's role, as the caller gave it
    bool platform = false;             // a chain the store cannot establish goes to the platform
#if defined(__APPLE__) || defined(LEAN_WINDOWS)
    // A fixed set of slots, reused in turn: the callback then makes no allocation that throws, and a peer
    // cannot make the verifier grow.
    std::mutex mutex;
    std::array<platform_verdict, 64> verdicts;
    size_t next_verdict = 0;
#endif
};

static int chain_verifier_index() {
    static int const index = SSL_CTX_get_ex_new_index(0, nullptr, nullptr, nullptr,
        [](void *, void * verifier, CRYPTO_EX_DATA *, int, long, void *) {
            delete static_cast<chain_verifier *>(verifier);
        });
    return index;
}

// The role of its peer that the side of `ctx`'s session implies (the verifier's outside a session).
static int session_role(X509_STORE_CTX * ctx, chain_verifier const * verifier) {
    SSL * ssl = session_of(ctx);
    if (ssl == nullptr) return verifier->trust_id;
    return SSL_is_server(ssl) ? X509_TRUST_SSL_CLIENT : X509_TRUST_SSL_SERVER;
}

// `given`, and the certificates of `store` and of `system_rejections` that are rejected, as they are now,
// for the role the verifier was given or for `role`: a caller may verify peers in a role other than the
// one its side implies, or give a role its sessions do not have. Null on allocation failure.
static STACK_OF(X509) * current_distrust(chain_verifier const * verifier, X509_STORE * store, int role) {
    x509_stack_ptr distrusted(X509_chain_up_ref(verifier->given.get()));
    x509_stack_ptr stored(store != nullptr ? X509_STORE_get1_all_certs(store) : sk_X509_new_null());
    if (distrusted == nullptr || stored == nullptr) return nullptr;

    for (STACK_OF(X509) * certs : {stored.get(), system_rejections(verifier->owner)}) {
        for (int i = 0; i < sk_X509_num(certs); i++) {
            X509 * cert = sk_X509_value(certs, i);
            bool rejected = rejected_for(cert, verifier->trust_id) || rejected_for(cert, role);
            if (rejected && !push_ref(distrusted.get(), cert)) return nullptr;
        }
    }

    return distrusted.release();
}

#if defined(__APPLE__) || defined(LEAN_WINDOWS)

// The peer's certificates, leaf first, then the ones the store added to the partial chain (the caller's
// own intermediates), which the platform would not find on its own.
static STACK_OF(X509) * candidate_certificates(X509_STORE_CTX * ctx) {
    X509 * leaf = X509_STORE_CTX_get0_cert(ctx);
    STACK_OF(X509) * sent = X509_STORE_CTX_get0_untrusted(ctx);
    STACK_OF(X509) * built = X509_STORE_CTX_get0_chain(ctx);

    x509_stack_ptr certs(sk_X509_new_null());
    if (certs == nullptr || leaf == nullptr || !push_ref(certs.get(), leaf)) return nullptr;

    for (int i = 0; i < sk_X509_num(sent); i++) {
        X509 * cert = sk_X509_value(sent, i);
        if (cert != leaf && !push_ref(certs.get(), cert)) return nullptr;
    }

    // A rejected certificate must not become a hint for the platform's path building.
    for (int i = 1; i < sk_X509_num(built); i++) {
        X509 * cert = sk_X509_value(built, i);
        if (sk_X509_find(sent, cert) >= 0 || rejected_for(cert, X509_TRUST_SSL_SERVER)) continue;
        if (!push_ref(certs.get(), cert)) return nullptr;
    }

    return certs.release();
}

// The cache key of a platform verdict: the candidates, in order, and the host names the session expects,
// of which the platform's policy may check one (none where they cannot be read: the policy is then given
// none either, and its verdict holds for any name). The policy is given no address, so its verdict holds
// for any.
static bool make_verdict_key(STACK_OF(X509) * candidates, X509_VERIFY_PARAM * param, verdict_key * key) {
    std::unique_ptr<EVP_MD_CTX, released_by<EVP_MD_CTX_free>> md(EVP_MD_CTX_new());
    if (md == nullptr || EVP_DigestInit_ex(md.get(), EVP_sha256(), nullptr) != 1) return false;

    // A count, digests of one size, then terminated names: no two inputs give the same bytes.
    int n = sk_X509_num(candidates);
    if (EVP_DigestUpdate(md.get(), &n, sizeof n) != 1) return false;
    for (int i = 0; i < n; i++) {
        unsigned char digest[EVP_MAX_MD_SIZE];
        unsigned int len = 0;
        if (X509_digest(sk_X509_value(candidates, i), EVP_sha256(), digest, &len) != 1 ||
            EVP_DigestUpdate(md.get(), digest, len) != 1) return false;
    }
    if (host_names_readable()) {
        for (int i = 0; char const * host = X509_VERIFY_PARAM_get0_host(param, i); i++) {
            if (EVP_DigestUpdate(md.get(), host, std::strlen(host) + 1) != 1) return false;
        }
    }
    return EVP_DigestFinal_ex(md.get(), key->data(), nullptr) == 1;
}

// Keeps `chain` as the platform's verdict for `key`, given at `at`.
static void remember_verdict(chain_verifier * verifier, verdict_key const & key, STACK_OF(X509) * chain,
                             std::chrono::steady_clock::time_point at) {
    x509_stack_ptr copy(X509_chain_up_ref(chain));
    if (copy == nullptr) return;

    std::lock_guard<std::mutex> lock(verifier->mutex);
    // The key's own slot if it has one (a stale verdict, or one a concurrent handshake just kept).
    platform_verdict * slot = nullptr;
    for (platform_verdict & verdict : verifier->verdicts) {
        if (verdict.chain != nullptr && verdict.key == key) slot = &verdict;
    }
    if (slot == nullptr) slot = &verifier->verdicts[verifier->next_verdict++ % verifier->verdicts.size()];
    *slot = platform_verdict{key, std::move(copy), at};
}

// `platform_chain`, answered from the verifier's cache while an accepted chain is fresh.
static STACK_OF(X509) * cached_platform_chain(chain_verifier * verifier, X509_STORE_CTX * ctx,
                                              STACK_OF(X509) * candidates, int store_error, int * error) {
    verdict_key key;
    bool keyed = make_verdict_key(candidates, X509_STORE_CTX_get0_param(ctx), &key);
    auto now = std::chrono::steady_clock::now();

    if (keyed) {
        std::lock_guard<std::mutex> lock(verifier->mutex);
        for (platform_verdict const & verdict : verifier->verdicts) {
            if (verdict.chain != nullptr && verdict.key == key && now - verdict.at < platform_verdict_ttl) {
                return X509_chain_up_ref(verdict.chain.get());
            }
        }
    }

    x509_stack_ptr chain(platform_chain(ctx, candidates, store_error, error));
    // The platform's verdict is on the first certificate of its chain, which is to be the peer's.
    if (sk_X509_num(chain.get()) <= 0 || X509_cmp(sk_X509_value(chain.get(), 0), sk_X509_value(candidates, 0)) != 0) {
        return nullptr;
    }

    if (keyed) remember_verdict(verifier, key, chain.get(), now);
    return chain.release();
}

// Makes `check` verify the peer of `ctx` with `untrusted` to build from and only `anchor` trusted, under
// everything else libssl gave `ctx`. False when memory runs out.
static bool init_second_pass(X509_STORE_CTX * check, X509_STORE_CTX * ctx, STACK_OF(X509) * untrusted,
                             STACK_OF(X509) * anchor) {
    // The store lends its revocation lists and hooks. The chain is not built from its certificates: the
    // trusted stack takes their place.
    if (X509_STORE_CTX_init(check, X509_STORE_CTX_get0_store(ctx), X509_STORE_CTX_get0_cert(ctx), untrusted) != 1) {
        return false;
    }
    X509_STORE_CTX_set0_trusted_stack(check, anchor);

    // The session's verify callback, the session itself (which such a callback reads) and its DANE records
    // bind this chain as they bind the store's.
    X509_STORE_CTX_set_verify_cb(check, X509_STORE_CTX_get_verify_cb(ctx));
    if (SSL * ssl = session_of(ctx)) {
        if (X509_STORE_CTX_set_ex_data(check, SSL_get_ex_data_X509_STORE_CTX_idx(), ssl) != 1) return false;
        X509_STORE_CTX_set0_dane(check, SSL_get0_dane(ssl));
    }

    // So do its settings, which take the place of those the store gave `check`. How settings combine is
    // itself a setting, of either side: for the copy the source's is put aside, as one of them makes a
    // copy take nothing, and the destination's makes it whole. `check` then gets the source's: left as it
    // is, a setting the verify callback adds would wipe the others, the peer's name among them.
    X509_VERIFY_PARAM * param = X509_STORE_CTX_get0_param(check);
    X509_VERIFY_PARAM * settings = X509_STORE_CTX_get0_param(ctx);
    uint32_t combining = X509_VERIFY_PARAM_get_inh_flags(settings);
    X509_VERIFY_PARAM_set_inh_flags(settings, 0);
    X509_VERIFY_PARAM_set_inh_flags(param, X509_VP_FLAG_OVERWRITE | X509_VP_FLAG_RESET_FLAGS);
    bool copied = X509_VERIFY_PARAM_set1(param, settings) == 1;
    X509_VERIFY_PARAM_set_inh_flags(settings, combining);
    X509_VERIFY_PARAM_set_inh_flags(param, combining);

    // A trust setting may have put the anchor on an intermediate or the leaf.
    return copied && X509_VERIFY_PARAM_set_flags(param, X509_V_FLAG_PARTIAL_CHAIN) == 1;
}

// Verifies the peer again with OpenSSL along `chain`, the platform's (leaf first, anchor last), trusting
// only its anchor, so name, purpose and key-strength checks match other platforms. libssl reads the
// verdict, verified chain and peer name back from `ctx`.
static int verify_along_chain(X509_STORE_CTX * ctx, STACK_OF(X509) * chain, STACK_OF(X509) * distrusted) {
    x509_stack_ptr untrusted(sk_X509_new_null());
    x509_stack_ptr anchor(sk_X509_new_null());
    std::unique_ptr<X509_STORE_CTX, released_by<X509_STORE_CTX_free>> check(X509_STORE_CTX_new());

    int n = sk_X509_num(chain);
    bool ready = untrusted != nullptr && anchor != nullptr && check != nullptr;
    for (int i = 0; ready && i < n; i++) ready = push_ref(i + 1 < n ? untrusted.get() : anchor.get(), sk_X509_value(chain, i));

    if (!ready || !init_second_pass(check.get(), ctx, untrusted.get(), anchor.get())) {
        X509_STORE_CTX_set_error(ctx, X509_V_ERR_OUT_OF_MEM);
        return 0;
    }

    bool ok = X509_verify_cert(check.get()) > 0;
    int error = X509_STORE_CTX_get_error(check.get());
    STACK_OF(X509) * verified = X509_STORE_CTX_get1_chain(check.get());
    if (ok && verified == nullptr) {
        // libssl would report a peer verified along no chain.
        X509_STORE_CTX_set_error(ctx, X509_V_ERR_OUT_OF_MEM);
        return 0;
    }
    // A DANE record can put a certificate or a key on the verified chain that the platform's does not have.
    if (ok && established_through_distrusted(check.get(), distrusted)) {
        ok = false;
        error = X509_V_ERR_CERT_REJECTED;
    }

    X509_STORE_CTX_set_error(ctx, error);
    X509_STORE_CTX_set0_verified_chain(ctx, verified);
    X509_VERIFY_PARAM_move_peername(X509_STORE_CTX_get0_param(ctx), X509_STORE_CTX_get0_param(check.get()));
    return ok;
}

// Defined by OpenSSL 3.6 and later; older ones ignore the flags.
#ifndef X509_V_FLAG_OCSP_RESP_CHECK
#define X509_V_FLAG_OCSP_RESP_CHECK 0x400000
#endif
#ifndef X509_V_FLAG_OCSP_RESP_CHECK_ALL
#define X509_V_FLAG_OCSP_RESP_CHECK_ALL 0x800000
#endif

// OpenSSL verifies a stapled OCSP response against the store, which does not hold the system's anchor,
// and goes on to the store's revocation lists when it cannot: a revocation would pass.
static bool checks_stapled_responses(X509_STORE_CTX * ctx) {
    unsigned long const stapled_response_checks = X509_V_FLAG_OCSP_RESP_CHECK | X509_V_FLAG_OCSP_RESP_CHECK_ALL;
    return (X509_VERIFY_PARAM_get_flags(X509_STORE_CTX_get0_param(ctx)) & stapled_response_checks) != 0;
}

static int verify_with_platform(X509_STORE_CTX * ctx, chain_verifier * verifier, STACK_OF(X509) * distrusted) {
    int store_error = X509_STORE_CTX_get_error(ctx);

    // The store's verdict stands for a name mismatch, which the system's chain would not mend, for a
    // session that discards the verdict, and for one whose checks cannot be made along that chain.
    SSL * ssl = session_of(ctx);
    if (store_error == X509_V_ERR_HOSTNAME_MISMATCH || store_error == X509_V_ERR_IP_ADDRESS_MISMATCH ||
        store_error == X509_V_ERR_EMAIL_MISMATCH || (ssl != nullptr && SSL_get_verify_mode(ssl) == SSL_VERIFY_NONE) ||
        checks_stapled_responses(ctx)) {
        return 0;
    }

    // Where the platform cannot judge the chain (a name its policy cannot take), OpenSSL's reason stands.
    x509_stack_ptr candidates(candidate_certificates(ctx));
    int error = store_error;
    x509_stack_ptr chain(candidates != nullptr
        ? cached_platform_chain(verifier, ctx, candidates.get(), store_error, &error) : nullptr);
    if (chain == nullptr) {
        X509_STORE_CTX_set_error(ctx, error);
        return 0;
    }

    // The platform does not know the caller's distrust. It applies to the chain the platform settled on,
    // so a distrusted root that only cross-signs that chain's root does not count.
    if (chain_has_distrusted(distrusted, chain.get())) {
        X509_STORE_CTX_set_error(ctx, X509_V_ERR_CERT_REJECTED);
        return 0;
    }

    return verify_along_chain(ctx, chain.get(), distrusted);
}

#endif

// The store first, then (with the platform) the system. Either chain is refused if it goes through a
// distrusted key: OpenSSL's issuer lookup can pass a distrusted copy by.
static int check_chain(X509_STORE_CTX * ctx, chain_verifier * verifier) {
    bool established = X509_verify_cert(ctx) > 0;

    // Read after the store's pass, which can itself add to the store: a hash directory is read on lookup.
    int role = session_role(ctx, verifier);
    x509_stack_ptr distrusted(current_distrust(verifier, X509_STORE_CTX_get0_store(ctx), role));
    if (distrusted == nullptr) {
        X509_STORE_CTX_set_error(ctx, X509_V_ERR_OUT_OF_MEM);
        return 0;
    }

    if (established) {
        if (!established_through_distrusted(ctx, distrusted.get())) return 1;
        X509_STORE_CTX_set_error(ctx, X509_V_ERR_CERT_REJECTED);
        return 0;
    }

#if defined(__APPLE__) || defined(LEAN_WINDOWS)
    // The platform judges TLS servers, so it is asked only where the verifier's role and the session's
    // are both a server's.
    if (verifier->platform && role == X509_TRUST_SSL_SERVER) return verify_with_platform(ctx, verifier, distrusted.get());
#endif
    return 0;
}

// Called from libssl, whose frames an exception must not cross: nothing below throws but a lock that
// fails, which then ends the process.
static int verify_chain(X509_STORE_CTX * ctx, void * arg) noexcept {
    // Verification can queue errors even when it succeeds, which libssl may read as the handshake's own.
    ERR_set_mark();
    int ok = check_chain(ctx, static_cast<chain_verifier *>(arg));
    ERR_pop_to_mark();

    // libssl records the error as the session's verify result, which must not read as success.
    if (ok <= 0 && X509_STORE_CTX_get_error(ctx) == X509_V_OK) X509_STORE_CTX_set_error(ctx, X509_V_ERR_UNSPECIFIED);
    return ok > 0;
}

bool install_chain_verifier(SSL_CTX * ctx, X509_STORE * store, int trust_id, bool platform,
                            STACK_OF(X509) * distrusted) {
    std::unique_ptr<chain_verifier> verifier(new (std::nothrow) chain_verifier());
    if (verifier == nullptr) return false;
    verifier->owner = ctx;
    verifier->given.reset(distrusted != nullptr ? X509_chain_up_ref(distrusted) : sk_X509_new_null());
    verifier->trust_id = trust_id;
    verifier->platform = platform && trust_id == X509_TRUST_SSL_SERVER;
    if (verifier->given == nullptr) return false;

    // Reported here rather than as a refused handshake. Reading a certificate's trust can queue errors.
    error_scope errors;
    x509_stack_ptr probe(current_distrust(verifier.get(), store, trust_id));
    if (probe == nullptr) return false;

    int index = chain_verifier_index();
    auto * previous = static_cast<chain_verifier *>(SSL_CTX_get_ex_data(ctx, index));
    if (SSL_CTX_set_ex_data(ctx, index, verifier.get()) != 1) return false;

    SSL_CTX_set_cert_verify_callback(ctx, verify_chain, verifier.release());
    delete previous;
    return true;
}

}

#endif
