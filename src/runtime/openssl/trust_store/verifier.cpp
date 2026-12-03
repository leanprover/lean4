/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sofia Rodrigues
*/

// Distrust by key and the verify callback, on every platform; on macOS and Windows the callback defers
// chains the store cannot establish to `platform_chain`.

#include "runtime/openssl/trust_store/internal.h"

#ifndef LEAN_EMSCRIPTEN

#include <memory>
#include <mutex>
#include <string>

#if defined(__APPLE__) || defined(LEAN_WINDOWS)
#include <chrono>
#include <unordered_map>
#endif

namespace lean {

bool push_ref(STACK_OF(X509) * sk, X509 * cert) {
    if (sk_X509_push(sk, cert) <= 0) return false;
    X509_up_ref(cert);
    return true;
}

// Keys are compared rather than their encodings, which may differ for one key (RSA with or without NULL
// parameters); keys OpenSSL cannot compare still match on identical bits.
static bool same_key(X509 * a, X509 * b) {
    error_scope errors;
    EVP_PKEY * key_a = X509_get0_pubkey(a);
    EVP_PKEY * key_b = X509_get0_pubkey(b);
    if (key_a != nullptr && key_b != nullptr) {
        // "Different" with an error queued is a comparison that could not be made (memory ran out): the
        // keys are taken for the same. Keys of different types queue one too, but are not "different".
        int equal = EVP_PKEY_eq(key_a, key_b);
        if (equal == 1 || (equal == 0 && errors.last() != 0)) return true;
    }

    ASN1_BIT_STRING const * bits_a = X509_get0_pubkey_bitstr(a);
    ASN1_BIT_STRING const * bits_b = X509_get0_pubkey_bitstr(b);
    return bits_a != nullptr && bits_b != nullptr && ASN1_STRING_cmp(bits_a, bits_b) == 0;
}

bool has_distrusted_key(STACK_OF(X509) * distrusted, X509 * cert) {
    for (int i = 0; i < sk_X509_num(distrusted); i++) {
        if (same_key(cert, sk_X509_value(distrusted, i))) return true;
    }
    return false;
}

// Distrust follows the key, so a re-issued or cross-signed copy of a distrusted CA is distrusted too.
static bool chain_has_distrusted(STACK_OF(X509) * distrusted, STACK_OF(X509) * chain) {
    for (int i = 0; i < sk_X509_num(chain); i++) {
        if (has_distrusted_key(distrusted, sk_X509_value(chain, i))) return true;
    }
    return false;
}

#if defined(__APPLE__) || defined(LEAN_WINDOWS)

// A chain the platform accepted, reused for `platform_verdict_ttl` so a reconnect skips the system's
// evaluation. OpenSSL still checks names, validity and distrust on every handshake.
struct platform_verdict {
    x509_stack_ptr chain;
    std::chrono::steady_clock::time_point at;
};

static constexpr std::chrono::minutes platform_verdict_ttl{5};
static constexpr size_t platform_verdict_capacity = 64;

#endif

// ---------------------------------------------------------------------------------------------------
// The verify callback.

struct chain_verifier {
    SSL_CTX * owner = nullptr;         // owns this verifier
    x509_stack_ptr given;              // the caller's distrusted certificates
    int trust_id = 0;                  // the peer's role
    bool platform = false;             // a chain the store cannot establish goes to the platform
#if defined(__APPLE__) || defined(LEAN_WINDOWS)
    std::mutex mutex;
    std::unordered_map<std::string, platform_verdict> verdicts;
#endif
};

static int chain_verifier_index() {
    static int const index = SSL_CTX_get_ex_new_index(0, nullptr, nullptr, nullptr,
        [](void *, void * verifier, CRYPTO_EX_DATA *, int, long, void *) {
            delete static_cast<chain_verifier *>(verifier);
        });
    return index;
}

// `given`, and the certificates of `store` and the system's hash directories that a `TRUSTED CERTIFICATE`
// block rejects for the peer's role. Read at each verification, so certificates added to the store after
// `install_chain_verifier` count too. Null on allocation failure.
static STACK_OF(X509) * current_distrust(chain_verifier const * verifier, X509_STORE * store) {
    x509_stack_ptr distrusted(X509_chain_up_ref(verifier->given.get()));
    x509_stack_ptr stored(store != nullptr ? X509_STORE_get1_all_certs(store) : sk_X509_new_null());
    if (distrusted == nullptr || stored == nullptr) return nullptr;

    for (STACK_OF(X509) * certs : {stored.get(), system_rejections(verifier->owner)}) {
        for (int i = 0; i < sk_X509_num(certs); i++) {
            X509 * cert = sk_X509_value(certs, i);
            if (rejected_for(cert, verifier->trust_id) && !push_ref(distrusted.get(), cert)) return nullptr;
        }
    }

    return distrusted.release();
}

#if defined(__APPLE__) || defined(LEAN_WINDOWS)

// The peer's certificates, leaf first, then the ones the store added to the partial chain (extra CAs of
// `Trust.system`), which the platform would not find on its own.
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

// The cache key of a platform verdict: the candidates, in order, and the host names the policy checks
// (none where they cannot be read: the policy is then given none either, and its verdict holds for any
// name). The policy is given no address, so its verdict holds for any.
static bool verdict_key(STACK_OF(X509) * candidates, X509_VERIFY_PARAM * param, std::string * key) {
    unsigned char md[EVP_MAX_MD_SIZE];
    unsigned int len = 0;
    for (int i = 0; i < sk_X509_num(candidates); i++) {
        if (X509_digest(sk_X509_value(candidates, i), EVP_sha256(), md, &len) != 1) return false;
        key->append(reinterpret_cast<char const *>(md), len);
    }
    if (host_names_readable()) {
        for (int i = 0; char const * host = X509_VERIFY_PARAM_get0_host(param, i); i++) key->append(1, '\0').append(host);
    }
    return true;
}

// `platform_chain`, answered from the verifier's cache while an accepted chain is fresh.
static STACK_OF(X509) * cached_platform_chain(chain_verifier * verifier, X509_STORE_CTX * ctx,
                                              STACK_OF(X509) * candidates, int store_error, int * error) {
    std::string key;
    bool keyed = verdict_key(candidates, X509_STORE_CTX_get0_param(ctx), &key);
    auto now = std::chrono::steady_clock::now();

    if (keyed) {
        std::lock_guard<std::mutex> lock(verifier->mutex);
        auto it = verifier->verdicts.find(key);
        if (it != verifier->verdicts.end() && now - it->second.at < platform_verdict_ttl) {
            return X509_chain_up_ref(it->second.chain.get());
        }
    }

    STACK_OF(X509) * chain = platform_chain(ctx, candidates, store_error, error);
    x509_stack_ptr copy(chain != nullptr && keyed ? X509_chain_up_ref(chain) : nullptr);

    if (copy != nullptr) {
        std::lock_guard<std::mutex> lock(verifier->mutex);
        if (verifier->verdicts.size() >= platform_verdict_capacity) verifier->verdicts.clear();
        verifier->verdicts[key] = platform_verdict{std::move(copy), now};
    }

    return chain;
}

// Verifies the peer again with OpenSSL along `chain`, the platform's (leaf first, anchor last), trusting
// only its anchor, so name, purpose and key-strength checks match other platforms. libssl reads the
// verdict, verified chain and peer name back from `ctx`.
static int verify_along_chain(X509_STORE_CTX * ctx, STACK_OF(X509) * chain) {
    x509_stack_ptr untrusted(sk_X509_new_null());
    x509_stack_ptr anchor(sk_X509_new_null());
    std::unique_ptr<X509_STORE_CTX, released_by<X509_STORE_CTX_free>> check(X509_STORE_CTX_new());

    int n = sk_X509_num(chain);
    bool built = n > 0 && untrusted != nullptr && anchor != nullptr && check != nullptr;
    for (int i = 0; built && i < n; i++) built = push_ref(i + 1 < n ? untrusted.get() : anchor.get(), sk_X509_value(chain, i));

    if (!built || X509_STORE_CTX_init(check.get(), nullptr, X509_STORE_CTX_get0_cert(ctx), untrusted.get()) != 1) {
        X509_STORE_CTX_set_error(ctx, X509_V_ERR_UNSPECIFIED);
        return 0;
    }
    X509_STORE_CTX_set0_trusted_stack(check.get(), anchor.get());

    // A copy failing midway would leave the peer's name unchecked. The flag: a trust setting may have put
    // the anchor on an intermediate or the leaf.
    X509_VERIFY_PARAM * param = X509_STORE_CTX_get0_param(check.get());
    if (X509_VERIFY_PARAM_set1(param, X509_STORE_CTX_get0_param(ctx)) != 1 ||
        X509_VERIFY_PARAM_set_flags(param, X509_V_FLAG_PARTIAL_CHAIN) != 1) {
        X509_STORE_CTX_set_error(ctx, X509_V_ERR_OUT_OF_MEM);
        return 0;
    }

    int ok = X509_verify_cert(check.get());
    STACK_OF(X509) * verified = X509_STORE_CTX_get1_chain(check.get());
    if (ok > 0 && verified == nullptr) {
        // libssl would report a peer verified along no chain.
        X509_STORE_CTX_set_error(ctx, X509_V_ERR_OUT_OF_MEM);
        return 0;
    }

    X509_STORE_CTX_set_error(ctx, X509_STORE_CTX_get_error(check.get()));
    X509_STORE_CTX_set0_verified_chain(ctx, verified);
    X509_VERIFY_PARAM_move_peername(X509_STORE_CTX_get0_param(ctx), param);
    return ok > 0;
}

static int verify_with_platform(X509_STORE_CTX * ctx, chain_verifier * verifier, STACK_OF(X509) * distrusted) {
    int store_error = X509_STORE_CTX_get_error(ctx);

    // A name mismatch means the store built the chain, and a non-verifying session discards the verdict.
    SSL * ssl = static_cast<SSL *>(X509_STORE_CTX_get_ex_data(ctx, SSL_get_ex_data_X509_STORE_CTX_idx()));
    if (store_error == X509_V_ERR_HOSTNAME_MISMATCH || store_error == X509_V_ERR_IP_ADDRESS_MISMATCH ||
        store_error == X509_V_ERR_EMAIL_MISMATCH || (ssl != nullptr && (SSL_get_verify_mode(ssl) & SSL_VERIFY_PEER) == 0)) {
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

    return verify_along_chain(ctx, chain.get());
}

#endif

// The store first, then (with the platform) the system. Either chain is refused if it goes through a
// distrusted key: OpenSSL's issuer lookup can pass a distrusted copy by.
static int check_chain(X509_STORE_CTX * ctx, chain_verifier * verifier) {
    bool established = X509_verify_cert(ctx) > 0;

    // Read after the store's pass, which can itself add to the store: a hash directory is read on lookup.
    x509_stack_ptr distrusted(current_distrust(verifier, X509_STORE_CTX_get0_store(ctx)));
    if (distrusted == nullptr) {
        X509_STORE_CTX_set_error(ctx, X509_V_ERR_OUT_OF_MEM);
        return 0;
    }

    if (established) {
        if (!chain_has_distrusted(distrusted.get(), X509_STORE_CTX_get0_chain(ctx))) return 1;
        X509_STORE_CTX_set_error(ctx, X509_V_ERR_CERT_REJECTED);
        return 0;
    }

#if defined(__APPLE__) || defined(LEAN_WINDOWS)
    if (verifier->platform) return verify_with_platform(ctx, verifier, distrusted.get());
#endif
    return 0;
}

static int verify_chain(X509_STORE_CTX * ctx, void * arg) {
    // Verification can queue errors even when it succeeds, which libssl may read as the handshake's own.
    ERR_set_mark();
    int ok = check_chain(ctx, static_cast<chain_verifier *>(arg));
    ERR_pop_to_mark();

    // libssl records the error as the session's verify result, which must not read as success.
    if (ok <= 0 && X509_STORE_CTX_get_error(ctx) == X509_V_OK) X509_STORE_CTX_set_error(ctx, X509_V_ERR_UNSPECIFIED);
    return ok > 0;
}

bool install_chain_verifier(SSL_CTX * ctx, X509_STORE * store, int trust_id, bool platform,
                            STACK_OF(X509) * given) {
    std::unique_ptr<chain_verifier> verifier(new chain_verifier());
    verifier->owner = ctx;
    verifier->given.reset(given != nullptr ? X509_chain_up_ref(given) : sk_X509_new_null());
    verifier->trust_id = trust_id;
    // The platform is asked about a TLS server, so it has no say on a peer in another role.
    verifier->platform = platform && trust_id == X509_TRUST_SSL_SERVER;
    if (verifier->given == nullptr) return false;

    // Reported here rather than as a refused handshake. Reading a certificate's trust can queue errors.
    error_scope errors;
    x509_stack_ptr probe(current_distrust(verifier.get(), store));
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
