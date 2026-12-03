/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sofia Rodrigues
*/

// Platform verification on macOS: Security framework trust evaluation.

#if defined(__APPLE__)

#include "runtime/openssl/trust_store/internal.h"

#include <AvailabilityMacros.h>
#include <Security/Security.h>
#include <CoreFoundation/CoreFoundation.h>
#include <memory>
#include <string>
#include <type_traits>

namespace lean {

STACK_OF(X509) * system_rejections(SSL_CTX *) {
    return nullptr;
}

// Makes the context trust the OS roots.
system_trust use_system_trust_store(SSL_CTX *, std::string *) {
    // The platform decides every chain the store cannot (see `install_chain_verifier`).
    return system_trust::used;
}

template<typename T> using cf_ptr = std::unique_ptr<std::remove_pointer_t<T>, released_by<CFRelease>>;

static bool append_sec_certificate(CFMutableArrayRef certs, X509 * cert) {
    unsigned char * der = nullptr;
    int len = i2d_X509(cert, &der);
    if (len < 0) return false;

    cf_ptr<CFDataRef> data(CFDataCreate(nullptr, der, len));
    OPENSSL_free(der);
    cf_ptr<SecCertificateRef> sec_cert(data != nullptr ? SecCertificateCreateWithData(nullptr, data.get()) : nullptr);
    if (sec_cert == nullptr) return false;

    CFArrayAppendValue(certs, sec_cert.get());
    return true;
}

// Leaf first, anchor last.
static CFArrayRef copy_evaluated_chain(SecTrustRef trust) {
#if MAC_OS_X_VERSION_MIN_REQUIRED >= 120000
    return SecTrustCopyCertificateChain(trust);
#else
    CFIndex n = SecTrustGetCertificateCount(trust);
    CFMutableArrayRef chain = CFArrayCreateMutable(nullptr, n, &kCFTypeArrayCallBacks);
    if (chain == nullptr) return nullptr;
    for (CFIndex i = 0; i < n; i++) CFArrayAppendValue(chain, SecTrustGetCertificateAtIndex(trust, i));
    return chain;
#endif
}

// Whether the chain reaches an anchor the platform trusts at all, Apple's TLS rules aside.
static bool reaches_platform_anchor(SecTrustRef trust) {
    cf_ptr<SecPolicyRef> basic(SecPolicyCreateBasicX509());
    // The fetch setting lives in the policies, so replacing them drops it.
    return basic != nullptr && SecTrustSetPolicies(trust, basic.get()) == errSecSuccess &&
           SecTrustSetNetworkFetchAllowed(trust, false) == errSecSuccess &&
           SecTrustEvaluateWithError(trust, nullptr);
}

// Apple reports a TLS rule breach (name, pinning, validity period, usage) ahead of an untrusted chain,
// so it only counts as such once the chain is known to reach a trusted anchor.
static int x509_error_for(SecTrustRef trust, CFErrorRef error, int store_error) {
    CFIndex code = error != nullptr ? CFErrorGetCode(error) : 0;

    switch (code) {
    case errSecCertificateExpired: return X509_V_ERR_CERT_HAS_EXPIRED;
    case errSecCertificateNotValidYet: return X509_V_ERR_CERT_NOT_YET_VALID;
    case errSecCertificateRevoked: return X509_V_ERR_CERT_REVOKED;
    }

    if (!reaches_platform_anchor(trust)) return untrusted_by_platform(store_error);
    if (code == errSecHostNameMismatch) return X509_V_ERR_HOSTNAME_MISMATCH;
    return X509_V_ERR_CERT_REJECTED;
}

// Apple's TLS policy for the peer's host name (null on failure). Apple applies pinned hosts and
// host-scoped Keychain settings only for a named peer and takes one name, so a peer allowed several, or
// one whose name cannot be read, gets none and is left to the OpenSSL pass. So is a peer expected at an
// address: OpenSSL gives back only the first of the addresses it allows.
static SecPolicyRef copy_ssl_policy(X509_VERIFY_PARAM * param) {
    char const * host = X509_VERIFY_PARAM_get0_host(param, 0);
    if (host == nullptr || !host_names_readable() || X509_VERIFY_PARAM_get0_host(param, 1) != nullptr) {
        return SecPolicyCreateSSL(true, nullptr);
    }

    cf_ptr<CFStringRef> name(CFStringCreateWithCString(nullptr, host, kCFStringEncodingUTF8));
    return name != nullptr ? SecPolicyCreateSSL(true, name.get()) : nullptr;
}

// The chain the system's evaluation (Keychain settings, Apple's CA policy) builds from `candidates`, leaf
// first. On rejection returns null and sets `*error`.
STACK_OF(X509) * platform_chain(X509_STORE_CTX * ctx, STACK_OF(X509) * candidates, int store_error,
                                int * error) {
    cf_ptr<CFMutableArrayRef> certs(CFArrayCreateMutable(nullptr, 0, &kCFTypeArrayCallBacks));
    if (certs == nullptr) return nullptr;
    for (int i = 0; i < sk_X509_num(candidates); i++) {
        // The system parses fewer certificates than OpenSSL. One it cannot take is left out, as it may
        // find a path without it, unless it is the leaf.
        if (!append_sec_certificate(certs.get(), sk_X509_value(candidates, i)) && i == 0) return nullptr;
    }

    cf_ptr<SecPolicyRef> policy(copy_ssl_policy(X509_STORE_CTX_get0_param(ctx)));

    // A null policy would drop the TLS rules.
    SecTrustRef raw_trust = nullptr;
    bool created = policy != nullptr &&
                   SecTrustCreateWithCertificates(certs.get(), policy.get(), &raw_trust) == errSecSuccess;
    cf_ptr<SecTrustRef> trust(raw_trust);

    // Fetching would download issuers the unauthenticated peer names, synchronously and unbounded.
    if (!created || SecTrustSetNetworkFetchAllowed(trust.get(), false) != errSecSuccess) return nullptr;

    CFErrorRef raw_error = nullptr;
    bool trusted = SecTrustEvaluateWithError(trust.get(), &raw_error);
    cf_ptr<CFErrorRef> cf_error(raw_error);
    if (!trusted) {
        *error = x509_error_for(trust.get(), cf_error.get(), store_error);
        return nullptr;
    }

    cf_ptr<CFArrayRef> evaluated(copy_evaluated_chain(trust.get()));
    x509_stack_ptr chain(sk_X509_new_null());
    if (evaluated == nullptr || chain == nullptr) return nullptr;

    for (CFIndex i = 0; i < CFArrayGetCount(evaluated.get()); i++) {
        cf_ptr<CFDataRef> der(SecCertificateCopyData((SecCertificateRef)CFArrayGetValueAtIndex(evaluated.get(), i)));
        if (der == nullptr || !push_der(chain.get(), CFDataGetBytePtr(der.get()), CFDataGetLength(der.get())))
            return nullptr;
    }

    return chain.release();
}

}

#endif
