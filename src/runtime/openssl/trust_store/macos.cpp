/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sofia Rodrigues
*/

// Platform verification on macOS: Security framework trust evaluation.

#if defined(__APPLE__)

#include "runtime/openssl/trust_store/internal.h"

#include <Security/Security.h>
#include <CoreFoundation/CoreFoundation.h>
#include <ctime>
#include <dlfcn.h>
#include <memory>
#include <type_traits>

extern "C" void * objc_autoreleasePoolPush(void);
extern "C" void objc_autoreleasePoolPop(void * pool);

namespace lean {

// Linking the frameworks would slow the start of every Lean program, so the functions used here are loaded
// when first needed. In this namespace their names are those of pointers to them.
#define FOR_EACH_FRAMEWORK_FUNCTION(F) \
    F(CFArrayAppendValue) F(CFArrayCreateMutable) F(CFDataCreate) F(CFDataGetBytePtr) F(CFDataGetLength) \
    F(CFErrorGetCode) F(CFRelease) F(CFStringCreateWithCString) \
    F(SecCertificateCopyData) F(SecCertificateCreateWithData) F(SecPolicyCreateBasicX509) F(SecPolicyCreateSSL) \
    F(SecTrustCopyCustomAnchorCertificates) F(SecTrustCreateWithCertificates) F(SecTrustEvaluateWithError) \
    F(SecTrustGetCertificateAtIndex) F(SecTrustGetCertificateCount) F(SecTrustGetTrustResult) \
    F(SecTrustSetAnchorCertificates) F(SecTrustSetNetworkFetchAllowed) \
    F(objc_autoreleasePoolPop) F(objc_autoreleasePoolPush)

// `SecTrustGetCertificateAtIndex` is deprecated for a function that macOS 11 lacks.
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"

#define DECLARE(name) static decltype(&::name) name = nullptr;

FOR_EACH_FRAMEWORK_FUNCTION(DECLARE)
#undef DECLARE
#pragma clang diagnostic pop
static CFArrayCallBacks const * array_callbacks = nullptr;  // `kCFTypeArrayCallBacks`

// Whether all of the above are loaded, which nothing below checks again.
static bool load_frameworks() {
    static bool const loaded = [] {
        // Also finds the names of the libraries Security depends on.
        void * security = dlopen("/System/Library/Frameworks/Security.framework/Security", RTLD_LAZY | RTLD_LOCAL);
        if (security == nullptr) return false;
        auto load = [&](auto & pointer, char const * name) {
            pointer = reinterpret_cast<std::remove_reference_t<decltype(pointer)>>(dlsym(security, name));
            return pointer != nullptr;
        };
        bool ok = load(array_callbacks, "kCFTypeArrayCallBacks");
#define LOAD(name) ok = load(name, #name) && ok;
        FOR_EACH_FRAMEWORK_FUNCTION(LOAD)
#undef LOAD
        return ok;
    }();
    return loaded;
}

static void cf_release(CFTypeRef object) { CFRelease(object); }
template<typename T> using cf_ptr = std::unique_ptr<std::remove_pointer_t<T>, released_by<cf_release>>;

// The system autoreleases the errors it reports, which a thread without a pool keeps until it exits.
struct autorelease_pool {
    void * pool = objc_autoreleasePoolPush();
    ~autorelease_pool() { objc_autoreleasePoolPop(pool); }
};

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

// The certificates of a trust that was evaluated, leaf first and anchor last (null on failure).
static STACK_OF(X509) * evaluated_chain(SecTrustRef trust) {
    x509_stack_ptr chain(sk_X509_new_null());
    if (chain == nullptr) return nullptr;

    CFIndex n = SecTrustGetCertificateCount(trust);
    for (CFIndex i = 0; i < n; i++) {
        SecCertificateRef cert = SecTrustGetCertificateAtIndex(trust, i);
        cf_ptr<CFDataRef> der(cert != nullptr ? SecCertificateCopyData(cert) : nullptr);
        if (der == nullptr || !push_der(chain.get(), CFDataGetBytePtr(der.get()), CFDataGetLength(der.get())))
            return nullptr;
    }
    return chain.release();
}

static SecTrustResultType result_of(SecTrustRef trust) {
    SecTrustResultType result = kSecTrustResultInvalid;
    return SecTrustGetTrustResult(trust, &result) == errSecSuccess ? result : kSecTrustResultInvalid;
}

// Apple calls a certificate outside its validity period expired also when it is not valid yet: the first
// such certificate of the chain it built tells which.
static int validity_error(SecTrustRef trust) {
    x509_stack_ptr chain(evaluated_chain(trust));
    time_t now = time(nullptr);
    for (int i = 0; i < sk_X509_num(chain.get()); i++) {
        X509 * cert = sk_X509_value(chain.get(), i);
        if (ASN1_TIME_cmp_time_t(X509_get0_notBefore(cert), now) > 0) return X509_V_ERR_CERT_NOT_YET_VALID;
        if (ASN1_TIME_cmp_time_t(X509_get0_notAfter(cert), now) < 0) return X509_V_ERR_CERT_HAS_EXPIRED;
    }
    return X509_V_ERR_CERT_HAS_EXPIRED;
}

// Whether the chain the evaluation of `trust` built, `chain`, ends at a root the system trusts. Apple
// refuses some faults of a chain's certificates ahead of its trust, and an evaluation of the whole chain
// under another policy refuses them too, so the root is evaluated alone (with the anchors `trust` was
// given, if any). One outside its validity period is still an anchor.
static bool reaches_anchor(SecTrustRef trust, STACK_OF(X509) * chain) {
    int n = chain != nullptr ? sk_X509_num(chain) : 0;
    cf_ptr<CFMutableArrayRef> root(CFArrayCreateMutable(nullptr, 0, array_callbacks));
    cf_ptr<SecPolicyRef> basic(SecPolicyCreateBasicX509());
    if (n == 0 || root == nullptr || basic == nullptr || !append_sec_certificate(root.get(), sk_X509_value(chain, n - 1))) {
        return false;
    }
    SecTrustRef raw_alone = nullptr;
    if (SecTrustCreateWithCertificates(root.get(), basic.get(), &raw_alone) != errSecSuccess) return false;
    cf_ptr<SecTrustRef> alone(raw_alone);
    CFArrayRef raw_anchors = nullptr;
    if (SecTrustCopyCustomAnchorCertificates(trust, &raw_anchors) == errSecSuccess && raw_anchors != nullptr) {
        cf_ptr<CFArrayRef> anchors(raw_anchors);
        if (SecTrustSetAnchorCertificates(alone.get(), anchors.get()) != errSecSuccess) return false;
    }
    if (SecTrustSetNetworkFetchAllowed(alone.get(), false) != errSecSuccess) return false;

    CFErrorRef raw_error = nullptr;
    bool trusted = SecTrustEvaluateWithError(alone.get(), &raw_error);
    cf_ptr<CFErrorRef> error(raw_error);
    CFIndex code = error != nullptr ? CFErrorGetCode(error.get()) : 0;
    return trusted || code == errSecCertificateExpired || code == errSecCertificateNotValidYet;
}

// The error for `trust`, which the TLS policy refused with `code`. Apple reports the first breach in its
// own order: revocation and some faults of the certificates (constraints, extensions, key sizes,
// digests), whether or not the chain reaches an anchor, then an untrusted chain, the certificate's usage,
// its name, its validity period. So a usage, a name or a period is reported for a chain that reaches an
// anchor, and for any other code the root the evaluation ended at tells whether the chain does.
static int x509_error_for(SecTrustRef trust, CFIndex code, int store_error) {
    // Asking for the result can evaluate again. Anything but a refusal is no verdict: the system could
    // not evaluate (a sandbox keeps it from its trust daemon), or does so only now.
    SecTrustResultType result = result_of(trust);
    if (result != kSecTrustResultDeny && result != kSecTrustResultRecoverableTrustFailure &&
        result != kSecTrustResultFatalTrustFailure) {
        return store_error;
    }

    switch (code) {
    case errSecCertificateExpired: case errSecCertificateNotValidYet: return validity_error(trust);
    case errSecCertificateRevoked: return X509_V_ERR_CERT_REVOKED;
    case errSecInvalidExtendedKeyUsage: return X509_V_ERR_INVALID_PURPOSE;
    case errSecHostNameMismatch: return X509_V_ERR_HOSTNAME_MISMATCH;
    }

    x509_stack_ptr chain(evaluated_chain(trust));
    return reaches_anchor(trust, chain.get()) ? X509_V_ERR_CERT_REJECTED : untrusted_by_platform(store_error);
}

// Apple's TLS policy for the peer's host name (null on failure). Apple applies pinned hosts and
// host-scoped Keychain settings only for a named peer and takes one name, so a peer allowed several, or
// one whose name cannot be read, gets none and is left to the OpenSSL pass. So is a name with a leading
// dot, by which OpenSSL means any subdomain and Apple a name no certificate has, and a peer expected at
// an address: OpenSSL gives back only the first of the addresses it allows.
static SecPolicyRef copy_ssl_policy(X509_VERIFY_PARAM * param) {
    char const * host = X509_VERIFY_PARAM_get0_host(param, 0);
    if (host == nullptr || !host_names_readable() || host[0] == '.' ||
        X509_VERIFY_PARAM_get0_host(param, 1) != nullptr) {
        return SecPolicyCreateSSL(true, nullptr);
    }

    cf_ptr<CFStringRef> name(CFStringCreateWithCString(nullptr, host, kCFStringEncodingUTF8));
    return name != nullptr ? SecPolicyCreateSSL(true, name.get()) : nullptr;
}

// A trust for `candidates` (leaf first) under Apple's TLS policy, to be evaluated (null on failure).
static SecTrustRef copy_trust(STACK_OF(X509) * candidates, X509_VERIFY_PARAM * param) {
    cf_ptr<CFMutableArrayRef> certs(CFArrayCreateMutable(nullptr, 0, array_callbacks));
    if (certs == nullptr) return nullptr;
    for (int i = 0; i < sk_X509_num(candidates); i++) {
        // The system parses fewer certificates than OpenSSL. One it cannot take is left out, as it may
        // find a path without it, unless it is the leaf.
        if (!append_sec_certificate(certs.get(), sk_X509_value(candidates, i)) && i == 0) return nullptr;
    }

    // A null policy would drop the TLS rules.
    cf_ptr<SecPolicyRef> policy(copy_ssl_policy(param));
    SecTrustRef raw_trust = nullptr;
    if (policy == nullptr || SecTrustCreateWithCertificates(certs.get(), policy.get(), &raw_trust) != errSecSuccess) {
        return nullptr;
    }
    cf_ptr<SecTrustRef> trust(raw_trust);

    // Fetching would download issuers the unauthenticated peer names, synchronously and unbounded.
    if (SecTrustSetNetworkFetchAllowed(trust.get(), false) != errSecSuccess) return nullptr;
    return trust.release();
}

// The chain the evaluation of `trust` builds, leaf first. On rejection returns null and sets `*error`.
static STACK_OF(X509) * evaluate(SecTrustRef trust, int store_error, int * error) {
    CFErrorRef raw_error = nullptr;
    bool trusted = SecTrustEvaluateWithError(trust, &raw_error);
    cf_ptr<CFErrorRef> cf_error(raw_error);
    if (!trusted) {
        *error = x509_error_for(trust, cf_error != nullptr ? CFErrorGetCode(cf_error.get()) : 0, store_error);
        return nullptr;
    }

    // Reading the chain can evaluate again, so the verdict is read after it.
    x509_stack_ptr chain(evaluated_chain(trust));
    SecTrustResultType result = result_of(trust);
    bool still_trusted = result == kSecTrustResultProceed || result == kSecTrustResultUnspecified;
    return still_trusted ? chain.release() : nullptr;
}

// The system's evaluation (Keychain settings, Apple's CA policy), which also refuses a certificate the
// system knows to be revoked. Apple asks most certificates for proofs of certificate transparency, and is
// given only those embedded in the certificate.
STACK_OF(X509) * platform_chain(X509_STORE_CTX * ctx, STACK_OF(X509) * candidates, int store_error, int * error) {
    if (!load_frameworks()) return nullptr;
    autorelease_pool pool;
    cf_ptr<SecTrustRef> trust(copy_trust(candidates, X509_STORE_CTX_get0_param(ctx)));
    return trust != nullptr ? evaluate(trust.get(), store_error, error) : nullptr;
}

}

#endif
