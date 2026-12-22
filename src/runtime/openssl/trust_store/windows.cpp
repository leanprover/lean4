/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sofia Rodrigues
*/

// Platform verification on Windows: the CryptoAPI chain engine.

#if defined(LEAN_WINDOWS)

// Before OpenSSL's headers, which undefine the names `wincrypt.h` takes from them.
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#define NOMINMAX
#include <windows.h>
#include <wincrypt.h>

#include "runtime/openssl/trust_store/internal.h"

#include <memory>

namespace lean {

// Defined by `wininet.h` and newer SDKs, which older MinGW headers lack.
#ifndef SECURITY_FLAG_IGNORE_CERT_CN_INVALID
#define SECURITY_FLAG_IGNORE_CERT_CN_INVALID 0x00001000
#endif
#ifndef CERT_CHAIN_DISABLE_AIA
#define CERT_CHAIN_DISABLE_AIA 0x00002000
#endif

static void close_cert_store(HCERTSTORE store) { CertCloseStore(store, 0); }
static void free_cert_context(CERT_CONTEXT const * cert) { CertFreeCertificateContext(cert); }
static void free_chain_context(CERT_CHAIN_CONTEXT const * chain) { CertFreeCertificateChain(chain); }

// A chain that reaches no trusted root is refused for that, whatever else the policy reports first.
static int x509_error_for(CERT_CHAIN_POLICY_STATUS const & status, CERT_CHAIN_CONTEXT const * chain,
                          int store_error) {
    if ((chain->TrustStatus.dwErrorStatus & (CERT_TRUST_IS_UNTRUSTED_ROOT | CERT_TRUST_IS_PARTIAL_CHAIN)) != 0) {
        return untrusted_by_platform(store_error);
    }
    // An `HRESULT`, whose error constants are negative.
    switch (static_cast<HRESULT>(status.dwError)) {
    // Also reported for a certificate not valid yet: the one the status points at.
    case CERT_E_EXPIRED: {
        LONG c = status.lChainIndex, e = status.lElementIndex;
        bool located = c >= 0 && (DWORD)c < chain->cChain && e >= 0 && (DWORD)e < chain->rgpChain[c]->cElement;
        bool early = located &&
                     CertVerifyTimeValidity(nullptr, chain->rgpChain[c]->rgpElement[e]->pCertContext->pCertInfo) < 0;
        return early ? X509_V_ERR_CERT_NOT_YET_VALID : X509_V_ERR_CERT_HAS_EXPIRED;
    }
    case CERT_E_REVOKED: case CRYPT_E_REVOKED: return X509_V_ERR_CERT_REVOKED;
    case CERT_E_WRONG_USAGE: return X509_V_ERR_INVALID_PURPOSE;
    case CERT_E_UNTRUSTEDROOT: case CERT_E_UNTRUSTEDTESTROOT: case CERT_E_CHAINING:
        return untrusted_by_platform(store_error);
    }

    // Among others: a fault of a certificate, a distrusted certificate, or a root not trusted for server
    // authentication.
    return X509_V_ERR_CERT_REJECTED;
}

// The chain the Windows chain engine `engine` builds from `candidates`, leaf first, checked against the
// `Disallowed` store, allowed uses and the SSL server policy; names are left to the OpenSSL pass. A null
// engine is the user's own, which trusts the system's roots.
static STACK_OF(X509) * chain_from(HCERTCHAINENGINE engine, STACK_OF(X509) * candidates, int store_error,
                                   int * error) {
    std::unique_ptr<void, released_by<close_cert_store>> extra(
        CertOpenStore(CERT_STORE_PROV_MEMORY, 0, 0, CERT_STORE_CREATE_NEW_FLAG, nullptr));
    if (extra == nullptr) return nullptr;

    // Declared after the store, so released before it: an open context keeps a store alive.
    std::unique_ptr<CERT_CONTEXT const, released_by<free_cert_context>> leaf;

    for (int i = 0; i < sk_X509_num(candidates); i++) {
        unsigned char * der = nullptr;
        int len = i2d_X509(sk_X509_value(candidates, i), &der);
        if (len < 0) continue;

        // An intermediate CryptoAPI cannot parse is left out; the engine may find another path.
        CERT_CONTEXT const * added = nullptr;
        CertAddEncodedCertificateToStore(extra.get(), X509_ASN_ENCODING, der, (DWORD)len,
                                         CERT_STORE_ADD_ALWAYS, i == 0 ? &added : nullptr);
        OPENSSL_free(der);
        if (i == 0) leaf.reset(added);
    }

    if (leaf == nullptr) return nullptr;

    LPSTR server_auth[] = { const_cast<LPSTR>(szOID_PKIX_KP_SERVER_AUTH) };
    CERT_CHAIN_PARA para = {};
    para.cbSize = sizeof(para);
    para.RequestedUsage.dwType = USAGE_MATCH_TYPE_AND;
    para.RequestedUsage.Usage.cUsageIdentifier = 1;
    para.RequestedUsage.Usage.rgpszUsageIdentifier = server_auth;

    // Issuers the peer names are not downloaded. A root Windows trusts but has not installed yet still
    // is, as is its list of trusted and disallowed roots when that is out of date, from Microsoft's update
    // servers, which can hold the handshake as long as Windows allows.
    CERT_CHAIN_CONTEXT const * raw_chain = nullptr;
    if (!CertGetCertificateChain(engine, leaf.get(), nullptr, extra.get(), &para, CERT_CHAIN_DISABLE_AIA,
                                 nullptr, &raw_chain) || raw_chain == nullptr) {
        return nullptr;
    }
    std::unique_ptr<CERT_CHAIN_CONTEXT const, released_by<free_chain_context>> chain_ctx(raw_chain);

    SSL_EXTRA_CERT_CHAIN_POLICY_PARA ssl_para = {};
    ssl_para.cbSize = sizeof(ssl_para);
    ssl_para.dwAuthType = AUTHTYPE_SERVER;
    ssl_para.fdwChecks = SECURITY_FLAG_IGNORE_CERT_CN_INVALID;
    CERT_CHAIN_POLICY_PARA policy = {};
    policy.cbSize = sizeof(policy);
    policy.pvExtraPolicyPara = &ssl_para;
    CERT_CHAIN_POLICY_STATUS status = {};
    status.cbSize = sizeof(status);

    if (!CertVerifyCertificateChainPolicy(CERT_CHAIN_POLICY_SSL, chain_ctx.get(), &policy, &status)) return nullptr;
    if (status.dwError != 0) {
        *error = x509_error_for(status, chain_ctx.get(), store_error);
        return nullptr;
    }
    // The policy is not documented to report every fault the engine found in the chain (a certificate in
    // `Disallowed` among them). Validity periods that do not nest are none.
    if ((chain_ctx->TrustStatus.dwErrorStatus & ~static_cast<DWORD>(CERT_TRUST_IS_NOT_TIME_NESTED)) != 0) {
        *error = X509_V_ERR_CERT_REJECTED;
        return nullptr;
    }

    x509_stack_ptr chain(sk_X509_new_null());
    if (chain == nullptr || chain_ctx->cChain == 0) return nullptr;

    CERT_SIMPLE_CHAIN const * simple = chain_ctx->rgpChain[0];
    for (DWORD i = 0; i < simple->cElement; i++) {
        CERT_CONTEXT const * cert = simple->rgpElement[i]->pCertContext;
        if (!push_der(chain.get(), cert->pbCertEncoded, (long)cert->cbCertEncoded)) return nullptr;
    }

    return chain.release();
}

STACK_OF(X509) * platform_chain(X509_STORE_CTX *, STACK_OF(X509) * candidates, int store_error, int * error) {
    return chain_from(nullptr, candidates, store_error, error);
}

}

#endif
