/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sofia Rodrigues
*/

// What `verifier.cpp` and the platform files of this directory share.

#pragma once

#include "runtime/openssl/trust_store.h"

#ifndef LEAN_EMSCRIPTEN

#include <openssl/crypto.h>
#include <openssl/err.h>
#include <openssl/x509.h>
#include <openssl/x509_vfy.h>

namespace lean {

// The errors a call queues, apart from older ones: `last` is the latest (0 if it queued none), and they
// are dropped at the end of the scope, which libssl would otherwise read as the handshake's. OpenSSL's
// queue holds sixteen errors, so leaving them to build up would also push the caller's out.
struct error_scope {
    error_scope() {
        ERR_set_mark();
        ERR_raise(ERR_LIB_USER, 1);  // tells a new error from an older one; OpenSSL raises none in this library
    }

    ~error_scope() { ERR_pop_to_mark(); }

    unsigned long last() const {
        unsigned long error = ERR_peek_last_error();
        return ERR_GET_LIB(error) == ERR_LIB_USER ? 0 : error;
    }
};

// Whether a `TRUSTED CERTIFICATE` block rejects `cert` for the role `trust_id` (`X509_TRUST_SSL_SERVER` or
// `X509_TRUST_SSL_CLIENT`): it rejects the role's use, or any use. A block that only trusts the
// certificate for other uses is no rejection. It grants its own copy nothing for the role, which OpenSSL
// enforces where the store holds that copy, and says nothing against the key: a bundle may list a root
// plainly and again in such a block (NixOS's does), and the store then keeps the first.
inline bool rejected_for(X509 * cert, int trust_id) {
    int use = trust_id == X509_TRUST_SSL_CLIENT ? NID_client_auth : NID_server_auth;
    STACK_OF(ASN1_OBJECT) const * rejected = X509_get0_reject_objects(cert);  // const as of OpenSSL 4
    for (int i = 0; i < sk_ASN1_OBJECT_num(rejected); i++) {
        int nid = OBJ_obj2nid(sk_ASN1_OBJECT_value(rejected, i));
        if (nid == use || nid == NID_anyExtendedKeyUsage) return true;
    }
    return false;
}

#if defined(__APPLE__) || defined(LEAN_WINDOWS)

// OpenSSL 4.0.0 to 4.0.3 and 4.1.0 copy a verification's host names without their terminator, so there a
// name from `X509_VERIFY_PARAM_get0_host` cannot be read. OpenSSL's own name check goes by length and is
// unaffected.
inline bool host_names_readable(unsigned long version = OpenSSL_version_num()) {
    bool unterminated = (version >= 0x40000000UL && version < 0x40000040UL) ||
                        (version >= 0x40100000UL && version < 0x40100010UL);
    return !unterminated;
}

// For a chain the platform refused as reaching no root it trusts. OpenSSL's error is kept when it says
// something about the chain; when it only says the store had no anchor (the platform's roots are never
// in the store), the platform's refusal is reported, which also tells the caller who decided.
inline int untrusted_by_platform(int store_error) {
    switch (store_error) {
    case X509_V_OK:
    case X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT:
    case X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY:
    case X509_V_ERR_UNABLE_TO_VERIFY_LEAF_SIGNATURE:
    case X509_V_ERR_DEPTH_ZERO_SELF_SIGNED_CERT:
    case X509_V_ERR_SELF_SIGNED_CERT_IN_CHAIN:
        return X509_V_ERR_CERT_UNTRUSTED;
    default:
        return store_error;
    }
}

inline bool push_der(STACK_OF(X509) * sk, unsigned char const * der, long len) {
    X509 * cert = d2i_X509(nullptr, &der, len);
    if (cert != nullptr && sk_X509_push(sk, cert) > 0) return true;
    X509_free(cert);
    return false;
}

// Defined in `macos.cpp` and `windows.cpp`: the chain, leaf first, that the platform's verification builds
// from `candidates` (also leaf first). On rejection returns null and sets `*error`, keeping `store_error`
// (OpenSSL's reason) where the platform's says nothing more; where the platform cannot judge the chain or
// memory runs out, returns null and leaves `*error` alone.
STACK_OF(X509) * platform_chain(X509_STORE_CTX * ctx, STACK_OF(X509) * candidates, int store_error,
                                int * error);

#endif

}

#endif
