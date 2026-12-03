/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sofia Rodrigues
*/
#pragma once

#include <lean/lean.h>
#include "runtime/openssl.h"

#ifndef LEAN_EMSCRIPTEN
#include <openssl/ssl.h>
#include <memory>
#include <string>
#endif

namespace lean {

#ifndef LEAN_EMSCRIPTEN

// What `use_system_trust_store` made of the platform's root certificates.
enum class system_trust {
    used,    // the context trusts them
    absent,  // the system has none, and the store is as it was
    failed,  // they are there and could not all be read or added
};

// Makes `ctx` trust the platform's root certificates, setting `*detail` to the cause unless they are
// `used`. Anchors in the store stay trusted. On macOS and Windows the platform anchors never enter the
// store: `install_chain_verifier` hands chains the store cannot establish to the system's own
// verification. Elsewhere the system's bundles and hash directories are read, and a read that can be used
// is kept for the process. A system that has no certificate is `absent`, which a caller with certificates
// of its own can go on from. Roots have `failed` if one of their files is there and cannot be read to its
// end (it is corrupt, a read fails, or memory or file descriptors ran out), as a rejection may be among
// what was not read, or if memory ran out while adding them, which leaves some in the store: the context
// is then not to be used, and the next call reads them again. No environment variable is read: a caller
// honouring `SSL_CERT_FILE` and `SSL_CERT_DIR` loads them instead of calling this, which the message
// for `absent` assumes.
system_trust use_system_trust_store(SSL_CTX * ctx, std::string * detail);

// The certificates in the system's bundles and hash directories that a `TRUSTED CERTIFICATE` block
// rejects, recorded on `ctx` (which owns them) by `use_system_trust_store` (null if it was not called,
// and on macOS and Windows). `install_chain_verifier` distrusts their keys even where the store kept
// another copy of the certificate, or reads the file only on lookup.
STACK_OF(X509) * system_rejections(SSL_CTX * ctx);

inline void free_x509_stack(STACK_OF(X509) * sk) { sk_X509_pop_free(sk, X509_free); }
using x509_stack_ptr = std::unique_ptr<STACK_OF(X509), released_by<free_x509_stack>>;

// Pushes `cert` onto `sk`, taking a reference.
bool push_ref(STACK_OF(X509) * sk, X509 * cert);

// Whether `cert` carries the key of a certificate in `distrusted`.
bool has_distrusted_key(STACK_OF(X509) * distrusted, X509 * cert);

// Installs the verify callback of a verifying context: it refuses any chain through the key of a
// certificate in `distrusted` (the distrusting blocks the caller's material held, whichever copy the
// store kept), or of one that the store the peer is verified against or `system_rejections(ctx)` rejects
// for `trust_id` (the peer's role). The store's rejections are read at each verification, so certificates
// added after this call count too, also those the verification itself reads from a hash directory;
// `store` is read now only to report allocation failure.
// With `platform` (the platform's anchors are trusted) it defers chains the store cannot establish to the
// system on macOS and Windows, which only judges TLS servers: `platform` is ignored for any other
// `trust_id`. A chain the system accepts is remembered for five minutes per context, so a change to the
// system's own trust can take that long to apply; OpenSSL still checks names, validity and distrust on
// every handshake. The system never sees a chain the store establishes, so an anchor in the store is
// trusted even where the system distrusts it. No revocation is checked. Returns false on
// allocation failure.
bool install_chain_verifier(SSL_CTX * ctx, X509_STORE * store, int trust_id, bool platform,
                            STACK_OF(X509) * distrusted);

#endif

}
