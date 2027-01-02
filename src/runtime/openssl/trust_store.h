/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sofia Rodrigues
*/
#pragma once

#include <lean/lean.h>
#include "runtime/util.h"

#ifndef LEAN_EMSCRIPTEN
#include <openssl/ssl.h>
#include <memory>
#include <string>
#endif

namespace lean {

#ifndef LEAN_EMSCRIPTEN

// What `use_system_trust_store` made of the platform's root certificates.
enum class system_trust {
    used,    // the context trusts them (on macOS and Windows: once `install_chain_verifier` defers to them)
    absent,  // the system has none, and the store is as it was
    failed,  // they are there and could not all be read or added
};

// Makes `ctx` trust the platform's root certificates, setting `detail` to the cause unless they are
// `used`. The store keeps the anchors it has. On macOS and Windows the platform anchors never enter the
// store: `install_chain_verifier` hands chains the store cannot establish to the system's own
// verification, when its `platform` is set, which it is to be exactly when this answered `used`. Elsewhere
// the system's bundles and hash directories are read, with the rejections of p11-kit's bundle of OpenSSL
// trust settings, and a read that can be used is kept for the process. The store reads a hash directory on
// lookup, as OpenSSL alone does: the first handshakes to look up, at the same time, a subject the
// directory has several certificates of can find no issuer. A system that has no certificate is `absent`,
// which a caller with certificates of its own can go on from. Roots have `failed` if one of their files is
// there and cannot be read to its end (it is corrupt, a read fails, or memory or file descriptors ran
// out), as a rejection may be among what was not read, or if memory ran out while adding them, which
// leaves some in the store: the context is then not to be used (the rejections that were read are recorded
// all the same, memory allowing), and the next call tries again. A file the process is denied access to
// counts as not there, since that is how a sandbox hides one: its rejections are not known. No environment
// variable is read: a caller honouring `SSL_CERT_FILE` and `SSL_CERT_DIR` loads them instead of calling
// this, which the message for `absent` assumes. Not to be called while a handshake of `ctx` may be
// verifying.
system_trust use_system_trust_store(SSL_CTX * ctx, std::string & detail);

// The certificates in the system's bundles, hash directories and p11-kit trust bundle that a
// `TRUSTED CERTIFICATE` block rejects, recorded on `ctx` (which owns them) by `use_system_trust_store`
// (null if it was not called, and on macOS and Windows). `install_chain_verifier` distrusts their keys even where the
// store kept another copy of the certificate, or reads the file only on lookup.
STACK_OF(X509) * system_rejections(SSL_CTX * ctx);

inline void free_x509_stack(STACK_OF(X509) * sk) { sk_X509_pop_free(sk, X509_free); }
using x509_stack_ptr = std::unique_ptr<STACK_OF(X509), released_by<free_x509_stack>>;

// Pushes `cert` onto `sk`, taking a reference.
bool push_ref(STACK_OF(X509) * sk, X509 * cert);

// Whether `cert` carries the key of a certificate in `distrusted`.
bool has_distrusted_key(STACK_OF(X509) * distrusted, X509 * cert);

// Installs the certificate verification of a verifying context (its `SSL_CTX_set_cert_verify_callback`,
// which is not to be set again afterwards): it refuses any chain through the key of a certificate in
// `distrusted` (null for none; the distrusting blocks the caller's material held, whichever copy the
// store kept), or of one that the store the peer is verified against or `system_rejections(ctx)` rejects
// for the peer's role. A rejection is one a `TRUSTED CERTIFICATE` block states, of the role's use or of
// any use. A block that only trusts a certificate for other uses is none: OpenSSL holds the copy the store
// keeps to the uses it lists (the first copy, where a bundle lists a certificate twice), and the key stays
// trusted through any other certificate.
// The role is the one `trust_id` gives (`X509_TRUST_SSL_SERVER` or `X509_TRUST_SSL_CLIENT`; it does not
// set the session's own purpose or trust), and also the one the session's side implies (a client's for a
// session that accepts connections, a server's for one that connects) should the two differ: a
// certificate rejected for either of the two is then distrusted. The store's rejections are read at
// each verification, so certificates added after this call count too, also those the verification itself
// reads from a hash directory; `store` (null for none) is read now only to report allocation failure. A
// hash directory's file is read only for the subject of a certificate on the chain, so the rejections of
// a directory the caller adds to the store are to be passed in `distrusted`. The same distrust holds for
// the raw public key of a peer that sends one in place of a certificate, and for a key that a DANE record
// gives as the issuer of the chain's last certificate.
//
// The peer's name is checked, here as by OpenSSL alone, only if the session's verification settings hold
// it (`SSL_set1_host` and the like): the name a client sends for the server to choose its certificate by
// checks nothing.
//
// With `platform` (the platform's anchors are trusted) it defers the chain of a server that the store
// does not accept to the system on macOS and Windows, unless the store refuses it only for the peer's
// name or the session does not verify its peer. The system only judges TLS servers: `platform` is ignored
// for any other `trust_id`, and for a session that accepts connections. OpenSSL then verifies the peer
// again along the system's chain, trusting that chain's last certificate whatever the session's trust
// setting says and no other, under the session's other settings, its `SSL_set_verify` callback and DANE
// records and the store's revocation lists, and checks what that establishes for distrust. Such a
// callback is so called for the store's failure first, then along the system's chain; one that lets the
// store's failure pass keeps the system from being asked. A chain the system accepts is remembered for
// five minutes per context, so a change to the system's own trust can take that long to apply. The
// system never sees a chain the store accepts, so an anchor in the store is trusted even where the
// system distrusts it. The system is asked on the handshake's thread, and can block it: on macOS it is
// another process, and Windows may download a root.
//
// The system fetches no certificate the server left out: a chain missing an intermediate the system does
// not hold is refused, as OpenSSL alone refuses it. A refusal of the system's gives one of the reasons
// both systems tell apart: a revoked certificate, one outside its validity period, a name or a use the
// certificate does not allow, a chain that reaches no root the system trusts, or, for anything else, a
// rejected chain (a fault of the chain's certificates, or a rule of the system's own for TLS servers:
// macOS refuses a certificate valid for more than 825 days, also under a root the user added, and one
// without the proofs of certificate transparency it asks of public roots, of which it is given only those
// embedded in the certificate). libssl carries the reason as the session's verify result:
// `X509_V_ERR_CERT_REVOKED`, `X509_V_ERR_CERT_HAS_EXPIRED` or `X509_V_ERR_CERT_NOT_YET_VALID`,
// `X509_V_ERR_HOSTNAME_MISMATCH`, `X509_V_ERR_INVALID_PURPOSE`, `X509_V_ERR_CERT_UNTRUSTED` (or the
// store's own reason, where it says something about the chain), and `X509_V_ERR_CERT_REJECTED`.
//
// Revocation is checked only as the session's settings ask, against the store's lists; macOS also refuses
// a certificate it knows to be revoked. A session set to check stapled OCSP responses is not deferred to
// the system, along whose chain OpenSSL cannot verify a response: it refuses every chain the store does
// not accept.
//
// A resumed session is not verified again, so a session is to be offered only to the peer and under the
// trust it was established with. Replaces the verifier of an earlier call; not to be called while a
// handshake of `ctx` may be verifying. Returns false on allocation failure, which leaves an earlier
// verifier in place.
bool install_chain_verifier(SSL_CTX * ctx, X509_STORE * store, int trust_id, bool platform,
                            STACK_OF(X509) * distrusted);

#endif

}
