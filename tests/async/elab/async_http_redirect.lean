/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
import Std.Http.Protocol.H1

open Std.Http
open Std.Http.Protocol.H1

/-!
# Redirect planning tests

Exercises the pure redirect-decision logic in `Std.Http.Protocol.H1.decideRedirect`
(PR #13901). Each `#guard` asserts an observable outcome of `decideRedirect` against
the RFC 9110 §15.4 / RFC 9112 §3.2 rules: when a redirect is followed vs. terminal,
how the method is chosen, how the target is rewritten, and how headers are scrubbed.
-/

/-- Base origin all tests redirect away from: `http://example.com/a/b` (port 80). -/
private def base : URI := URI.parse! "http://example.com/a/b"

private def origin : URI.Origin :=
  { scheme := base.scheme, host := base.host?.get!, port := base.port }

private def mkReq (method : Method) (headers : Headers := .empty) (version : Version := .v11) :
    Request.Head :=
  { method, version, uri := base.originTarget, headers }

private def withLocation (loc : String) : Headers :=
  Headers.empty.insert .location (Header.Value.ofString! loc)

private def credHeaders : Headers :=
  Headers.empty
    |>.insert .host (Header.Value.ofString! "example.com")
    |>.insert .authorization (Header.Value.ofString! "Bearer secret")
    |>.insert .cookie (Header.Value.ofString! "sid=abc")

private def contentHeaders : Headers :=
  Headers.empty
    |>.insert .contentType (Header.Value.ofString! "text/plain")
    |>.insert .contentLength (Header.Value.ofString! "3")

private def isDone : RedirectOutcome → Bool
  | .done => true
  | .follow _ => false

private def plan? : RedirectOutcome → Option RedirectPlan
  | .follow p => some p
  | .done => none

private def isEmptyBody : RedirectBodyAction → Bool
  | .empty => true
  | .replay => false

private def isReplayBody : RedirectBodyAction → Bool
  | .replay => true
  | .empty => false

/-! ## Terminal responses (`.done`) -/

-- A non-3xx status is never a redirect.
#guard isDone (decideRedirect origin (mkReq .get) true .ok (withLocation "/x"))

-- A 3xx status with no `Location` header cannot be followed.
#guard isDone (decideRedirect origin (mkReq .get) true .found Headers.empty)

-- SSRF guard: a `Location` resolving to a non-http(s) scheme is rejected.
#guard isDone (decideRedirect origin (mkReq .get) true .found (withLocation "file:///etc/passwd"))

-- 305 Use Proxy / 306 Unused / 304 Not Modified / 300 Multiple Choices are terminal.
#guard isDone (decideRedirect origin (mkReq .get) true .useProxy (withLocation "/x"))
#guard isDone (decideRedirect origin (mkReq .get) true .unused (withLocation "/x"))
#guard isDone (decideRedirect origin (mkReq .get) true .notModified (withLocation "/x"))
#guard isDone (decideRedirect origin (mkReq .get) true .multipleChoices (withLocation "/x"))

-- An unrecognized 3xx is treated as 300 (RFC 9110 §15), so it is terminal too.
#guard [309, 399].all fun n =>
  isDone (decideRedirect origin (mkReq .get) true (Status.ofCode none n).get! (withLocation "/x"))

-- `///evil.com/x` has an empty authority, so it names no host (RFC 9110 §4.2.1).
#guard isDone (decideRedirect origin (mkReq .get) true .found (withLocation "///evil.com/x"))

-- 301/302 keep every method but POST (RFC 9110 §15.4.2), so a PUT whose body cannot be replayed
-- is terminal.
#guard isDone (decideRedirect origin (mkReq .put) false .movedPermanently (withLocation "/x"))
#guard isDone (decideRedirect origin (mkReq .patch) false .found (withLocation "/x"))

-- 307/308 preserve the method, so a non-GET/HEAD request with a non-replayable body is terminal.
#guard isDone (decideRedirect origin (mkReq .post) false .temporaryRedirect (withLocation "/x"))

-- A redirect that keeps GET resends the original request (RFC 9110 §15.4), so one whose content
-- cannot be replayed is terminal as well.
#guard [Status.movedPermanently, .found, .seeOther, .temporaryRedirect, .permanentRedirect].all
  fun status => isDone (decideRedirect origin (mkReq .get) false status (withLocation "/x"))

-- A CONNECT target is the authority to tunnel to (RFC 9110 §9.3.6), which no redirected target can
-- express, so no 3xx is followed, whether it keeps the method or changes it.
private def connectReq : Request.Head :=
  { method := .connect, version := .v11, uri := RequestTarget.parse! "example.com:443" }

#guard [Status.movedPermanently, .found, .seeOther, .temporaryRedirect, .permanentRedirect].all
  fun status => isDone (decideRedirect origin connectReq true status (withLocation "/x"))
#guard isDone (decideRedirect origin connectReq true .found (withLocation "http://other.com:443"))

/-! ## Followed redirects: method selection -/

-- Same-origin 302 on GET: method preserved, target rewritten to origin-form, content resent.
#guard match plan? (decideRedirect origin (mkReq .get) true .found (withLocation "/next")) with
  | some p => p.method == .get && !p.isCrossOrigin && toString p.target == "/next" && isReplayBody p.bodyAction
  | none => false

-- 303 See Other downgrades to GET with an empty body.
#guard match plan? (decideRedirect origin (mkReq .post) false .seeOther (withLocation "/next")) with
  | some p => p.method == .get && isEmptyBody p.bodyAction
  | none => false

-- 301/302 on POST downgrade to GET and drop the body, whatever the HTTP version: keeping POST
-- would replay the body, credentials included, to the redirect target.
#guard match plan? (decideRedirect origin (mkReq .post) false .movedPermanently (withLocation "/x")) with
  | some p => p.method == .get && isEmptyBody p.bodyAction
  | none => false

#guard match plan? (decideRedirect origin (mkReq .post (version := .v10)) true .found
    (withLocation "http://other.example/login")) with
  | some p => p.method == .get && isEmptyBody p.bodyAction && p.isCrossOrigin
  | none => false

-- 307 preserves POST and replays the body when replayable.
#guard match plan? (decideRedirect origin (mkReq .post) true .temporaryRedirect (withLocation "/x")) with
  | some p => p.method == .post && isReplayBody p.bodyAction
  | none => false

-- 301/302 on PUT/PATCH/DELETE keep the method and replay a replayable body, like 307/308.
#guard match plan? (decideRedirect origin (mkReq .put) true .movedPermanently (withLocation "/x")) with
  | some p => p.method == .put && isReplayBody p.bodyAction
  | none => false

#guard match plan? (decideRedirect origin (mkReq .patch) true .found (withLocation "/x")) with
  | some p => p.method == .patch && isReplayBody p.bodyAction
  | none => false

#guard match plan? (decideRedirect origin (mkReq .delete) true .found (withLocation "/x")) with
  | some p => p.method == .delete && isReplayBody p.bodyAction
  | none => false

-- 308 keeps PUT and replays a replayable body.
#guard match plan? (decideRedirect origin (mkReq .put) true .permanentRedirect (withLocation "/x")) with
  | some p => p.method == .put && isReplayBody p.bodyAction
  | none => false

-- 307 on GET is followed with the method preserved.
#guard match plan? (decideRedirect origin (mkReq .get) true .temporaryRedirect (withLocation "/x")) with
  | some p => p.method == .get
  | none => false

-- ...with its content and the fields that describe it.
#guard [Status.temporaryRedirect, .permanentRedirect].all fun status =>
  match plan? (decideRedirect origin (mkReq .get contentHeaders) true status (withLocation "/x")) with
  | some p => p.method == .get && isReplayBody p.bodyAction && p.headers.contains .contentType
  | none => false

-- 303 See Other preserves HEAD (RFC 9110 §15.4.4: 303 may be retrieved with GET or HEAD), so a
-- HEAD request must not be downgraded to GET.
#guard match plan? (decideRedirect origin (mkReq .head) true .seeOther (withLocation "/next")) with
  | some p => p.method == .head && isReplayBody p.bodyAction
  | none => false

/-! ## Target rewriting -/

-- Absolute-path `Location` replaces the path.
#guard match plan? (decideRedirect origin (mkReq .get) true .found (withLocation "/x")) with
  | some p => toString p.target == "/x"
  | none => false

-- Relative-path `Location` is merged against the base path (`/a/b` + `c` → `/a/c`).
#guard match plan? (decideRedirect origin (mkReq .get) true .found (withLocation "c")) with
  | some p => toString p.target == "/a/c"
  | none => false

-- Cross-origin absolute `Location` keeps absolute-form on the wire.
#guard match plan? (decideRedirect origin (mkReq .get credHeaders) true .found (withLocation "http://other.com/x")) with
  | some p => p.isCrossOrigin && toString p.target == "http://other.com/x"
  | none => false

-- The fragment of an absolute `Location` is never placed on the wire (RFC 9112 §3.2).
#guard match plan? (decideRedirect origin (mkReq .get) true .found (withLocation "http://other.com/x#frag")) with
  | some p => toString p.target == "http://other.com/x"
  | none => false

/-! ## Header scrubbing -/

-- Cross-origin hop strips credential headers and rewrites Host to the new origin.
#guard match plan? (decideRedirect origin (mkReq .get credHeaders) true .found (withLocation "http://other.com/x")) with
  | some p =>
      !p.headers.contains .authorization
        && !p.headers.contains .cookie
        && (p.headers.get? .host).map (·.value) == some "other.com"
  | none => false

-- Of several `Host` lines (RFC 9112 §3.2 allows one), a cross-origin hop leaves a single one for the
-- new origin, where the first was.
#guard
  let headers := Headers.empty |>.insert! "Accept" "*/*" |>.insert! "Host" "example.com"
    |>.insert! "X-A" "1" |>.insert! "Host" "evil"
  match plan? (decideRedirect origin (mkReq .get headers) true .found
      (withLocation "http://other.com:8080/x")) with
  | some p => p.headers.toArray.toList.map (fun (n, v) => (n.value, v.value)) ==
      [("accept", "*/*"), ("host", "other.com:8080"), ("x-a", "1")]
  | none => false

-- Same-origin hop keeps credential headers.
#guard match plan? (decideRedirect origin (mkReq .get credHeaders) true .found (withLocation "/next")) with
  | some p => p.headers.contains .authorization && p.headers.contains .cookie && !p.isCrossOrigin
  | none => false

-- Changing the method to GET strips resource-specific content headers.
#guard match plan? (decideRedirect origin (mkReq .post contentHeaders) false .seeOther (withLocation "/next")) with
  | some p => p.method == .get && !p.headers.contains .contentType && !p.headers.contains .contentLength
  | none => false

-- A cross-origin hop on a request that carried no `Host` header leaves the plan without one:
-- `rewriteHostHeader` only rewrites an existing `Host`, so supplying it is the caller's job.
#guard match plan? (decideRedirect origin (mkReq .get) true .found (withLocation "http://other.com/x")) with
  | some p => p.isCrossOrigin && !p.headers.contains .host
  | none => false

/-! ## Blocking redirect invariants -/

-- A protocol-relative redirect to the current origin is still same-origin, so the request target
-- must be origin-form rather than proxy-style absolute-form.

/--
info: "crossorigin: false, target: /next"
-/
#guard_msgs in
#eval
  match plan? (decideRedirect origin (mkReq .get) true .found (withLocation "//example.com/next")) with
    | some p => s!"crossorigin: {p.isCrossOrigin}, target: {toString p.target}"
    | none => "no plan"

private def baseWithQuery : URI := URI.parse! "http://example.com/a/b?old=1"

private def queryReq : Request.Head :=
  { method := .get, version := .v11, uri := baseWithQuery.originTarget, headers := .empty }

-- A fragment-only reference inherits the current request target's query.

/--
info: "target: /a/b?old=1"
-/
#guard_msgs in
#eval
  match plan? (decideRedirect origin queryReq true .found (withLocation "#frag")) with
  | some p => s!"target: {toString p.target}"
  | none => "no plan"

-- An explicit empty query clears the current request target's query instead of inheriting it.

/--
info: "target: /a/b?a=2"
-/
#guard_msgs in
#eval
  match plan? (decideRedirect origin queryReq true .found (withLocation "?a=2")) with
  | some p => s!"target: {toString p.target}"
  | none => "no plan"

private def targetFor (requestTarget location : String) : String :=
  let req : Request.Head := { method := .get, version := .v11, uri := RequestTarget.parse! requestTarget }
  match plan? (decideRedirect origin req true .found (withLocation location)) with
  | some p => toString p.target
  | none => "no plan"

-- #16036: `/` parses to an absolute path with no segments, but it is not the empty reference, so it
-- resolves to `/` and drops the base query (RFC 3986 §5.2.2). The last case is the empty reference.

/--
info: ["/", "/", "/?y", "/", "/a/b?old=1"]
-/
#guard_msgs in
#eval [
  targetFor "/login?next=%2Fhome" "/",
  targetFor "/a/b?old=1" "/",
  targetFor "/a/b?old=1" "/?y",
  targetFor "/a/b?old=1" "/#f",
  targetFor "/a/b?old=1" ""]

-- Dot segments are removed whatever form the `Location` takes (RFC 3986 §5.2.2). The bare path and
-- the same-origin protocol-relative reference (first and fourth) are controls: those branches
-- already removed them.
/--
info: ["/etc/passwd", "/etc/passwd", "http://other.example/y", "/y", "http://other.example/y"]
-/
#guard_msgs in
#eval [
  targetFor "/start" "/a/../../etc/passwd",
  targetFor "/start" "http://example.com/a/../../etc/passwd",
  targetFor "/start" "http://other.example/x/../../y",
  targetFor "/start" "//example.com/x/../y",
  targetFor "/start" "//other.example/x/./../y"]

private def sameOriginHopHeaders : Headers :=
  Headers.empty.insert .transferEncoding (Header.Value.ofString! "chunked")

-- Hop-by-hop headers are scoped to one connection and must be stripped even on same-origin
-- redirects, including when the redirect changes POST to GET and drops the body.

/--
info: "methodIsGet: true, transferEncoding: false"
-/
#guard_msgs in
#eval
  match plan? (decideRedirect origin (mkReq .post sameOriginHopHeaders) false .seeOther (withLocation "/next")) with
  | some p => s!"methodIsGet: {p.method == Method.get}, transferEncoding: {p.headers.contains .transferEncoding}"
  | none => "no plan"

private def xHop : Header.Name := Header.Name.ofString! "x-hop"

private def connectionNominatedHeaders : Headers :=
  Headers.empty
    |>.insert .connection (Header.Value.ofString! "x-hop")
    |>.insert xHop (Header.Value.ofString! "secret")

-- `Connection` can nominate extension hop-by-hop fields; those fields must be removed together
-- with the `Connection` header itself when planning the next request.
/--
info: "connection: false, x-hop: false"
-/
#guard_msgs in
#eval
  match plan? (decideRedirect origin (mkReq .get connectionNominatedHeaders) true .found (withLocation "/next")) with
  | some p => s!"connection: {p.headers.contains .connection}, x-hop: {p.headers.contains xHop}"
  | none => "no plan"

/-! ## 303 with unsafe non-GET/HEAD methods -/

-- RFC 9110 §15.4.4: 303 applies to any method, retrieved with GET, so
-- a PUT/DELETE/PATCH receiving 303 is followed and rewritten to GET with an empty body.
#guard match plan? (decideRedirect origin (mkReq .put) false .seeOther (withLocation "/x")) with
  | some p => p.method == .get && isEmptyBody p.bodyAction
  | none => false

#guard match plan? (decideRedirect origin (mkReq .delete) false .seeOther (withLocation "/x")) with
  | some p => p.method == .get && isEmptyBody p.bodyAction
  | none => false

#guard match plan? (decideRedirect origin (mkReq .patch) false .seeOther (withLocation "/x")) with
  | some p => p.method == .get && isEmptyBody p.bodyAction
  | none => false

-- A `Digest` of the dropped body goes with it (RFC 9110 §15.4), and stays with a body sent again.
#guard [(Status.seeOther, false), (.temporaryRedirect, true)].all fun (status, kept) =>
  let headers := Headers.empty.insert (.mk "digest") (.ofString! "sha-256=AAAA")
  match plan? (decideRedirect origin (mkReq .post headers) true status (withLocation "/x")) with
  | some p => p.headers.contains (.mk "digest") == kept
  | none => false

/-! ## `Status.isRedirection` boundaries -/

-- `isRedirection` is true exactly on the 3xx range and false on the 2xx/4xx boundaries.
#guard Status.isRedirection .multipleChoices
#guard Status.isRedirection .permanentRedirect
#guard !Status.isRedirection .ok
#guard !Status.isRedirection .badRequest
