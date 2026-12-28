/-
Copyright (c) 2022 Sebastian Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
import Lean.Runtime

abbrev M := ReaderT IO.FS.Stream IO

def M.run (a : M Unit) (out? : Option String := none) : IO Unit :=
  match out? with
  | some out => do
    IO.FS.withFile out .write (ReaderT.run a ∘ .ofHandle)
  | none => IO.getStdout >>= (ReaderT.run a)

def emit (s : String) : M Unit := do
  (← read).putStr s

def mkTypedefFn (i : Nat) : M Unit := do
  let args := (List.replicate i "obj*").intersperse ", " |> String.join
  emit s!"typedef obj* (*fn{i})({args}); // NOLINT\n"
  emit s!"#define FN{i}(f) reinterpret_cast<fn{i}>(lean_closure_fun(f))\n"

def genSeq (n : Nat) (f : Nat → String) (sep := ", ") : String :=
  List.range n |>.map f |>.intersperse sep |> .join

-- make string: "obj* a1, obj* a2, ..., obj* an"
def mkArgDecls (n : Nat) : String :=
  genSeq n (s!"obj* a{·+1}")

-- make string: "a{s+1}, ..., a{n}"
def mkArgsFrom (s n : Nat) : String :=
  genSeq (n-s) (s!"a{s+·+1}")

-- make string: "a1, a2, ..., a{n}"
def mkArgs (n : Nat) : String := mkArgsFrom 0 n

-- make string: "as[0], as[1], ..., as[n-1]"
def mkAsArgs (n : Nat) : String :=
  genSeq n (s!"as[{·}]")

-- make string: "fx(0), ..., fx(n-1)"
def mkFsArgs (n : Nat) : String :=
  genSeq n (s!"fx({·})")

-- make string: "lean_inc(fx(0)); ...; lean_inc(fx(n-1))"
def mkIncFs (n : Nat) : String :=
  genSeq n (s!"lean_inc(fx({·})); ") (sep := "")

def mkParamsAssigns (n : Nat) : String :=
  genSeq n (fun i => s!"lean_object* x{i} = fx({i}); ") (sep := "")

def mkParams (n : Nat) : String :=
  genSeq n (s!"x{·}")


def mkApplyI (n : Nat) (max : Nat) : M Unit := do
  let argDecls := mkArgDecls n
  let args := mkArgs n
  let direct := n == 2 || n == 3 || n == 4
  let header := if n == 1 || direct then s!"__attribute__((noinline))\nstatic obj* apply_{n}_general"
    else s!"extern \"C\" LEAN_EXPORT obj* lean_apply_{n}"
  emit s!"{header}(obj* f, {argDecls}) \{
if (lean_is_scalar(f)) \{ {genSeq n (s!"lean_dec(a{·+1}); ") (sep := "")}return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + {n}) \{
  if (lean_is_exclusive(f)) \{
    switch (arity) \{\n"
  for j in [n:max + 1] do
    let paramsAssigns := mkParamsAssigns (j - n)
    let fs := mkParams (j - n)
    let sep := if j = n then "" else ", "
    emit s!"    case {j}: \{ auto func = FN{j}(f); {paramsAssigns}lean_free_object(f); obj* r = func({fs}{sep}{args}); return r; }\n"
  emit "    }
  }
  switch (arity) {\n"
  for j in [n:max + 1] do
    let lean_incfs := mkIncFs (j - n)
    let paramsAssigns := mkParamsAssigns (j - n)
    let fs := mkParams (j - n)
    let sep := if j = n then "" else ", "
    emit  s!"  case {j}: \{ {lean_incfs}auto func = FN{j}(f); {paramsAssigns}lean_dec_ref(f); obj* r = func({fs}{sep}{args}); return r; }\n"
  emit s!"  default:
    obj * as[{n}] = \{ {args} };
    return apply_exact(f, as, {n});
  }
} else if (arity < fixed + {n}) \{\n"
  if n ≥ 2 then do
    emit  s!"  obj * as[{n}] = \{ {args} };
  return apply_oversat(f, as, {n});\n"
  else emit s!"  lean_assert(fixed < arity);
  lean_unreachable();\n"
  emit s!"} else \{
  return fix_args(f, \{{args}});
}
}\n"
  if direct then
    emit s!"extern \"C\" LEAN_EXPORT obj* lean_apply_{n}(obj* f, {argDecls}) \{
  if (!lean_is_scalar(f) && lean_is_persistent(f)) \{
    unsigned arity = lean_closure_arity(f);
    unsigned fixed = lean_closure_num_fixed(f);
    if (arity == {n} && fixed == 0) return FN{n}(f)({args});\n"
    if n == 2 then
      emit "    if (arity == 3 && fixed == 1) return FN3(f)(fx(0), a1, a2);
    if (arity == 4 && fixed == 2) return FN4(f)(fx(0), fx(1), a1, a2);\n"
    emit s!"  }
  return apply_{n}_general(f, {args});
}\n"
  if n == 1 then
    emit "
/*
`lean_apply_1` supplies one new argument, but the closure may supply many more.
Handling all arities in one function can make even a call with no captures pay
for the largest cases. For example, on x86-64 Clang can push six registers and
reserve 152 bytes of stack space before it even checks the arity.

Traversals frequently reuse a persistent unary predicate, and parser
combinators such as `andthenInfo` compose two functions into a persistent
closure. Persistent closures keep their captured arguments alive permanently.
A locally shared closure can also tail-call a partially applied binary
function after acquiring the callee's reference to its capture.

Keep `apply_1_general` out of line so these calls avoid its stack frame. Every
other call pays for the checks below, so keep the list of special cases short.
*/
extern \"C\" LEAN_EXPORT obj* lean_apply_1(obj* f, obj* a1) {
  if (!lean_is_scalar(f)) {
    unsigned arity = lean_closure_arity(f);
    if (lean_is_persistent(f)) {
      if (arity == 1) return FN1(f)(a1);
      if (arity == 2 && lean_closure_num_fixed(f) == 1) return FN2(f)(fx(0), a1);
      if (arity == 3 && lean_closure_num_fixed(f) == 2) return FN3(f)(fx(0), fx(1), a1);
    } else if (arity == 2 && lean_closure_num_fixed(f) == 1 && lean_is_shared(f)) {
      auto func = FN2(f);
      obj* x = fx(0);
      // A locally shared f stays alive and still owns x, so we can
      // drop our reference to f before acquiring the callee's reference to x.
      // For a multithreaded closure, our reference could be the last one.
      lean_dec_ref(f);
      lean_inc(x);
      return func(x, a1);
    }
  }
  return apply_1_general(f, a1);
}
"

def mkApplyExact : M Unit := emit "
__attribute__((noinline))
static obj* apply_exact(obj* f, obj** as, unsigned n) {
  unsigned arity = lean_closure_arity(f);
  unsigned fixed = lean_closure_num_fixed(f);
  lean_assert(arity == fixed + n);
  lean_assert(arity > LEAN_CLOSURE_MAX_ARGS);
  obj ** args = static_cast<obj**>(LEAN_ALLOCA(arity*sizeof(obj*))); // NOLINT
  for (unsigned i = 0; i < n; i++) args[fixed+i] = as[i];
  obj* ret;
  if (lean_is_exclusive(f)) {
    for (unsigned i = 0; i < fixed; i++) args[i] = fx(i);
    auto func = FNN(f);
    lean_free_object(f);
    ret = func(args);
  } else {
    for (unsigned i = 0; i < fixed; i++) { lean_inc(fx(i)); args[i] = fx(i); }
    auto func = FNN(f);
    lean_dec_ref(f);
    ret = func(args);
  }
  return ret;
}
"

def mkCurry (max : Nat) : M Unit := do
  emit "obj* curry(void* f, unsigned n, obj** as) {
switch (n) {
case 0: lean_unreachable();\n"
  for i in [0:max] do
    let as := mkAsArgs (i+1)
    emit  s!"case {i+1}: return reinterpret_cast<fn{i+1}>(f)({as});\n"
  emit "default: return reinterpret_cast<fnn>(f)(as);
}
}
static obj* curry(obj* f, unsigned n, obj** as) { return curry(lean_closure_fun(f), n, as); }\n"

def mkApplyOversat : M Unit := emit "
__attribute__((noinline))
static obj* apply_oversat(obj* f, obj** as, unsigned n) {
  unsigned arity = lean_closure_arity(f);
  unsigned fixed = lean_closure_num_fixed(f);
  lean_assert(fixed < arity && arity < fixed + n);
  obj ** args = static_cast<obj**>(LEAN_ALLOCA(arity*sizeof(obj*))); // NOLINT
  for (unsigned i = 0; i < arity-fixed; i++) args[fixed+i] = as[i];
  obj* new_f;
  if (lean_is_exclusive(f)) {
    for (unsigned i = 0; i < fixed; i++) args[i] = fx(i);
    new_f = curry(f, arity, args);
    lean_free_object(f);
  } else {
    for (unsigned i = 0; i < fixed; i++) { lean_inc(fx(i)); args[i] = fx(i); }
    new_f = curry(f, arity, args);
    lean_dec_ref(f);
  }
  return lean_apply_n(new_f, n+fixed-arity, &as[arity-fixed]);
}
"

def mkApplyN (max : Nat) : M Unit := do
  emit "extern \"C\" LEAN_EXPORT obj* lean_apply_n(obj* f, unsigned n, obj** as) {
switch (n) {
case 0: lean_unreachable();\n"
  for i in [0:max] do
    let as := mkAsArgs (i+1)
    emit  s!"case {i+1}: return lean_apply_{i+1}(f, {as});\n"
  emit "default: return lean_apply_m(f, n, as);
}
}\n"

def mkApplyM (max : Nat) : M Unit :=
  emit s!"extern \"C\" LEAN_EXPORT obj* lean_apply_m(obj* f, unsigned n, obj** as) \{
lean_assert(n > {max});
if (lean_is_scalar(f)) \{ for (unsigned i = 0; i < n; i++) \{ lean_dec(as[i]); } return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + n) \{
  return apply_exact(f, as, n);
} else if (arity < fixed + n) \{
  unsigned m = arity - fixed;
  obj * new_f;
  if (arity > LEAN_CLOSURE_MAX_ARGS) \{
    // `f`'s code takes its arguments as an array
    new_f = apply_exact(f, as, m);
  } else \{
    // `f`'s code takes `arity` separate arguments, so it must not be invoked through `FNN`;
    // `lean_apply_n` dispatches on `m` and consumes `f`.
    new_f = lean_apply_n(f, m, as);
  }
  return lean_apply_n(new_f, n - m, &as[m]);
} else \{
  return fix_args(f, n, as);
}
}\n"

def mkFixArgs : M Unit := emit "
static obj* fix_args(obj* f, unsigned n, obj*const* as) {
    unsigned arity = lean_closure_arity(f);
    unsigned fixed = lean_closure_num_fixed(f);
    unsigned new_fixed = fixed + n;
    lean_assert(new_fixed < arity);
    obj * r = lean_alloc_closure(lean_closure_fun(f), arity, new_fixed);
    obj ** source = lean_closure_arg_cptr(f);
    obj ** target = lean_closure_arg_cptr(r);
    if (!lean_is_exclusive(f)) {
      for (unsigned i = 0; i < fixed; i++, source++, target++) {
          *target = *source;
          lean_inc(*target);
      }
      lean_dec_ref(f);
    } else {
      for (unsigned i = 0; i < fixed; i++, source++, target++) {
          *target = *source;
      }
      lean_free_object(f);
    }
    for (unsigned i = 0; i < n; i++, as++, target++) {
        *target = *as;
    }
    return r;
}

static inline obj* fix_args(obj* f, std::initializer_list<obj*> const & l) {
    return fix_args(f, l.size(), l.begin());
}
"

def mkCopyright : M Unit := emit "/*
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
"

def mkApplyCpp (max : Nat) : M Unit := do
  mkCopyright
  emit "// DO NOT EDIT, this is an automatically generated file
// Generated using script: script/apply.lean
#include \"runtime/apply.h\"
namespace lean {
#define obj lean_object
#define fx(i) lean_closure_arg_cptr(f)[i]\n"
  mkFixArgs
  for i in [0:max] do mkTypedefFn (i+1)
  emit "typedef obj* (*fnn)(obj**); // NOLINT
#define FNN(f) reinterpret_cast<fnn>(lean_closure_fun(f))\n"
  mkApplyExact
  mkCurry max
  emit "extern \"C\" obj* lean_apply_n(obj*, unsigned, obj**);\n"
  mkApplyOversat
  for i in [0:max] do mkApplyI (i+1) max
  mkApplyM max
  mkApplyN max
  emit "}\n"

-- #eval (mkApplyCpp 4).run none

#eval (mkApplyCpp Lean.closureMaxArgs).run "src/runtime/apply.cpp"
