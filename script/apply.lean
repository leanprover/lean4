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


/-- We generate a fast path for calls with at most this number of arguments, including the captured ones. -/
def maxRegArgs : Nat := 6

def mkApplyI (n : Nat) (max : Nat) : M Unit := do
  let argDecls := mkArgDecls n
  let args := mkArgs n
  let header := if n ≤ maxRegArgs then s!"__attribute__((noinline))\nstatic obj* apply_{n}_general"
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
  if n ≤ maxRegArgs then
    emit s!"extern \"C\" LEAN_EXPORT obj* lean_apply_{n}(obj* f, {argDecls}) \{
if (LEAN_LIKELY(!lean_is_scalar(f))) \{
  if (is_exact_without_captures(f, {n})) \{
    if (release_kept(f)) return FN{n}(f)({args});
  }"
    if n < maxRegArgs then
      emit s!" else \{
    unsigned arity = lean_closure_arity(f);
    unsigned fixed = lean_closure_num_fixed(f);
    if (arity == fixed + {n} && arity <= {maxRegArgs} && release_kept(f)) \{
      switch (fixed) \{\n"
      for k in [1:maxRegArgs - n + 1] do
        emit s!"      case {k}: \{ auto func = FN{k+n}(f); {mkParamsAssigns k}{genSeq k (s!"lean_inc(x{·}); ") (sep := "")}return func({mkParams k}, {args}); }\n"
      emit "      default: lean_unreachable();
      }
    }
  }"
    emit s!"
}
return apply_{n}_general(f, {args});
}\n"

def mkKept : M Unit := emit "
/*
`lean_apply_i` supplies a few new arguments, but the closure may supply many more. Handling all cases
in one function makes even a call with no captures pay for the largest ones. For example, on x86-64
Clang pushes six registers and reserves more than 150 bytes of stack space before it checks the arity.

During elaboration, most calls use a closure that remains alive because it is persistent or because
its thread has other references to it. We do not need to free these closures. If in addition all
arguments fit in registers, then we can tail-call the target without a stack frame.

`lean_apply_i` handles these calls. We keep `apply_i_general` out of line for the other ones.
*/

/* Return true if `f` has `n` parameters and no captured arguments. If it has captured arguments, then
   `n` new ones are too many. We compare both fields at once. */
static inline bool is_exact_without_captures(obj* f, uint16_t n) {
  static_assert(offsetof(lean_closure_object, m_num_fixed) == offsetof(lean_closure_object, m_arity) + 2);
  uint32_t fields;
  memcpy(&fields, &lean_to_closure(f)->m_arity, sizeof(fields));
  return fields == std::bit_cast<uint32_t>(std::array<uint16_t, 2>{ n, 0 });
}

/* If the closure `f` remains alive after we release one reference, then release it and return true.
   Otherwise, do nothing. For a multithreaded closure, our reference could be the last one. */
static inline bool release_kept(obj* f) {
  if (lean_internal_get_rc(f) > 1) { lean_internal_sub_rc(f, 1); return true; }
  return lean_is_persistent(f);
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
#include <array>
#include <bit>
#include <cstddef>
#include <cstring>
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
  mkKept
  for i in [0:max] do mkApplyI (i+1) max
  mkApplyM max
  mkApplyN max
  emit "}\n"

-- #eval (mkApplyCpp 4).run none

#eval (mkApplyCpp Lean.closureMaxArgs).run "src/runtime/apply.cpp"
