/*
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
// DO NOT EDIT, this is an automatically generated file
// Generated using script: script/apply.lean
#include <array>
#include <bit>
#include <cstddef>
#include <cstring>
#include "runtime/apply.h"
namespace lean {
#define obj lean_object
#define fx(i) lean_closure_arg_cptr(f)[i]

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
typedef obj* (*fn1)(obj*); // NOLINT
#define FN1(f) reinterpret_cast<fn1>(lean_closure_fun(f))
typedef obj* (*fn2)(obj*, obj*); // NOLINT
#define FN2(f) reinterpret_cast<fn2>(lean_closure_fun(f))
typedef obj* (*fn3)(obj*, obj*, obj*); // NOLINT
#define FN3(f) reinterpret_cast<fn3>(lean_closure_fun(f))
typedef obj* (*fn4)(obj*, obj*, obj*, obj*); // NOLINT
#define FN4(f) reinterpret_cast<fn4>(lean_closure_fun(f))
typedef obj* (*fn5)(obj*, obj*, obj*, obj*, obj*); // NOLINT
#define FN5(f) reinterpret_cast<fn5>(lean_closure_fun(f))
typedef obj* (*fn6)(obj*, obj*, obj*, obj*, obj*, obj*); // NOLINT
#define FN6(f) reinterpret_cast<fn6>(lean_closure_fun(f))
typedef obj* (*fn7)(obj*, obj*, obj*, obj*, obj*, obj*, obj*); // NOLINT
#define FN7(f) reinterpret_cast<fn7>(lean_closure_fun(f))
typedef obj* (*fn8)(obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*); // NOLINT
#define FN8(f) reinterpret_cast<fn8>(lean_closure_fun(f))
typedef obj* (*fn9)(obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*); // NOLINT
#define FN9(f) reinterpret_cast<fn9>(lean_closure_fun(f))
typedef obj* (*fn10)(obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*); // NOLINT
#define FN10(f) reinterpret_cast<fn10>(lean_closure_fun(f))
typedef obj* (*fn11)(obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*); // NOLINT
#define FN11(f) reinterpret_cast<fn11>(lean_closure_fun(f))
typedef obj* (*fn12)(obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*); // NOLINT
#define FN12(f) reinterpret_cast<fn12>(lean_closure_fun(f))
typedef obj* (*fn13)(obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*); // NOLINT
#define FN13(f) reinterpret_cast<fn13>(lean_closure_fun(f))
typedef obj* (*fn14)(obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*); // NOLINT
#define FN14(f) reinterpret_cast<fn14>(lean_closure_fun(f))
typedef obj* (*fn15)(obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*); // NOLINT
#define FN15(f) reinterpret_cast<fn15>(lean_closure_fun(f))
typedef obj* (*fn16)(obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*, obj*); // NOLINT
#define FN16(f) reinterpret_cast<fn16>(lean_closure_fun(f))
typedef obj* (*fnn)(obj**); // NOLINT
#define FNN(f) reinterpret_cast<fnn>(lean_closure_fun(f))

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
obj* curry(void* f, unsigned n, obj** as) {
switch (n) {
case 0: lean_unreachable();
case 1: return reinterpret_cast<fn1>(f)(as[0]);
case 2: return reinterpret_cast<fn2>(f)(as[0], as[1]);
case 3: return reinterpret_cast<fn3>(f)(as[0], as[1], as[2]);
case 4: return reinterpret_cast<fn4>(f)(as[0], as[1], as[2], as[3]);
case 5: return reinterpret_cast<fn5>(f)(as[0], as[1], as[2], as[3], as[4]);
case 6: return reinterpret_cast<fn6>(f)(as[0], as[1], as[2], as[3], as[4], as[5]);
case 7: return reinterpret_cast<fn7>(f)(as[0], as[1], as[2], as[3], as[4], as[5], as[6]);
case 8: return reinterpret_cast<fn8>(f)(as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7]);
case 9: return reinterpret_cast<fn9>(f)(as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8]);
case 10: return reinterpret_cast<fn10>(f)(as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9]);
case 11: return reinterpret_cast<fn11>(f)(as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9], as[10]);
case 12: return reinterpret_cast<fn12>(f)(as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9], as[10], as[11]);
case 13: return reinterpret_cast<fn13>(f)(as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9], as[10], as[11], as[12]);
case 14: return reinterpret_cast<fn14>(f)(as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9], as[10], as[11], as[12], as[13]);
case 15: return reinterpret_cast<fn15>(f)(as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9], as[10], as[11], as[12], as[13], as[14]);
case 16: return reinterpret_cast<fn16>(f)(as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9], as[10], as[11], as[12], as[13], as[14], as[15]);
default: return reinterpret_cast<fnn>(f)(as);
}
}
static obj* curry(obj* f, unsigned n, obj** as) { return curry(lean_closure_fun(f), n, as); }
extern "C" obj* lean_apply_n(obj*, unsigned, obj**);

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
__attribute__((noinline))
static obj* apply_1_general(obj* f, obj* a1) {
if (lean_is_scalar(f)) { lean_dec(a1); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 1) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 1: { auto func = FN1(f); lean_free_object(f); obj* r = func(a1); return r; }
    case 2: { auto func = FN2(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1); return r; }
    case 3: { auto func = FN3(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1); return r; }
    case 4: { auto func = FN4(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_free_object(f); obj* r = func(x0, x1, x2, a1); return r; }
    case 5: { auto func = FN5(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_free_object(f); obj* r = func(x0, x1, x2, x3, a1); return r; }
    case 6: { auto func = FN6(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, a1); return r; }
    case 7: { auto func = FN7(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1); return r; }
    case 8: { auto func = FN8(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1); return r; }
    case 9: { auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1); return r; }
    case 10: { auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1); return r; }
    case 11: { auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1); return r; }
    case 12: { auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1); return r; }
    case 13: { auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1); return r; }
    case 14: { auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_object* x12 = fx(12); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_object* x12 = fx(12); lean_object* x13 = fx(13); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, a1); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_object* x12 = fx(12); lean_object* x13 = fx(13); lean_object* x14 = fx(14); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, a1); return r; }
    }
  }
  switch (arity) {
  case 1: { auto func = FN1(f); lean_dec_ref(f); obj* r = func(a1); return r; }
  case 2: { lean_inc(fx(0)); auto func = FN2(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1); return r; }
  case 3: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN3(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1); return r; }
  case 4: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); auto func = FN4(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_dec_ref(f); obj* r = func(x0, x1, x2, a1); return r; }
  case 5: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); auto func = FN5(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, a1); return r; }
  case 6: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); auto func = FN6(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, a1); return r; }
  case 7: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); auto func = FN7(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1); return r; }
  case 8: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); auto func = FN8(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1); return r; }
  case 9: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1); return r; }
  case 10: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1); return r; }
  case 11: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1); return r; }
  case 12: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1); return r; }
  case 13: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); lean_inc(fx(11)); auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1); return r; }
  case 14: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); lean_inc(fx(11)); lean_inc(fx(12)); auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_object* x12 = fx(12); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1); return r; }
  case 15: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); lean_inc(fx(11)); lean_inc(fx(12)); lean_inc(fx(13)); auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_object* x12 = fx(12); lean_object* x13 = fx(13); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, a1); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); lean_inc(fx(11)); lean_inc(fx(12)); lean_inc(fx(13)); lean_inc(fx(14)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_object* x12 = fx(12); lean_object* x13 = fx(13); lean_object* x14 = fx(14); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, a1); return r; }
  default:
    obj * as[1] = { a1 };
    return apply_exact(f, as, 1);
  }
} else if (arity < fixed + 1) {
  lean_assert(fixed < arity);
  lean_unreachable();
} else {
  return fix_args(f, {a1});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_1(obj* f, obj* a1) {
if (LEAN_LIKELY(!lean_is_scalar(f))) {
  if (is_exact_without_captures(f, 1)) {
    if (release_kept(f)) return FN1(f)(a1);
  } else {
    unsigned arity = lean_closure_arity(f);
    unsigned fixed = lean_closure_num_fixed(f);
    if (arity == fixed + 1 && arity <= 6 && release_kept(f)) {
      switch (fixed) {
      case 1: { auto func = FN2(f); lean_object* x0 = fx(0); lean_inc(x0); return func(x0, a1); }
      case 2: { auto func = FN3(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_inc(x0); lean_inc(x1); return func(x0, x1, a1); }
      case 3: { auto func = FN4(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_inc(x0); lean_inc(x1); lean_inc(x2); return func(x0, x1, x2, a1); }
      case 4: { auto func = FN5(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_inc(x0); lean_inc(x1); lean_inc(x2); lean_inc(x3); return func(x0, x1, x2, x3, a1); }
      case 5: { auto func = FN6(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_inc(x0); lean_inc(x1); lean_inc(x2); lean_inc(x3); lean_inc(x4); return func(x0, x1, x2, x3, x4, a1); }
      default: lean_unreachable();
      }
    }
  }
}
return apply_1_general(f, a1);
}
__attribute__((noinline))
static obj* apply_2_general(obj* f, obj* a1, obj* a2) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 2) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 2: { auto func = FN2(f); lean_free_object(f); obj* r = func(a1, a2); return r; }
    case 3: { auto func = FN3(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2); return r; }
    case 4: { auto func = FN4(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1, a2); return r; }
    case 5: { auto func = FN5(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_free_object(f); obj* r = func(x0, x1, x2, a1, a2); return r; }
    case 6: { auto func = FN6(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_free_object(f); obj* r = func(x0, x1, x2, x3, a1, a2); return r; }
    case 7: { auto func = FN7(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2); return r; }
    case 8: { auto func = FN8(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2); return r; }
    case 9: { auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2); return r; }
    case 10: { auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2); return r; }
    case 11: { auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2); return r; }
    case 12: { auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2); return r; }
    case 13: { auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2); return r; }
    case 14: { auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1, a2); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_object* x12 = fx(12); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, a2); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_object* x12 = fx(12); lean_object* x13 = fx(13); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, a1, a2); return r; }
    }
  }
  switch (arity) {
  case 2: { auto func = FN2(f); lean_dec_ref(f); obj* r = func(a1, a2); return r; }
  case 3: { lean_inc(fx(0)); auto func = FN3(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2); return r; }
  case 4: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN4(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1, a2); return r; }
  case 5: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); auto func = FN5(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_dec_ref(f); obj* r = func(x0, x1, x2, a1, a2); return r; }
  case 6: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); auto func = FN6(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, a1, a2); return r; }
  case 7: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); auto func = FN7(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2); return r; }
  case 8: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); auto func = FN8(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2); return r; }
  case 9: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2); return r; }
  case 10: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2); return r; }
  case 11: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2); return r; }
  case 12: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2); return r; }
  case 13: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2); return r; }
  case 14: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); lean_inc(fx(11)); auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1, a2); return r; }
  case 15: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); lean_inc(fx(11)); lean_inc(fx(12)); auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_object* x12 = fx(12); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, a2); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); lean_inc(fx(11)); lean_inc(fx(12)); lean_inc(fx(13)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_object* x12 = fx(12); lean_object* x13 = fx(13); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, a1, a2); return r; }
  default:
    obj * as[2] = { a1, a2 };
    return apply_exact(f, as, 2);
  }
} else if (arity < fixed + 2) {
  obj * as[2] = { a1, a2 };
  return apply_oversat(f, as, 2);
} else {
  return fix_args(f, {a1, a2});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_2(obj* f, obj* a1, obj* a2) {
if (LEAN_LIKELY(!lean_is_scalar(f))) {
  if (is_exact_without_captures(f, 2)) {
    if (release_kept(f)) return FN2(f)(a1, a2);
  } else {
    unsigned arity = lean_closure_arity(f);
    unsigned fixed = lean_closure_num_fixed(f);
    if (arity == fixed + 2 && arity <= 6 && release_kept(f)) {
      switch (fixed) {
      case 1: { auto func = FN3(f); lean_object* x0 = fx(0); lean_inc(x0); return func(x0, a1, a2); }
      case 2: { auto func = FN4(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_inc(x0); lean_inc(x1); return func(x0, x1, a1, a2); }
      case 3: { auto func = FN5(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_inc(x0); lean_inc(x1); lean_inc(x2); return func(x0, x1, x2, a1, a2); }
      case 4: { auto func = FN6(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_inc(x0); lean_inc(x1); lean_inc(x2); lean_inc(x3); return func(x0, x1, x2, x3, a1, a2); }
      default: lean_unreachable();
      }
    }
  }
}
return apply_2_general(f, a1, a2);
}
__attribute__((noinline))
static obj* apply_3_general(obj* f, obj* a1, obj* a2, obj* a3) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 3) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 3: { auto func = FN3(f); lean_free_object(f); obj* r = func(a1, a2, a3); return r; }
    case 4: { auto func = FN4(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2, a3); return r; }
    case 5: { auto func = FN5(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1, a2, a3); return r; }
    case 6: { auto func = FN6(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_free_object(f); obj* r = func(x0, x1, x2, a1, a2, a3); return r; }
    case 7: { auto func = FN7(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_free_object(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3); return r; }
    case 8: { auto func = FN8(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3); return r; }
    case 9: { auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3); return r; }
    case 10: { auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3); return r; }
    case 11: { auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3); return r; }
    case 12: { auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3); return r; }
    case 13: { auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3); return r; }
    case 14: { auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2, a3); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1, a2, a3); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_object* x12 = fx(12); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, a2, a3); return r; }
    }
  }
  switch (arity) {
  case 3: { auto func = FN3(f); lean_dec_ref(f); obj* r = func(a1, a2, a3); return r; }
  case 4: { lean_inc(fx(0)); auto func = FN4(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2, a3); return r; }
  case 5: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN5(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1, a2, a3); return r; }
  case 6: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); auto func = FN6(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_dec_ref(f); obj* r = func(x0, x1, x2, a1, a2, a3); return r; }
  case 7: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); auto func = FN7(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3); return r; }
  case 8: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); auto func = FN8(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3); return r; }
  case 9: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3); return r; }
  case 10: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3); return r; }
  case 11: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3); return r; }
  case 12: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3); return r; }
  case 13: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3); return r; }
  case 14: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2, a3); return r; }
  case 15: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); lean_inc(fx(11)); auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1, a2, a3); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); lean_inc(fx(11)); lean_inc(fx(12)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_object* x12 = fx(12); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, a2, a3); return r; }
  default:
    obj * as[3] = { a1, a2, a3 };
    return apply_exact(f, as, 3);
  }
} else if (arity < fixed + 3) {
  obj * as[3] = { a1, a2, a3 };
  return apply_oversat(f, as, 3);
} else {
  return fix_args(f, {a1, a2, a3});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_3(obj* f, obj* a1, obj* a2, obj* a3) {
if (LEAN_LIKELY(!lean_is_scalar(f))) {
  if (is_exact_without_captures(f, 3)) {
    if (release_kept(f)) return FN3(f)(a1, a2, a3);
  } else {
    unsigned arity = lean_closure_arity(f);
    unsigned fixed = lean_closure_num_fixed(f);
    if (arity == fixed + 3 && arity <= 6 && release_kept(f)) {
      switch (fixed) {
      case 1: { auto func = FN4(f); lean_object* x0 = fx(0); lean_inc(x0); return func(x0, a1, a2, a3); }
      case 2: { auto func = FN5(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_inc(x0); lean_inc(x1); return func(x0, x1, a1, a2, a3); }
      case 3: { auto func = FN6(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_inc(x0); lean_inc(x1); lean_inc(x2); return func(x0, x1, x2, a1, a2, a3); }
      default: lean_unreachable();
      }
    }
  }
}
return apply_3_general(f, a1, a2, a3);
}
__attribute__((noinline))
static obj* apply_4_general(obj* f, obj* a1, obj* a2, obj* a3, obj* a4) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); lean_dec(a4); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 4) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 4: { auto func = FN4(f); lean_free_object(f); obj* r = func(a1, a2, a3, a4); return r; }
    case 5: { auto func = FN5(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2, a3, a4); return r; }
    case 6: { auto func = FN6(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1, a2, a3, a4); return r; }
    case 7: { auto func = FN7(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_free_object(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4); return r; }
    case 8: { auto func = FN8(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_free_object(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4); return r; }
    case 9: { auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4); return r; }
    case 10: { auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4); return r; }
    case 11: { auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4); return r; }
    case 12: { auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4); return r; }
    case 13: { auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4); return r; }
    case 14: { auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3, a4); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2, a3, a4); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1, a2, a3, a4); return r; }
    }
  }
  switch (arity) {
  case 4: { auto func = FN4(f); lean_dec_ref(f); obj* r = func(a1, a2, a3, a4); return r; }
  case 5: { lean_inc(fx(0)); auto func = FN5(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2, a3, a4); return r; }
  case 6: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN6(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1, a2, a3, a4); return r; }
  case 7: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); auto func = FN7(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_dec_ref(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4); return r; }
  case 8: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); auto func = FN8(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4); return r; }
  case 9: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4); return r; }
  case 10: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4); return r; }
  case 11: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4); return r; }
  case 12: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4); return r; }
  case 13: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4); return r; }
  case 14: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3, a4); return r; }
  case 15: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2, a3, a4); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); lean_inc(fx(11)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_object* x11 = fx(11); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1, a2, a3, a4); return r; }
  default:
    obj * as[4] = { a1, a2, a3, a4 };
    return apply_exact(f, as, 4);
  }
} else if (arity < fixed + 4) {
  obj * as[4] = { a1, a2, a3, a4 };
  return apply_oversat(f, as, 4);
} else {
  return fix_args(f, {a1, a2, a3, a4});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_4(obj* f, obj* a1, obj* a2, obj* a3, obj* a4) {
if (LEAN_LIKELY(!lean_is_scalar(f))) {
  if (is_exact_without_captures(f, 4)) {
    if (release_kept(f)) return FN4(f)(a1, a2, a3, a4);
  } else {
    unsigned arity = lean_closure_arity(f);
    unsigned fixed = lean_closure_num_fixed(f);
    if (arity == fixed + 4 && arity <= 6 && release_kept(f)) {
      switch (fixed) {
      case 1: { auto func = FN5(f); lean_object* x0 = fx(0); lean_inc(x0); return func(x0, a1, a2, a3, a4); }
      case 2: { auto func = FN6(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_inc(x0); lean_inc(x1); return func(x0, x1, a1, a2, a3, a4); }
      default: lean_unreachable();
      }
    }
  }
}
return apply_4_general(f, a1, a2, a3, a4);
}
__attribute__((noinline))
static obj* apply_5_general(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); lean_dec(a4); lean_dec(a5); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 5) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 5: { auto func = FN5(f); lean_free_object(f); obj* r = func(a1, a2, a3, a4, a5); return r; }
    case 6: { auto func = FN6(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2, a3, a4, a5); return r; }
    case 7: { auto func = FN7(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5); return r; }
    case 8: { auto func = FN8(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_free_object(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5); return r; }
    case 9: { auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_free_object(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5); return r; }
    case 10: { auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5); return r; }
    case 11: { auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5); return r; }
    case 12: { auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5); return r; }
    case 13: { auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5); return r; }
    case 14: { auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4, a5); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3, a4, a5); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2, a3, a4, a5); return r; }
    }
  }
  switch (arity) {
  case 5: { auto func = FN5(f); lean_dec_ref(f); obj* r = func(a1, a2, a3, a4, a5); return r; }
  case 6: { lean_inc(fx(0)); auto func = FN6(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2, a3, a4, a5); return r; }
  case 7: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN7(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5); return r; }
  case 8: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); auto func = FN8(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_dec_ref(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5); return r; }
  case 9: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5); return r; }
  case 10: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5); return r; }
  case 11: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5); return r; }
  case 12: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5); return r; }
  case 13: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5); return r; }
  case 14: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4, a5); return r; }
  case 15: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3, a4, a5); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); lean_inc(fx(10)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_object* x10 = fx(10); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2, a3, a4, a5); return r; }
  default:
    obj * as[5] = { a1, a2, a3, a4, a5 };
    return apply_exact(f, as, 5);
  }
} else if (arity < fixed + 5) {
  obj * as[5] = { a1, a2, a3, a4, a5 };
  return apply_oversat(f, as, 5);
} else {
  return fix_args(f, {a1, a2, a3, a4, a5});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_5(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5) {
if (LEAN_LIKELY(!lean_is_scalar(f))) {
  if (is_exact_without_captures(f, 5)) {
    if (release_kept(f)) return FN5(f)(a1, a2, a3, a4, a5);
  } else {
    unsigned arity = lean_closure_arity(f);
    unsigned fixed = lean_closure_num_fixed(f);
    if (arity == fixed + 5 && arity <= 6 && release_kept(f)) {
      switch (fixed) {
      case 1: { auto func = FN6(f); lean_object* x0 = fx(0); lean_inc(x0); return func(x0, a1, a2, a3, a4, a5); }
      default: lean_unreachable();
      }
    }
  }
}
return apply_5_general(f, a1, a2, a3, a4, a5);
}
__attribute__((noinline))
static obj* apply_6_general(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5, obj* a6) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); lean_dec(a4); lean_dec(a5); lean_dec(a6); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 6) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 6: { auto func = FN6(f); lean_free_object(f); obj* r = func(a1, a2, a3, a4, a5, a6); return r; }
    case 7: { auto func = FN7(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6); return r; }
    case 8: { auto func = FN8(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6); return r; }
    case 9: { auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_free_object(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6); return r; }
    case 10: { auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_free_object(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6); return r; }
    case 11: { auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6); return r; }
    case 12: { auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6); return r; }
    case 13: { auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6); return r; }
    case 14: { auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5, a6); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4, a5, a6); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3, a4, a5, a6); return r; }
    }
  }
  switch (arity) {
  case 6: { auto func = FN6(f); lean_dec_ref(f); obj* r = func(a1, a2, a3, a4, a5, a6); return r; }
  case 7: { lean_inc(fx(0)); auto func = FN7(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6); return r; }
  case 8: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN8(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6); return r; }
  case 9: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_dec_ref(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6); return r; }
  case 10: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6); return r; }
  case 11: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6); return r; }
  case 12: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6); return r; }
  case 13: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6); return r; }
  case 14: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5, a6); return r; }
  case 15: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4, a5, a6); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); lean_inc(fx(9)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_object* x9 = fx(9); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3, a4, a5, a6); return r; }
  default:
    obj * as[6] = { a1, a2, a3, a4, a5, a6 };
    return apply_exact(f, as, 6);
  }
} else if (arity < fixed + 6) {
  obj * as[6] = { a1, a2, a3, a4, a5, a6 };
  return apply_oversat(f, as, 6);
} else {
  return fix_args(f, {a1, a2, a3, a4, a5, a6});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_6(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5, obj* a6) {
if (LEAN_LIKELY(!lean_is_scalar(f))) {
  if (is_exact_without_captures(f, 6)) {
    if (release_kept(f)) return FN6(f)(a1, a2, a3, a4, a5, a6);
  }
}
return apply_6_general(f, a1, a2, a3, a4, a5, a6);
}
extern "C" LEAN_EXPORT obj* lean_apply_7(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5, obj* a6, obj* a7) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); lean_dec(a4); lean_dec(a5); lean_dec(a6); lean_dec(a7); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 7) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 7: { auto func = FN7(f); lean_free_object(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7); return r; }
    case 8: { auto func = FN8(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7); return r; }
    case 9: { auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7); return r; }
    case 10: { auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_free_object(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7); return r; }
    case 11: { auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_free_object(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7); return r; }
    case 12: { auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7); return r; }
    case 13: { auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7); return r; }
    case 14: { auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6, a7); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5, a6, a7); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4, a5, a6, a7); return r; }
    }
  }
  switch (arity) {
  case 7: { auto func = FN7(f); lean_dec_ref(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7); return r; }
  case 8: { lean_inc(fx(0)); auto func = FN8(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7); return r; }
  case 9: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN9(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7); return r; }
  case 10: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_dec_ref(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7); return r; }
  case 11: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7); return r; }
  case 12: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7); return r; }
  case 13: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7); return r; }
  case 14: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6, a7); return r; }
  case 15: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5, a6, a7); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); lean_inc(fx(8)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_object* x8 = fx(8); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4, a5, a6, a7); return r; }
  default:
    obj * as[7] = { a1, a2, a3, a4, a5, a6, a7 };
    return apply_exact(f, as, 7);
  }
} else if (arity < fixed + 7) {
  obj * as[7] = { a1, a2, a3, a4, a5, a6, a7 };
  return apply_oversat(f, as, 7);
} else {
  return fix_args(f, {a1, a2, a3, a4, a5, a6, a7});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_8(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5, obj* a6, obj* a7, obj* a8) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); lean_dec(a4); lean_dec(a5); lean_dec(a6); lean_dec(a7); lean_dec(a8); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 8) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 8: { auto func = FN8(f); lean_free_object(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8); return r; }
    case 9: { auto func = FN9(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
    case 10: { auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
    case 11: { auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_free_object(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
    case 12: { auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_free_object(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
    case 13: { auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
    case 14: { auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
    }
  }
  switch (arity) {
  case 8: { auto func = FN8(f); lean_dec_ref(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8); return r; }
  case 9: { lean_inc(fx(0)); auto func = FN9(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
  case 10: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN10(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
  case 11: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_dec_ref(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
  case 12: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
  case 13: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
  case 14: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
  case 15: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); lean_inc(fx(7)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_object* x7 = fx(7); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5, a6, a7, a8); return r; }
  default:
    obj * as[8] = { a1, a2, a3, a4, a5, a6, a7, a8 };
    return apply_exact(f, as, 8);
  }
} else if (arity < fixed + 8) {
  obj * as[8] = { a1, a2, a3, a4, a5, a6, a7, a8 };
  return apply_oversat(f, as, 8);
} else {
  return fix_args(f, {a1, a2, a3, a4, a5, a6, a7, a8});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_9(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5, obj* a6, obj* a7, obj* a8, obj* a9) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); lean_dec(a4); lean_dec(a5); lean_dec(a6); lean_dec(a7); lean_dec(a8); lean_dec(a9); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 9) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 9: { auto func = FN9(f); lean_free_object(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
    case 10: { auto func = FN10(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
    case 11: { auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
    case 12: { auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_free_object(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
    case 13: { auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_free_object(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
    case 14: { auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
    }
  }
  switch (arity) {
  case 9: { auto func = FN9(f); lean_dec_ref(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
  case 10: { lean_inc(fx(0)); auto func = FN10(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
  case 11: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN11(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
  case 12: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_dec_ref(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
  case 13: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
  case 14: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
  case 15: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); lean_inc(fx(6)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_object* x6 = fx(6); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6, a7, a8, a9); return r; }
  default:
    obj * as[9] = { a1, a2, a3, a4, a5, a6, a7, a8, a9 };
    return apply_exact(f, as, 9);
  }
} else if (arity < fixed + 9) {
  obj * as[9] = { a1, a2, a3, a4, a5, a6, a7, a8, a9 };
  return apply_oversat(f, as, 9);
} else {
  return fix_args(f, {a1, a2, a3, a4, a5, a6, a7, a8, a9});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_10(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5, obj* a6, obj* a7, obj* a8, obj* a9, obj* a10) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); lean_dec(a4); lean_dec(a5); lean_dec(a6); lean_dec(a7); lean_dec(a8); lean_dec(a9); lean_dec(a10); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 10) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 10: { auto func = FN10(f); lean_free_object(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
    case 11: { auto func = FN11(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
    case 12: { auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
    case 13: { auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_free_object(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
    case 14: { auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_free_object(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
    }
  }
  switch (arity) {
  case 10: { auto func = FN10(f); lean_dec_ref(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
  case 11: { lean_inc(fx(0)); auto func = FN11(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
  case 12: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN12(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
  case 13: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_dec_ref(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
  case 14: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
  case 15: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); lean_inc(fx(5)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_object* x5 = fx(5); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); return r; }
  default:
    obj * as[10] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10 };
    return apply_exact(f, as, 10);
  }
} else if (arity < fixed + 10) {
  obj * as[10] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10 };
  return apply_oversat(f, as, 10);
} else {
  return fix_args(f, {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_11(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5, obj* a6, obj* a7, obj* a8, obj* a9, obj* a10, obj* a11) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); lean_dec(a4); lean_dec(a5); lean_dec(a6); lean_dec(a7); lean_dec(a8); lean_dec(a9); lean_dec(a10); lean_dec(a11); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 11) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 11: { auto func = FN11(f); lean_free_object(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); return r; }
    case 12: { auto func = FN12(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); return r; }
    case 13: { auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); return r; }
    case 14: { auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_free_object(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_free_object(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_free_object(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); return r; }
    }
  }
  switch (arity) {
  case 11: { auto func = FN11(f); lean_dec_ref(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); return r; }
  case 12: { lean_inc(fx(0)); auto func = FN12(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); return r; }
  case 13: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN13(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); return r; }
  case 14: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_dec_ref(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); return r; }
  case 15: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); lean_inc(fx(4)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_object* x4 = fx(4); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); return r; }
  default:
    obj * as[11] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11 };
    return apply_exact(f, as, 11);
  }
} else if (arity < fixed + 11) {
  obj * as[11] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11 };
  return apply_oversat(f, as, 11);
} else {
  return fix_args(f, {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_12(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5, obj* a6, obj* a7, obj* a8, obj* a9, obj* a10, obj* a11, obj* a12) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); lean_dec(a4); lean_dec(a5); lean_dec(a6); lean_dec(a7); lean_dec(a8); lean_dec(a9); lean_dec(a10); lean_dec(a11); lean_dec(a12); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 12) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 12: { auto func = FN12(f); lean_free_object(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12); return r; }
    case 13: { auto func = FN13(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12); return r; }
    case 14: { auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_free_object(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_free_object(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12); return r; }
    }
  }
  switch (arity) {
  case 12: { auto func = FN12(f); lean_dec_ref(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12); return r; }
  case 13: { lean_inc(fx(0)); auto func = FN13(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12); return r; }
  case 14: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN14(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12); return r; }
  case 15: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_dec_ref(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); lean_inc(fx(3)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_object* x3 = fx(3); lean_dec_ref(f); obj* r = func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12); return r; }
  default:
    obj * as[12] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12 };
    return apply_exact(f, as, 12);
  }
} else if (arity < fixed + 12) {
  obj * as[12] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12 };
  return apply_oversat(f, as, 12);
} else {
  return fix_args(f, {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_13(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5, obj* a6, obj* a7, obj* a8, obj* a9, obj* a10, obj* a11, obj* a12, obj* a13) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); lean_dec(a4); lean_dec(a5); lean_dec(a6); lean_dec(a7); lean_dec(a8); lean_dec(a9); lean_dec(a10); lean_dec(a11); lean_dec(a12); lean_dec(a13); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 13) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 13: { auto func = FN13(f); lean_free_object(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13); return r; }
    case 14: { auto func = FN14(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_free_object(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13); return r; }
    }
  }
  switch (arity) {
  case 13: { auto func = FN13(f); lean_dec_ref(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13); return r; }
  case 14: { lean_inc(fx(0)); auto func = FN14(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13); return r; }
  case 15: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN15(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); lean_inc(fx(2)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_object* x2 = fx(2); lean_dec_ref(f); obj* r = func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13); return r; }
  default:
    obj * as[13] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13 };
    return apply_exact(f, as, 13);
  }
} else if (arity < fixed + 13) {
  obj * as[13] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13 };
  return apply_oversat(f, as, 13);
} else {
  return fix_args(f, {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_14(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5, obj* a6, obj* a7, obj* a8, obj* a9, obj* a10, obj* a11, obj* a12, obj* a13, obj* a14) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); lean_dec(a4); lean_dec(a5); lean_dec(a6); lean_dec(a7); lean_dec(a8); lean_dec(a9); lean_dec(a10); lean_dec(a11); lean_dec(a12); lean_dec(a13); lean_dec(a14); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 14) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 14: { auto func = FN14(f); lean_free_object(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14); return r; }
    case 15: { auto func = FN15(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_free_object(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14); return r; }
    }
  }
  switch (arity) {
  case 14: { auto func = FN14(f); lean_dec_ref(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14); return r; }
  case 15: { lean_inc(fx(0)); auto func = FN15(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14); return r; }
  case 16: { lean_inc(fx(0)); lean_inc(fx(1)); auto func = FN16(f); lean_object* x0 = fx(0); lean_object* x1 = fx(1); lean_dec_ref(f); obj* r = func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14); return r; }
  default:
    obj * as[14] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14 };
    return apply_exact(f, as, 14);
  }
} else if (arity < fixed + 14) {
  obj * as[14] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14 };
  return apply_oversat(f, as, 14);
} else {
  return fix_args(f, {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_15(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5, obj* a6, obj* a7, obj* a8, obj* a9, obj* a10, obj* a11, obj* a12, obj* a13, obj* a14, obj* a15) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); lean_dec(a4); lean_dec(a5); lean_dec(a6); lean_dec(a7); lean_dec(a8); lean_dec(a9); lean_dec(a10); lean_dec(a11); lean_dec(a12); lean_dec(a13); lean_dec(a14); lean_dec(a15); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 15) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 15: { auto func = FN15(f); lean_free_object(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15); return r; }
    case 16: { auto func = FN16(f); lean_object* x0 = fx(0); lean_free_object(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15); return r; }
    }
  }
  switch (arity) {
  case 15: { auto func = FN15(f); lean_dec_ref(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15); return r; }
  case 16: { lean_inc(fx(0)); auto func = FN16(f); lean_object* x0 = fx(0); lean_dec_ref(f); obj* r = func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15); return r; }
  default:
    obj * as[15] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15 };
    return apply_exact(f, as, 15);
  }
} else if (arity < fixed + 15) {
  obj * as[15] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15 };
  return apply_oversat(f, as, 15);
} else {
  return fix_args(f, {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_16(obj* f, obj* a1, obj* a2, obj* a3, obj* a4, obj* a5, obj* a6, obj* a7, obj* a8, obj* a9, obj* a10, obj* a11, obj* a12, obj* a13, obj* a14, obj* a15, obj* a16) {
if (lean_is_scalar(f)) { lean_dec(a1); lean_dec(a2); lean_dec(a3); lean_dec(a4); lean_dec(a5); lean_dec(a6); lean_dec(a7); lean_dec(a8); lean_dec(a9); lean_dec(a10); lean_dec(a11); lean_dec(a12); lean_dec(a13); lean_dec(a14); lean_dec(a15); lean_dec(a16); return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + 16) {
  if (lean_is_exclusive(f)) {
    switch (arity) {
    case 16: { auto func = FN16(f); lean_free_object(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16); return r; }
    }
  }
  switch (arity) {
  case 16: { auto func = FN16(f); lean_dec_ref(f); obj* r = func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16); return r; }
  default:
    obj * as[16] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16 };
    return apply_exact(f, as, 16);
  }
} else if (arity < fixed + 16) {
  obj * as[16] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16 };
  return apply_oversat(f, as, 16);
} else {
  return fix_args(f, {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16});
}
}
extern "C" LEAN_EXPORT obj* lean_apply_m(obj* f, unsigned n, obj** as) {
lean_assert(n > 16);
if (lean_is_scalar(f)) { for (unsigned i = 0; i < n; i++) { lean_dec(as[i]); } return f; } // f is an erased proof
unsigned arity = lean_closure_arity(f);
unsigned fixed = lean_closure_num_fixed(f);
if (arity == fixed + n) {
  return apply_exact(f, as, n);
} else if (arity < fixed + n) {
  unsigned m = arity - fixed;
  obj * new_f;
  if (arity > LEAN_CLOSURE_MAX_ARGS) {
    // `f`'s code takes its arguments as an array
    new_f = apply_exact(f, as, m);
  } else {
    // `f`'s code takes `arity` separate arguments, so it must not be invoked through `FNN`;
    // `lean_apply_n` dispatches on `m` and consumes `f`.
    new_f = lean_apply_n(f, m, as);
  }
  return lean_apply_n(new_f, n - m, &as[m]);
} else {
  return fix_args(f, n, as);
}
}
extern "C" LEAN_EXPORT obj* lean_apply_n(obj* f, unsigned n, obj** as) {
switch (n) {
case 0: lean_unreachable();
case 1: return lean_apply_1(f, as[0]);
case 2: return lean_apply_2(f, as[0], as[1]);
case 3: return lean_apply_3(f, as[0], as[1], as[2]);
case 4: return lean_apply_4(f, as[0], as[1], as[2], as[3]);
case 5: return lean_apply_5(f, as[0], as[1], as[2], as[3], as[4]);
case 6: return lean_apply_6(f, as[0], as[1], as[2], as[3], as[4], as[5]);
case 7: return lean_apply_7(f, as[0], as[1], as[2], as[3], as[4], as[5], as[6]);
case 8: return lean_apply_8(f, as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7]);
case 9: return lean_apply_9(f, as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8]);
case 10: return lean_apply_10(f, as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9]);
case 11: return lean_apply_11(f, as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9], as[10]);
case 12: return lean_apply_12(f, as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9], as[10], as[11]);
case 13: return lean_apply_13(f, as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9], as[10], as[11], as[12]);
case 14: return lean_apply_14(f, as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9], as[10], as[11], as[12], as[13]);
case 15: return lean_apply_15(f, as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9], as[10], as[11], as[12], as[13], as[14]);
case 16: return lean_apply_16(f, as[0], as[1], as[2], as[3], as[4], as[5], as[6], as[7], as[8], as[9], as[10], as[11], as[12], as[13], as[14], as[15]);
default: return lean_apply_m(f, n, as);
}
}
}
