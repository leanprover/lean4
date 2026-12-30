# LAsm

LAsm is a small portable language embedded in Lean for implementing decision procedures with high performance.
It is designed to support verification of concrete programs (in LAsm) and compilers (to and from LAsm).
A simple reference interpreter and a bytecode interpreter are provided and proven to be sound against the semantics and indistinguishable on deterministic programs.

## Language overview

LAsm is an imperative language with [functional SSA](https://www.cs.princeton.edu/~appel/papers/ssafun.pdf) data flow and [block-structured control flow](https://c9x.me/compile/doc/il.html#Control).
Blocks and stack-allocation preludes are contained in functions, and functions and static-initialization directives are contained in modules.
The canonical [syntax](./MemCfg/Impl/Syntax.lean) and [semantics](./MemCfg/Impl/Semantics.lean) are encoded using verification-oriented higher-order techniques ([PHOAS](https://adam.chlipala.net/papers/PhoasICFP08/PhoasICFP08.pdf) and [Omnisemantics](https://dl.acm.org/doi/pdf/10.1145/3579834)).

### Types and operations

The SSA operations act on bitvectors of length 64, 32, and 1 (booleans).
Standard signed-integer and unsigned-integer arithmetic operations and logical operations are supported along with floating-point arithmetic,
on these same types distinguished by size (in bits) but not by what the bits represent.

### Memory

Stores and loads operate on 64-bit and 32-bit values and on low 16-bit and 8-bit parts thereof (sign-extended or zero-extended).
Memory is represented as a map from 32-bit or 64-bit addresses (`AddrWidth`) to bytes, and can be allocated in the following ways:

- A module can allocate both read/write memory and read-only memory with different alignments per allocation.
- A function definition can declare zero or more stack allocations only before its body; they are deallocated after the function returns.
- A function body can only load from and store into previously allocated memory and has no built-in allocation operations.

There is no notion of block scope or address-taken temporaries,
so built-in stack allocation within (or scoped to) a block or loop body is not supported (though allocators implemented in LAsm can still be called).

## Semantics and implementations

The weakest-precondition semantics allows us to intentionally underspecify aspects of program execution.
Even when building ultimately deterministic programs, this is desirable to account for low-level nondeterministic behavior during execution such as memory allocation or engineering abstractions over nonidentical target platforms.
The semantics also disallows certain program behaviors ("undefined behavior"), but this is used sparingly.
For example, accessing an unmapped memory address is disallowed.

As purely functional interpreters are inherently deterministic, it is in general possible that two sound (semantics-conformant) interpretations of the same program disagree.
However, it is possible to prove using the semantics that a program always has a single valid end state,
and in that case it follows that any two sound interpreters will return the same result.

To support expedient interoperability between different implementations, we suggest structuring top-level module interfaces around functions that take (up to) three byte arrays as input, potentially write to some of them, and produce a return code.
Some implementations may support more flexible interfaces, but our verified bytecode interpreter is precompiled (by the Lean compiler) for this interface.

We expect that implementations will rely on proofs of safe execution and determinism *as a precondition* of running a program and perform additional memory-limit checks not described in the semantics.
Because function calls are non-recursive and all module and stack allocations have statically known sizes, these checks can be performed ahead of time, avoiding the need for runtime sandboxing.

### Modularity, Env, and State

To future-proof programs (and proofs about programs) in this language against potential additions to this language currently under consideration,
specific extension points are built into the type signatures of syntax and semantics as well as recommended usage of them.

All state is factored into two types per syntactic category.
Parameters that are fixed throughout evaluation are passed around in an `Env`,
while state that varies during execution is passed around in a `State`.
In particular, a `Module.State` contains the read-only and read/write memory,
while a `Body.Env` contains the read-only memory, which is fixed during execution of a function body,
and a `Body.State` contains the read/write memory.

Similarly, case analysis on the syntax and semantics is restricted to implementations of LAsm.
We recommend writing programs and program proofs using only the public, non-`Impl` `LAsm` interfaces (e.g., [`Ops`](./Ops.lean), avoiding [`Impl.Ops`](./Impl/Ops.lean)),
as that is what we will seek to provide a smooth upgrade path for.
We intend to add more syntax and semantics to the interface as the language matures.

## Examples

- [IsEven](./Examples/IsEven.lean)
- [Loop](./Examples/Loop.lean)
- [Underspec](./Examples/Underspec.lean)
