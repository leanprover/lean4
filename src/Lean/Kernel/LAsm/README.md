# LAsm
LAsm is a low-level IR for verified compilation of decision procedures with high performance. 

## Language overview
The source language is an imperative language with functional SSA [link paper] semantics [link omnisemantics] that extends the PHOAS technique [link PHOAS paper] to control flow constructs and module function exports. 

### Base types
The base types are bitvectors of length 1 (encoding booleans), 32, and 64, which might encode unsigned or signed integers, or single or double precision floats. Most arithmetic operations are done on bitvectors of width 32 or 64.

### Program construct hierarchy
There are three program constructs in the language: `Body`, `FuncDef`, and `Module`. A module can define and export functions as well as allocate read-only and read/write memory. Control flow in the function body is managed by a `loop` construct creating two labeled sections for the loop body and the return block, a conditional branching construct `ite`, and an unconditional jump `goto` to a label. 

### Memory
Memory is represented as a map from 64-bit addresses to bytes, and can be allocated in the following ways:

- A module can allocate both read/write memory and read-only memory with different alignments per allocation.
- A function definition can declare stack allocation only before the body is declared, which is then deallocated after the function returns. A function definition can contain multiple `stackalloc` constructors with varying sizes and alignments, and cannot allocate read-only memory. 
- A function body can only load and store into previously allocated memory by either the function or the module, and cannot allocate any memory.

### Env and State
Parameters that are fixed are passed around in an `Env`, while parameters that vary during execution are passed around in a `State`. In particular, a `Module.State` contains the read-only and read/write memory, while a `Body.Env` contains the read-only memory, which is fixed during execution of a program body, and a `Body.State` contains the read/write memory.

## Correctness of fast interpreter
The weakest-precondition style semantics allows us to neatly intentionally underspecify aspects of program execution for deterministic programs. This is desirable to account for nondeterministic behavior during execution such as memory allocation. The semantics also disallow certain program behaviors such as loading from an address that is not in allocated memory.

We can then show that if a program has a single valid end state, then any two sound interpreters will return the same result. In the context of the bytecode interpreter, functions exported by a module take three byte arrays with three addresses as input, and return an address to the output. The bytecode interpreter is proved to be sound, so the determinism theorem says that given that the fast interpreter is compiled correctly (by the Lean compiler), it will terminate in the correct end state. 

## Directory overview and public interface
To preserve compatibility in case we add constructs to the language in the future, users should interact with a public interface to the language instead of the private implementation. Private definitions are in directories labeled `*/Impl/`, while public constructors are located at the outer level.

To understand the language constructs, it may be more helpful to look at the `Body`, `FuncDef`, and `Module` definitions in `src/LAsm/MemCfg/Impl/Syntax.lean` and `src/LAsm/MemCfg/Impl/Semantics.lean`. The list of operations can be found in `src/LAsm/Impl/Ops.lean`.

```
├── lake-manifest.json
├── lakefile.toml
├── lean-toolchain
└── src
    └── LAsm
        ├── Impl
        │   └── Ops.lean
        ├── Mem.lean
        ├── MemCfg
        │   ├── Impl   
        │   │   ├── Examples
        │   │   │   ├── IsEven.lean
        │   │   │   └── Loop.lean
        │   │   ├── Interp.lean
        │   │   ├── InterpLemmas.lean
        │   │   ├── Semantics.lean
        │   │   ├── SemanticsLemmas.lean
        │   │   ├── Syntax.lean
        │   │   └── SyntaxRelations.lean
        │   └── Types.lean
        ├── MemLemmas.lean
        ├── Ops.lean
        ├── ToBytes.lean
        └── Types.lean
```