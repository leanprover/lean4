module
import Lean
import all Lean.Kernel.Nbe

/-!
Replay closed `decide +kernel` proofs from Doppio's startup data and alignment padding.
Adapted from https://github.com/leanprover/doppio/tree/83734e6c1ea9fd9afcfa489e7d4fb64cebf7ac47
(Apache-2.0). Check label uniqueness across `checker/start/_start.s` and `checker/start/os.s`.
Compare the messages with the packed section from `Doppio/Bytes/Binary/Rows0.lean` using the
data cases of `Doppio/Bytes/Fast.lean`. The first 256 directives include eight zero-width labels,
so the second part starts at byte 248. Scale the pinned block size calculation separately.
-/

inductive Directive where
  | instr
  | label (name : String)
  | word (width : Nat) (value : Int64)
  | byteArray (bytes : ByteArray)
  deriving DecidableEq

def messages : List (String × ByteArray) := [
  ("_start__doppio", b"doppio: "),
  ("_start__why_no_map", b"cannot map memory (the input, or a work region this large)"),
  ("_start__why_bad_number", b"--work-gib takes a number of GiB, 1 to 65536"),
  ("_start__why_unknown", b"unknown argument"),
  ("_start__why_no_file", b"no input file"),
  ("_start__why_no_open", b"cannot open the input file"),
  ("_start__why_no_read", b"cannot read the input file"),
  ("_start__why_too_large", b"the input is not smaller than the work region (--work-gib)"),
  ("_start__why_parse_accept", b"cl_parse answered ACCEPT, which only cl_fold may answer"),
  ("_start__why_no_give_back", b"cannot give the input's pages back"),
  ("_start__why_bad_code", b"the checker returned a code that is none of its four answers"),
  ("_start__usage", b"\nusage: doppio FILE [--work-gib N]\n"),
  ("_start__verdict", b"verdict 0\n\x00\x00\x00\x00\x00\x00verdict 1\n\x00\x00\x00\x00\x00\x00verdict 2\n\x00\x00\x00\x00\x00\x00verdict 3\n\x00\x00\x00\x00\x00\x00")]

def rodata : List Directive := messages.flatMap fun (label, bytes) =>
  .label label :: bytes.data.toList.map fun b => .word 1 (Int64.ofNat b.toNat)

def startLabels : List String := [
  "_start", "_start__arg", "_start__digit", "_start__number", "_start__file", "_start__next",
  "_start__parsed", "_start__read", "_start__too_large", "_start__read_all", "_start__answer",
  "_start__no_map", "_start__bad_number", "_start__unknown", "_start__no_file",
  "_start__no_open", "_start__no_read", "_start__parse_accept", "_start__no_give_back",
  "_start__bad_code", "_start__die", "os_openat", "os_read", "os_mmap", "os_madvise",
  "os_write", "os_exit"] ++ messages.map Prod.fst

def isInstrDir : Directive → Bool
  | .instr => true
  | _ => false

def minSize : Directive → Nat
  | .instr => 1
  | .label _ => 0
  | .word n _ => n
  | .byteArray arr => arr.size

-- The executable stores the first byte in the low bits of the packed section.
def packed : Nat :=
  [0x206b726f77206120726f202c7475706e6920656874282079726f6d656d2070616d20746f6e6e6163203a6f6970706f64,
   0x4720666f207265626d756e20612073656b6174206269672d6b726f772d2d29656772616c2073696874206e6f69676572,
   0x6f6e6e6163656c6966207475706e69206f6e746e656d75677261206e776f6e6b6e753633353536206f742031202c4269,
   0x74656c6966207475706e6920656874206461657220746f6e6e6163656c6966207475706e6920656874206e65706f2074,
   0x2d2d28206e6f69676572206b726f7720656874206e6168742072656c6c616d7320746f6e207369207475706e69206568,
   0x6c6320796c6e6f206863696877202c545045434341206465726577736e612065737261705f6c63296269672d6b726f77,
   0x61622073656761702073277475706e6920656874206576696720746f6e6e6163726577736e612079616d20646c6f665f,
   0x746920666f20656e6f6e20736920746168742065646f6320612064656e72757465722072656b63656863206568746b63,
   0x5d4e206269672d6b726f772d2d5b20454c4946206f6970706f64203a65676173750a73726577736e612072756f662073,
   0xa3220746369647265760000000000000a3120746369647265760000000000000a3020746369647265760a,
   0xa33207463696472657600].foldr
    (fun chunk acc => Nat.add chunk (Nat.shiftLeft acc 384)) 0

def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: leBytes n (v / 256)

-- Force the new window and offset before the recursive call, as in Doppio/Bytes/Fast.lean.
def force {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def walkFast : Nat → Nat → List Directive → Option Nat
  | _, o, [] => some o
  | N, o, .label _ :: ds => walkFast N o ds
  | N, o, .word n v :: ds =>
    bif Nat.beq (Nat.mod N (Nat.pow 256 n)) (Nat.mod v.toBitVec.toNat (Nat.pow 256 n)) then
      force (Nat.shiftRight N (Nat.mul 8 n)) fun N' => force (Nat.add o n) fun o' => walkFast N' o' ds
    else none
  | N, o, .byteArray arr :: ds =>
    if Nat.ble arr.size 1024 = true ∧ leBytes arr.size N = arr.data.toList.map UInt8.toNat then
      force (Nat.shiftRight N (Nat.mul 8 arr.size)) fun N' => force (Nat.add o arr.size) fun o' =>
        walkFast N' o' ds
    else none
  | _, _, .instr :: _ => none

theorem start_nodup : startLabels.Nodup := by decide +kernel
theorem start_ro_data : (rodata.all fun d => !isInstrDir d) = true := by decide +kernel
theorem noInstr : ∀ d ∈ rodata, isInstrDir d = false := by decide +kernel
theorem verdict : ((rodata.take 445).map minSize).sum + 64 ≤ (rodata.map minSize).sum := by decide +kernel
theorem verdictLabel : rodata[445]? = some (.label "_start__verdict") := by decide +kernel
theorem startRodata0 : walkFast packed 0 (rodata.take 256) = some 248 := by decide +kernel
theorem startRodata1 : walkFast (packed >>> (8 * 248)) 248 (rodata.drop 256) = some 497 := by decide +kernel
theorem rodata22 : walkFast 0 29515 [.byteArray ⟨#[0, 0, 0, 0, 0]⟩] = some 29520 := by decide +kernel

def pinnedSize (n : Nat) : Bool :=
  decide (((List.replicate n (Directive.word 8 0)).map minSize).sum = 8 * n)

open Lean in
run_meta do
  let env := (← getEnv).toKernelEnv
  let count := if (← IO.getEnv "TEST_BENCH") == some "1" then 10 else 1
  let enabled := (← IO.getEnv "LEAN_KERNEL_NBE").getD "on" == "on"
  for name in [``start_nodup, ``start_ro_data, ``noInstr, ``verdict, ``verdictLabel,
      ``startRodata0, ``startRodata1, ``rodata22] do
    let .thmInfo thm ← getConstInfo name | throwError "expected theorem {name}"
    let .thmInfo aux ← getConstInfo thm.value.constName! | throwError "missing auxiliary for {name}"
    unless aux.value.appArg!.isAppOfArity ``nbeReduce 2 do throwError "missing hint on {name}"
    let decl := Declaration.thmDecl { aux with name := `replay }
    let checked ← ofExceptKernelException ((env.enableDiag true).resetDiag.addDeclCore 0 0 decl none)
    let fallback := checked.getDiagnostics.unfoldCounter.contains ``Decidable.decide
    if enabled && fallback then throwError "unexpected fallback on {name}"
    let start ← IO.monoNanosNow
    for _ in [:count] do
      let result ← IO.lazyPure fun _ => env.addDeclCore 0 0 decl none
      unless result.isOk do throwError "replay failed for {name}"
    let elapsed := (← IO.monoNanosNow) - start
    IO.println s!"measurement: {privateToUserName name} {elapsed.toFloat / count.toFloat / 1e9} s"
  let n := if (← IO.getEnv "TEST_BENCH") == some "1" then 100000 else 256
  let e := mkApp (mkConst ``pinnedSize) (mkRawNatLit n)
  let start ← IO.monoNanosNow
  unless (← Kernel.Nbe.evalBoolForKernel env e 134217728) == .true do throwError "failed pinned size"
  IO.println s!"measurement: pinnedSize {((← IO.monoNanosNow) - start).toFloat / 1e9} s"
