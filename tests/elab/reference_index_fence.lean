import Lean.Server.ReferenceIndex.Fence

/-!
Tests the fence of the live layer of the reference index: which writes of a worker and document
version may replace, extend or delete the rows of another writer.
-/

open Lean.Server.ReferenceIndex.Fence

def w (worker version : Nat) : WorkerVersion := { workerId := ⟨worker⟩, version }

-- Any writer may write a module that has no writer yet.
#guard mayReplace none (w 1 1)
-- A newer version of the same worker replaces, an older one does not.
#guard mayReplace (some (w 1 1)) (w 1 2)
#guard mayReplace (some (w 1 2)) (w 1 2)
#guard ! mayReplace (some (w 1 2)) (w 1 1)
-- A newer worker takes over, also with an older document version; an older worker never does.
#guard mayReplace (some (w 1 5)) (w 2 1)
#guard ! mayReplace (some (w 2 1)) (w 1 5)
-- A batch extends only the rows of exactly its own writer.
#guard mayExtend (some (w 1 2)) (w 1 2)
#guard ! mayExtend (some (w 1 2)) (w 1 1)
#guard ! mayExtend (some (w 2 2)) (w 1 2)
#guard ! mayExtend none (w 1 2)
#guard ! mayExtend (some (w 1 2)) (w 1 3)
-- A worker deletes its own rows and those of an older worker, but not those of a newer one.
#guard mayDelete (some (w 1 3)) ⟨1⟩
#guard ! mayDelete (some (w 2 3)) ⟨1⟩
#guard ! mayDelete none ⟨1⟩
#guard mayDelete (some (w 1 3)) ⟨2⟩
