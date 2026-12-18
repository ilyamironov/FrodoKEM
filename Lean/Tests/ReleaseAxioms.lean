import Lean.Elab

/-! Standalone preflight. Keep `lean --run ReleaseAxioms.lean modules.txt`
usable without a Lake build or an extra .olean on LEAN_PATH. Run the same
inventory and axiom walk as replay, under this very Lean executable. The
normal replay command already includes this check. -/

elab "releaseAuditFile%" : term => return Lean.mkStrLit (← Lean.getFileName)

def main (args : List String) : IO UInt32 := do
  let [manifest] := args | throw <| IO.userError "Usage: lean --run ReleaseAxioms.lean modules.txt"
  let here := (System.FilePath.mk releaseAuditFile%).parent.getD "."
  let replay := here / ".." / "GHS25" / "Replay.lean"
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString
    args := #["--run", replay.toString, "--axioms-only", manifest] }
  child.wait
