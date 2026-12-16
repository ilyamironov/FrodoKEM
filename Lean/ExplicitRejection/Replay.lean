import Lean.Environment
import Lean.Replay
import Lean.Util.FoldConsts

/-! After building the FO library, run `lake env lean --run Replay.lean`.
Read the compiled FO declarations, then replay them in a kernel environment
that imports only their external dependencies. -/

open Lean

private def keyTheorems : List Name :=
  [`FO.Poly.polynomial_security, `FO.Poly.polynomial_family, `FO.Poly.hardware_iso,
   `FO.Poly.online_correct, `FO.Poly.execution_time, `FO.Adaptive.bitstring_security,
   `FO.bitstring_security, `FO.main_bound, `FO.explicit_from_implicit]

private def readProjectModule (n : Name) : IO ModuleData := do
  let file ← findOLean n
  let mut paths := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then paths := paths.push part
  -- The last part contains the full declarations, including private bodies.
  let parts ← readModuleDataParts paths
  let some (data, _) := parts.back? | throw <| IO.userError s!"No module data for {n}"
  return data

private def duplicateProof (prior ci : ConstantInfo) : IO TheoremVal := do
  unless prior.isTheorem && prior.type == ci.type && prior.levelParams == ci.levelParams do
    throw <| IO.userError s!"Conflicting declarations for {ci.name}"
  let .thmInfo thm := ci | throw <| IO.userError s!"Expected another theorem for {ci.name}"
  return thm

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut modules := #[`FO]
  let mut selected : NameSet := NameSet.empty.insert `FO
  let mut required : NameSet := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut copies : Array TheoremVal := #[]
  let mut theorems := 0
  let mut skipped := 0
  -- Discover the FO import closure without importing FO into the kernel.
  let mut i := 0
  while h : i < modules.size do
    let n := modules[i]
    i := i + 1
    let data ← readProjectModule n
    for dep in data.imports do
      if (`FO).isPrefixOf dep.module then
        unless selected.contains dep.module do
          selected := selected.insert dep.module
          modules := modules.push dep.module
      else
        required := required.insert dep.module
    for ci in data.constants do
      if ci.isAxiom then throw <| IO.userError s!"Project axiom {ci.name} in {n}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"Declaration {ci.name} in {n} uses sorryAx"
      if ci.isUnsafe || ci.isPartial then
        if ci.isTheorem then throw <| IO.userError s!"Cannot replay theorem {ci.name} in {n}"
        skipped := skipped + 1
        continue
      if let some prior := constants[ci.name]? then
        if prior != ci then copies := copies.push (← duplicateProof prior ci)
      else
        if ci.isTheorem then theorems := theorems + 1
        constants := constants.insert ci.name ci

  let imports := (required.toArray.qsort Name.lt).map fun n => ({module := n} : Import)
  let base ← importModules imports {}
  for n in base.header.moduleNames do
    if (`FO).isPrefixOf n then throw <| IO.userError s!"Initial environment already imports {n}"
  for n in keyTheorems do
    unless constants[n]?.any (·.isTheorem) && !base.contains n do
      throw <| IO.userError s!"Expected a project theorem named {n}"

  -- Equation lemmas can occur under the same name in several modules.
  -- The kernel skips duplicate theorem names, so give each additional
  -- proof a fresh name, including any already present in the imports.
  let mut replay := constants
  for (name, ci) in constants do
    if let some prior := base.find? name then
      copies := copies.push (← duplicateProof prior ci)
      replay := replay.erase name
  for thm in copies, j in [:copies.size] do
    let name := Name.num `ExplicitRejectionReplayCopy j
    if replay.contains name || base.contains name then
      throw <| IO.userError s!"Replay name collision for {name}"
    replay := replay.insert name (.thmInfo { thm with name, all := [name] })
  let checked ← base.toKernelEnv.replay replay
  for (name, _) in replay do
    if (checked.find? name).isNone then throw <| IO.userError s!"Replay omitted {name}"
  IO.println s!"Kernel replay passed for {constants.size} distinct safe, total declarations ({theorems} theorems) from {modules.size} FO modules."
  IO.println s!"Additional proofs checked under fresh names: {copies.size}."
  IO.println s!"Skipped {skipped} unsafe or partial declarations. No theorems skipped."
  IO.println "No project axioms or direct uses of sorryAx."
