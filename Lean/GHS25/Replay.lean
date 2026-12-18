import Lean.Replay
import Lean.Environment
import Lean.Util.FoldConsts

/-! Send the ported modules back through Lean's kernel as one batch.
Only the dependencies outside this list enter the initial environment.
Kernel type-checking permits axioms, so both replay and the standalone
`--axioms-only` preflight audit the actual terms, not cached axiom sets. -/

open Lean

/-- Include every replay root, even unused definitions and renamed proof copies.
For a shared theorem the kernel keeps the import's proof; the distinct project
proof is a separate root under a fresh name. Follow both, across all imports. -/
private def checkAxioms (base : Kernel.Environment) (roots : Std.HashMap Name ConstantInfo) : IO Unit := do
  if roots.isEmpty then throw <| IO.userError "No release declarations to check"
  let mut todo := roots.keysArray
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := base.find? n <|> roots[n]?
      | throw <| IO.userError s!"Unresolved dependency: {n}"
    if ci.isAxiom && ![``propext, ``Classical.choice, ``Quot.sound].contains n then
      throw <| IO.userError s!"Unapproved axiom: {n}"
    -- Includes types, opaque bodies, theorem proofs, constructors and recursors.
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
    if let .inductInfo i := ci then
      for dep in i.all do unless seen.contains dep do todo := todo.push dep
    if let .recInfo r := ci then
      for rule in r.rules do
        for dep in rule.rhs.getUsedConstants do
          unless seen.contains dep do todo := todo.push dep
  IO.println s!"Checked transitive axiom dependencies of {roots.size} release declarations."

def main (args : List String) : IO Unit := do
  let (path, axiomsOnly) ← match args with
    | [path] => pure (path, false)
    | ["--axioms-only", path] => pure (path, true)
    | _ => throw <| IO.userError "Usage: lean --run Replay.lean [--axioms-only] modules.txt"
  initSearchPath (← findSysroot)
  let mut names := #[]
  let mut selected : NameSet := {}
  for line in ← IO.FS.lines path do
    let s := line.trimAscii.toString
    if s.isEmpty || s.startsWith "#" then continue
    let n := s.toName
    if selected.contains n then throw <| IO.userError s!"Duplicate module {n}"
    selected := selected.insert n
    names := names.push n
  if names.isEmpty then throw <| IO.userError "Empty release manifest"
  let mut required : NameSet := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut copies : Array TheoremVal := #[]
  let mut theorems := 0
  let mut skipped := 0
  for n in names do
    let file ← findOLean n
    -- A rebuild without `module` may leave stale sidecars on disk. They
    -- aren't valid parts of the new image. Never select them by existence.
    let (main, _) ← readModuleData file
    let data ← if main.isModule then do
      let server := OLeanLevel.server.adjustFileName file
      let priv := OLeanLevel.private.adjustFileName file
      unless (← server.pathExists) && (← priv.pathExists) do
        throw <| IO.userError s!"Missing private module data for {n}"
      let parts ← readModuleDataParts #[file, server, priv]
      let some (data, _) := parts.back? | throw <| IO.userError s!"No module data for {n}"
      pure data
    else pure main
    for dep in data.imports do
      unless selected.contains dep.module do
        required := required.insert dep.module
    for ci in data.constants do
      -- Reject even unused, unsafe, duplicate or allowlist-named project axioms.
      if ci.isAxiom then throw <| IO.userError s!"Unapproved axiom: {ci.name} (project module {n})"
      if let some prev := constants[ci.name]? then
        if prev != ci then
          unless prev.isTheorem && prev.type == ci.type && prev.levelParams == ci.levelParams do
            throw <| IO.userError s!"Different signatures for {ci.name}"
          let .thmInfo extra := ci | throw <| IO.userError s!"Different definitions for {ci.name}"
          copies := copies.push extra
        continue
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        if ci.isTheorem then throw <| IO.userError s!"Cannot replay theorem {ci.name}"
      else
        if ci.isTheorem then theorems := theorems + 1
        constants := constants.insert ci.name ci
  if !axiomsOnly && theorems == 0 then throw <| IO.userError "Empty theorem inventory"
  let imports := (required.toArray.qsort Name.lt).map fun n => ({module := n} : Import)
  let base ← importModules imports {}
  for n in names do
    if (base.getModuleIdx? n).isSome then
      throw <| IO.userError s!"Initial environment already imports {n}"
  let mut shared := 0
  for (name, ci) in constants do
    if let some prior := base.find? name then
      if prior != ci then
        unless prior.isTheorem && prior.type == ci.type && prior.levelParams == ci.levelParams do
          throw <| IO.userError s!"Different imported signature for {name}"
        let .thmInfo extra := ci | throw <| IO.userError s!"Different definitions for {name}"
        copies := copies.push extra
      shared := shared + 1
  -- An equation theorem may be generated by several modules. Check each
  -- distinct proof term, assigning a fresh name to each additional copy.
  let mut replay := constants
  for thm in copies, i in [:copies.size] do
    let name := Name.num `GHS25ReplayCopy i
    if replay.contains name || base.contains name then throw <| IO.userError "Replay name collision"
    replay := replay.insert name (.thmInfo { thm with name, all := [name] })
  checkAxioms base.toKernelEnv replay
  if axiomsOnly then return
  IO.println s!"Shared with the imports: {shared} names. Additional proof terms: {copies.size}."
  let checked ← base.toKernelEnv.replay replay
  for (name, _) in replay do
    if (checked.find? name).isNone then
      throw <| IO.userError s!"Replay omitted {name}"
  IO.println s!"Kernel replay succeeded across {names.size} modules. Checked {constants.size} distinct declarations including {theorems} theorems."
  IO.println s!"Excluded {skipped} unsafe or partial declarations, including zero theorems."
