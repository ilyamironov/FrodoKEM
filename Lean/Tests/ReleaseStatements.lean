import Lean

/-!
`lean --run ReleaseStatements.lean modules.txt claims.txt` checks selected
reduction theorems. A policy contains `claim theorem [required ...]` and
`review site operator` lines. Only the result may satisfy a required name.

`--list-choices modules.txt claims.txt` inventories all claims together,
including already reviewed sites. Without claims.txt it seeds the walk with
*every* safe, total declaration in the listed modules. This is discovery,
not a passing audit: inspect the sorted `review` lines before using them.
The unit of review is a declaration/operator pair, not a source location.

This is a syntactic guard, not a proof of non-vacuity or complexity. Inspect
conclusions, not hypotheses, for hidden witnesses. For choice, inspect the
entire statement and referenced definitions, not theorem proof bodies.
-/
open Lean Meta
namespace ReductionAudit

abbrev Sites := Std.HashSet (Name × Name)

structure Policy where
  roots : Array (Name × Array Name) := #[]
  reviewed : Sites := {}

-- `Name.toString` quotes identifiers such as `Example.«pick one»`. Split
-- only outside the quotes so listing output can go back through the parser.
private def fields (s : String) : List String := Id.run do
  let mut result := #[]
  let mut word := ""
  let mut quoted := false
  for c in s.toList do
    if c.isWhitespace && !quoted then
      unless word.isEmpty do result := result.push word
      word := ""
    else
      if c == '«' then quoted := true
      if c == '»' then quoted := false
      word := word.push c
  unless word.isEmpty do result := result.push word
  return result.toList

private def readPolicy (path : String) : IO Policy := do
  let mut p : Policy := {}
  for raw in ← IO.FS.lines path do
    let s := raw.trimAscii.toString
    if s.isEmpty || s.startsWith "#" then continue
    match fields s with
    | ["review", site, op] =>
        let pair := (site.toName, op.toName)
        if p.reviewed.contains pair then throw <| IO.userError s!"Duplicate choice review: {site} {op}"
        p := {p with reviewed := p.reviewed.insert pair}
    | "claim" :: n :: required =>
        if p.roots.any (fun r => r.1 == n.toName) then throw <| IO.userError s!"Duplicate claim: {n}"
        p := {p with roots := p.roots.push (n.toName, (required.map String.toName).toArray)}
    | _ => throw <| IO.userError s!"Bad policy line: {s}"
  if p.roots.isEmpty then throw <| IO.userError "No reduction claims to check"
  return p

-- A narrower release can also have a headline from an imported project library.
-- This restriction is for roots only: never stop the dependency walk here.
private def project (env : Environment) (modules : NameSet) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i.toNat]!
  return modules.contains m || [`SecurityProofs, `Selector, `FO, `GHS25,
    `FrodoSecurityClaims, `FrodoPaperTheorems].any (·.isPrefixOf m)

/-- Drop unused lets and beta arguments *before* looking for required names.
Do not count an occurrence in a premise, even after a let or under a pair. -/
private def resultNames (type : Expr) : MetaM NameSet := do
  let t ← Core.betaReduce (← zetaReduce type)
  let result ← Core.transform t (pre := fun e => do
    if e.isForall then return .visit e.bindingBody!
    return .continue)
  return result.getUsedConstantsAsSet

/-- Inspect the logical shape without reducing the (potentially enormous)
arithmetic or games on either side of a bound. Open dependent binders in
context, and look inside Prop witnesses too: `∃ _ : Nonempty A, True` is
just as weak as `Nonempty A`. A proof field must itself pass the check. -/
private partial def checkResult (root : Name) (fuel : Nat) (t : Expr) : MetaM Unit := do
  if fuel == 0 then throwError "{root}: statement audit exceeded its unfolding budget"
  let visit := checkResult root (fuel - 1)
  let t := t.consumeMData.headBeta.consumeMData
  if let .letE _ _ v b _ := t then return ← visit (b.instantiate1 v)
  if let .forallE _ ty b _ := t then
    if b.isConstOf ``False && (← isProp ty) then return ← visit ty
    return ← forallBoundedTelescope t (some 1) fun _ b => visit b
  let (n, args) := t.getAppFnArgs
  match n, args with
  | ``Exists, #[ty, body] =>
    if ← isProp ty then visit ty
    else unless (← whnfD ty).isConstOf ``Bool do
      throwError "{root}: hidden existential or Nonempty conclusion (unrestricted witness {ty})"
    withLocalDeclD `w ty fun w => visit (body.beta #[w])
  | ``Nonempty, _ => throwError "{root}: hidden existential or Nonempty conclusion"
  | ``And, #[a,b] | ``Or, #[a,b] | ``Iff, #[a,b] => visit a; visit b
  | ``Not, #[a] => visit a
  | ``True, _ | ``False, _ => return
  | _, _ =>
    let env ← getEnv
    -- A proposition can also be an operand (P = True), a branch of an
    -- if/match, or an argument to a predicate. Never unfold LE.le on ℝ.
    let relation := [``Eq, ``HEq, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].contains n
    if !relation && n != ``ite && n != ``dite then
      match env.find? n with
      | some (.inductInfo info) =>
        -- Inspect every constructor, including indexed inductives. Parameters
        -- come from the statement; any remaining data argument is a witness.
        for ctor in info.ctors do
          let c := mkAppN (mkConst ctor t.getAppFn.constLevels!) (args.extract 0 info.numParams)
          forallTelescope (← inferType c) fun fields _ => do
            for field in fields do
              let ty ← inferType field
              unless ← isProp ty do throwError "{root}: hidden data field in {n}"
              visit ty
        return
      | some ci =>
        -- One step at a time, even through irreducible and opaque aliases.
        if !ci.isTheorem && ci.hasValue (allowOpaque := true) then
          let v := ci.instantiateValueLevelParams! t.getAppFn.constLevels! (allowOpaque := true)
          return ← visit (v.beta args)
      | none => pure ()
      let t' ← whnfCore t
      if t' != t then return ← visit t'
    for arg in args do
      lambdaTelescope arg fun _ body => do
        if ← isProp body then visit body
        else if body.isAppOfArity ``Decidable.decide 2 then visit body.getAppArgs[0]!

-- Treat extraction APIs as review boundaries, so a use of Exists.choose
-- doesn't also need reviews for its internal implementation of choice.
private def choice (n : Name) : Bool :=
  [`Classical.choose, `Classical.choice, `Classical.epsilon, `Classical.indefiniteDescription,
   `Classical.strongIndefiniteDescription, `Classical.inhabited_of_nonempty,
   `Classical.inhabited_of_exists, `Classical.arbitrary, `Nonempty.some, `Exists.choose,
   `Nat.find, `Nat.findX, `Function.invFun, `Function.surjInv].contains n

/-- Share one worklist across roots. An imported helper can hide a choice just
as easily as a local one. Follow constructor types under the constructor's own
name, and don't charge the importing site for the same use a second time. -/
private def choiceSites (env : Environment) (roots : Array Name) : MetaM Sites := do
  let mut todo := roots
  let mut seen : NameHashSet := {}
  let mut used : Sites := {}
  while !todo.isEmpty do
    let site := todo.back!
    todo := todo.pop
    if seen.contains site then continue
    seen := seen.insert site
    let some ci := env.find? site | throwError "Missing declaration: {site}"
    let mut deps := ci.type.getUsedConstants
    if !ci.isTheorem then
      if let some v := ci.value? (allowOpaque := true) then deps := deps ++ v.getUsedConstants
      if let .inductInfo i := ci then deps := deps ++ i.ctors.toArray
    for n in deps do
      if choice n then used := used.insert (site, n)
      else unless seen.contains n do todo := todo.push n
  return used

private def sorted (sites : Sites) : Array (Name × Name) :=
  sites.toArray.qsort fun (s, op) (s', op') => if s == s' then Name.lt op op' else Name.lt s s'

private def audit (policy : Option Policy) (modules : NameSet) (listing : Bool) : MetaM Unit := do
  let env ← getEnv
  let mut roots := #[]
  if let some p := policy then
    for (root, required) in p.roots do
      let some (.thmInfo ci) := env.find? root | throwError "Missing reduction theorem: {root}"
      unless project env modules root do throwError "{root}: not a project theorem"
      if !listing then
        if !required.isEmpty then
          let names ← resultNames ci.type
          for n in required do
            unless names.contains n do throwError "{root}: missing result dependency {n}"
        checkResult root 256 ci.type
      roots := roots.push root
  else
    for m in modules do
      let some idx := env.getModuleIdx? m | throwError "Missing release module: {m}"
      for ci in env.header.moduleData[idx.toNat]!.constants do
        if !ci.isUnsafe && !ci.isPartial then roots := roots.push ci.name
  if roots.isEmpty then throwError "No release declarations to check"
  let used ← choiceSites env roots
  if listing then
    for (site, op) in sorted used do
      IO.println s!"review {site} {op}"
    return
  let some p := policy | throwError "Missing reduction policy"
  for (site, op) in sorted used do
    unless p.reviewed.contains (site,op) do throwError "unreviewed choice {op} in {site}"
  for (site, op) in sorted p.reviewed do
    unless used.contains (site,op) do throwError "Stale choice review: {site} {op}"
  IO.println s!"Checked {roots.size} reduction statements and {used.size} reviewed choice sites."

end ReductionAudit

open ReductionAudit in
def main (args : List String) : IO Unit := do
  let (manifest, policy, listing) ← match args with
    | ["--list-choices", m] | [m, "--list-choices"] => pure (m, none, true)
    | ["--list-choices", m, p] | [m, p, "--list-choices"] => pure (m, some p, true)
    | [m, p] => pure (m, some p, false)
    | _ => throw <| IO.userError "Usage: lean --run ReleaseStatements.lean modules.txt claims.txt | --list-choices modules.txt [claims.txt]"
  initSearchPath (← findSysroot)
  let mut modules : NameSet := {}
  let mut imports : Array Import := #[]
  for raw in ← IO.FS.lines manifest do
    let s := raw.trimAscii.toString
    if s.isEmpty || s.startsWith "#" then continue
    let m := s.toName
    if modules.contains m then throw <| IO.userError s!"Duplicate release module: {m}"
    modules := modules.insert m
    imports := imports.push {module := m}
  if imports.isEmpty then throw <| IO.userError "Empty release manifest"
  let p ← policy.mapM readPolicy
  let env ← importModules imports {}
  let _ ← (audit p modules listing).toIO
    {fileName := policy.getD manifest, fileMap := default, maxHeartbeats := 0, maxRecDepth := 15000} {env}
