import RoutePackedRun

namespace Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}

open Figure5LimitedEncoding (bits)
open Source.Translate MatrixOracle.Fetch

abbrev cap (q : ℕ) := 2*(q+q)
abbrev scratch (p : Profile) (q k : ℕ) := need p (cap q) (addressWidth p) k

def emit [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
    (w q k : ℕ) : Routed.Ops p (width p w q (scratch p q k)) :=
  program cx w (cap q) (2*q) k

section General
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (w q k : ℕ) (le : d ≤ 2*q) (h : Tape p) (T : Table p)

theorem run (v : State (Label p w d)) (hv : SparseDB.Within (Physical.cost p w d) (cap q) v) :
    let E := frame cx w q (scratch p q k) le
    gate h T (block (emit cx w q k)) (E.pack v) = E.pack (Read.meaning h w d v) := by
  intro E
  let L := enlarged cx w q (scratch p q k) le
  have hv' : SparseDB.Within (Physical.cost p w d) (cap q+2) v := fun i hi => hv i (by omega)
  refine Routed.pack_eq L ((Read.support h w d).go (cap q) v hv) ?_ ?_
  · rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    exact E.norm hv
  intro x hx
  exact run_at cx w (cap q) (2*q) k h T x hx v (L.pack v) (L.at_label hv')

theorem atom :
    Routed.Atom (frame cx w q (scratch p q k) le) h T
      (fun x => Physical.cost p w d x ≤ cap q) (fun x => Physical.cost p w d x ≤ cap q+1)
      (Read.meaning h w d) (emit cx w q k) := by
  intro x hx
  let v : State (Label p w d) := EuclideanSpace.single x 1
  have hv : SparseDB.Within (Physical.cost p w d) (cap q) v := by
    intro y hy
    have ne : y ≠ x := fun e => by subst y; omega
    simp [v,ne]
  exact ⟨run cx w q k le h T v hv, fun i hi => Nat.le_of_not_gt fun bad =>
    hi ((Read.support h w d).go (cap q) v hv i bad)⟩

end General

section Direct
local instance (priority := 2200) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (w q k : ℕ) (le : d ≤ 2*q) (h : Tape p) (T : Table p)

theorem direct :
    Routed.Atom (frame (BitRecord.Select.direct p) w q (scratch p q k) le) h T
      (fun x => Physical.cost p w d x ≤ cap q) (fun x => Physical.cost p w d x ≤ cap q+1)
      (Read.meaning h w d) (emit (BitRecord.Select.direct p) w q k) :=
  atom (BitRecord.Select.direct p) w q k le h T

end Direct
end
end Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed
