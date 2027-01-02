import RoutePackedCost
import BitSparseBlocks
import BitSparseActions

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

open Physical.RoutedGate Control.Structural Simulation RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Figure5LimitedEncoding (bits)
variable {u c : ℕ}

/-! One sparse step consists of source commands and deferred observations,
optionally followed by a measured sparse query. The latter must also give
the correct live columns on a post pass, when the database may already
contain the spare occupied slot. -/
structure Step (p : Profile) (w d : ℕ) where
  commands : List (Action p w d)
  query : Bool

abbrev spare (p : Profile) (w k : ℕ) := entryWidth p w + 3 + k
abbrev reserveSize (p : Profile) (w q k : ℕ) := scratch p q (spare p w k)

def room (p : Profile) (w q k : ℕ) : HeaderGate.Scratch (entryWidth p w) (reserveSize p w q k) :=
  BitSparse.scratch (by unfold reserveSize scratch need spare; omega)

variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (w q k : ℕ) (le : d ≤ 2*q) (h : Tape p) (T : Table p)

def make (s : Step p w d) : Routed.Ops p (width p w q (reserveSize p w q k)) :=
  commands q (room p w q k) le s.commands ++
    if s.query then emit cx w q (spare p w k) else []

def meaning (s : Step p w d) : Unitary (Label p w d) :=
  let V := Placement.total T (emptyEntry p w) s.commands
  if s.query then V.trans (Read.meaning h w d) else V

theorem scalar (s : Step p w d) (x : Label p w d) (hx : Physical.cost p w d x ≤ cap q+1)
    (y : Label p w d) (hy : Physical.cost p w d y ≤ cap q+1) :
    let E := frame cx w q (reserveSize p w q k) le
    gate h T (block (make cx w q k le s)) (E.pack (EuclideanSpace.single x 1)) (E.label y) =
      meaning w h T s (EuclideanSpace.single x 1) y := by
  intro E
  let L := enlarged cx w q (reserveSize p w q k) le
  let v := Placement.total T (emptyEntry p w) s.commands (EuclideanSpace.single x 1)
  obtain ⟨a,b⟩ := BitSparse.atom q (room p w q k) le cx h T s.commands (cap q+1) x hx
  have hv : SparseDB.Within (Physical.cost p w d) (cap q+2) v := by
    intro i hi
    by_contra ne
    exact (Nat.not_le_of_gt hi) ((b i ne).trans (by omega))
  unfold make meaning
  erw [HeaderGate.concat_gate,LinearIsometryEquiv.trans_apply,a]
  cases e : s.query
  · exact L.at_label hv y (hy.trans (Nat.le_succ _))
  · exact run_at cx w (cap q) (2*q) (spare p w k) h T y hy v (L.pack v) (L.at_label hv)

def code (r : Routed.Joint.Run p u c w q)
    (s : Pass → ℕ → Step p w r.height)
    (test : Option ℕ → Routed.Ops p (width p w q (reserveSize p w q k))) :
    Code p w q (reserveSize p w q k) :=
  ⟨fun b j => make cx w q k r.fits (s b j),test⟩

theorem checks (r : Routed.Joint.Run p u c w q)
    (s : Pass → ℕ → Step p w r.height)
    (matchTick : ∀ b, Routed.Ready (q+q) b → ∀ j, j < 4*q →
      meaning w h T (s b j) = (tick r.tree r.height b j).eval (emptyEntry p w))
    (read : Option ℕ → Routed.Ops p (width p w q (reserveSize p w q k)))
    (m : GHS5.Slot u c → Field p)
    (detect : ∀ i : Option (Fin (q+q)), ∀ x, Physical.cost p w r.height x ≤ cap q →
      ∀ y, prepared (gate h T (block (read (i.map Fin.val))))
        ((frame cx w q (reserveSize p w q k) r.fits).label x) y ≠ 0 →
          (y.2 (Fin.last _) = true ↔ test m r.tree r.height (i.map Fin.val) x)) :
    LocalChecks cx r m h T (code cx w q k r s read) := by
  refine ⟨?_, detect⟩
  intro b rb j hj x hx y hy
  rw [← matchTick b rb j hj]
  exact scalar cx w q k r.fits h T (s b j) x (occupancy r.tree b j hx) y hy

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed
