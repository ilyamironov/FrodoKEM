import WidePortSparse
import RoutePackedHold

namespace Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Held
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
open MatrixOracle BitSparse BitSparse.Packed
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (w q k : ℕ) (le : d ≤ 2*q) (c : Coins p b) (T : Table p)

abbrev span (p : Profile) (w q k : ℕ) := BitSparse.width p w q (reserveSize p w q k)+1
abbrev Adapter (p : Profile) (w q k : ℕ) :=
  List (Local (Header p) (Wide.span p (span p w q k)+1))

/-- A circuit of local gates, independent of the private tape and the row oracle. -/
def perform {n : ℕ} : List (Local (Header p) n) → Unitary (Register p n)
  | [] => LinearIsometryEquiv.refl ℂ _
  | g::gs => g.run.trans (perform gs)

variable (A : Adapter p w q k)

/-- All that remains of the conversion obligation is a local change of
binary layout on live labels. The private address is unchanged. -/
def Fits : Prop :=
  ∀ x : Label p w d, Physical.cost p w d x ≤ cap q+2 →
    ∀ t, perform A t (Wide.store (Hold.atFrame (H:=2*q) (cap q) cx (spare p w k) x)) =
      t ((layout cx w q k le).label x)

def middle (p : Profile) (w q k : ℕ) : List (Op p (span p w q k)) :=
  core p w (cap q) (addressWidth p) (2*q) (spare p w k)

def ask : Shared.Circuit p (Full.Target p (span p w q k)) :=
  .seq (.fixed (perform A)) (.seq (Full.compile c (middle p w q k)) (.fixed (perform A).symm))

theorem query (ok : Fits cx w q k le A) (x : Label p w d)
    (hx : Physical.cost p w d x ≤ cap q+1)
    (v : State (Label p w d)) (t : State (Full.Target p (span p w q k)))
    (ht : ∀ y, Physical.cost p w d y ≤ cap q+2 → t ((layout cx w q k le).label y) = v y) :
    (ask w q k c A).run T t ((layout cx w q k le).label x) =
      Read.meaning (PrivateCoins.eval c) w d v x := by
  let s : State (Register p (span p w q k)) :=
    WithLp.toLp 2 fun i => perform A t (Wide.store i)
  let x' := Hold.atFrame (H:=2*q) (cap q) cx (spare p w k) x
  let V := (Full.compile c (middle p w q k)).run T
  have off := ok x (hx.trans (Nat.le_succ _)) ((perform A).symm (V (perform A t)))
  rw [LinearIsometryEquiv.apply_symm_apply] at off
  refine off.symm.trans ?_
  refine (Full.along c T (middle p w q k) s (perform A t) (fun _ => rfl) x').trans ?_
  exact Hold.at_frame (PrivateCoins.eval c) T (cap q) cx (spare p w k) x hx v s
    (fun y hy => (ok y hy t).trans (ht y hy))

def plan (s : Step p w d) : Shared.Circuit p (Full.Target p (span p w q k)) :=
  let C := Full.compile c (commands q (room p w q k) le s.commands)
  if s.query then .seq C (ask w q k c A) else C

theorem scalar (ok : Fits cx w q k le A) (s : Step p w d)
    (x : Label p w d) (hx : Physical.cost p w d x ≤ cap q + 1)
    (y : Label p w d) (hy : Physical.cost p w d y ≤ cap q + 1) :
    let E := layout cx w q k le
    (plan w q k le c A s).run T (E.pack (EuclideanSpace.single x 1)) (E.label y) =
      meaning w (PrivateCoins.eval c) T s (EuclideanSpace.single x 1) y := by
  intro E
  let L := enlarged cx w q (reserveSize p w q k) le
  let v := Placement.total T (emptyEntry p w) s.commands (EuclideanSpace.single x 1)
  obtain ⟨a,b⟩ := BitSparse.atom q (room p w q k) le cx (PrivateCoins.eval c) T s.commands (cap q+1) x hx
  have hv : SparseDB.Within (Physical.cost p w d) (cap q+2) v := by
    intro i hi
    by_contra ne
    exact (Nat.not_le_of_gt hi) ((b i ne).trans (by omega))
  let C := Full.compile c (commands q (room p w q k) le s.commands)
  let t := C.run T (E.pack (EuclideanSpace.single x 1))
  have ht (j : Label p w d) (hj : Physical.cost p w d j ≤ cap q+2) : t (E.label j) = v j := by
    let F := frame cx w q (reserveSize p w q k) le
    have eq := Full.along c T (commands q (room p w q k) le s.commands)
      (F.pack (EuclideanSpace.single x 1)) (E.pack (EuclideanSpace.single x 1))
      (Extend.lift_at Wide.injective F _) (F.label j)
    erw [a] at eq
    exact eq.trans (L.at_label hv j hj)
  unfold plan meaning
  cases s.query
  · exact ht y (hy.trans (Nat.le_succ _))
  · exact query cx w q k le c T A ok y hy v t ht

theorem adjoint (ok : Fits cx w q k le A) (s : Step p w d)
    (x : Label p w d) (hx : Physical.cost p w d x ≤ cap q + 1)
    (y : Label p w d) (hy : Physical.cost p w d y ≤ cap q + 1) :
    let E := layout cx w q k le
    (plan w q k le c A s).inverse.run T (E.pack (EuclideanSpace.single x 1)) (E.label y) =
      (meaning w (PrivateCoins.eval c) T s).symm (EuclideanSpace.single x 1) y := by
  intro E
  have eq := scalar cx w q k le c T A ok s y hy x hx
  change (plan w q k le c A s).run T (E.pack (EuclideanSpace.single y 1)) (E.label x) = _ at eq
  rw [E.single] at eq
  change ((plan w q k le c A s).run T).symm _ _ = _
  rw [E.single,inverse_entry,inverse_entry,eq]

end
end Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Held
