import MatBoundaryPlan
import MatBoundaryLayout
import PhysLayoutCost
import MatMux

/-! The same register count suffices for every completion of the oracle
tapes. Each completion has its own reference plan and height. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}
open Source PrivateCoins Assembly RewindAmplify QuantumChallengeCell
open SparseDB QuantumSparseStorage.SlotGates Physical QuantumDecapInstrument.Sequence
variable [LinearOrder (Derive p)] {q : ℕ}
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

abbrev width (p : Profile) (w q : ℕ) :=
  Translate.width p w + extra p w (addressWidth p) (2*(q+q)) (2*q) 0

abbrev Data (p : Profile) (w q : ℕ) := Register p (width p w q + 1)

def encoding {r : ℕ} (p : Profile) [LinearOrder (Derive p)] (w q : ℕ) (hr : r ≤ 2*q) :
    Layout (cost p w r) (2*(q+q)) (Data p w q) :=
  Physical.layout (canonical p) _ _ 0 (Vector.replicate p.secBytes (0 : UInt8))
    (.inr (Vector.replicate p.secBytes (0 : UInt8))) hr

structure Target (p : Profile) (w q : ℕ) (K : Type) [Fintype K] where
  make : (Loader.Mem p → LocalPlan (Data p w q) (q+q)) → Script p K
  correct : ∀ {I J M : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}
    (h : Tape p) (T : Table p) (m : J → M) (l : Layout wt B (Data p w q))
    (P : Public.Plan I J M) (V : Loader.Mem p → LocalPlan (Data p w q) (q+q)),
    (∀ i, ((V (Loader.loaded h T)).cells i).test = LinearIsometryEquiv.refl ℂ _) →
    (V (Loader.loaded h T)).decide = LinearIsometryEquiv.refl ℂ _ →
    LocalParts l m P (initial p _) (V (Loader.loaded h T)) →
    ∃ L : Layout wt B K, BasisParts L h T m P (make V)

def bankTarget (p : Profile) (w q : ℕ) : Target p w q (Loader.Mem p × Data p w q) where
  make := Loader.script (initial p _)
  correct h T m l P V _ _ ok := ⟨_, Loader.script_ok h T m l P _ V ok⟩

variable (pk fb : Fin u → Field p) (enc : Field p → Field p → Seed p → Body p)
    (a : Wire.Machine p u c (Wires p w)) (ψ : State (Wires p w)) (unit : ‖ψ‖ = 1)
    (paired : Transport.Paired a) (cap : Bounded a Finset.univ q q q)
    (s : GHS5.Slot u c → Salt p) (aux : Shared.Coins p u c)
    (body : GHS5.Slot u c → Body p) (m : GHS5.Slot u c → Field p)
    (small : Transport.height a ≤ 2*q)

def blocks : LocalPlan (Data p w q) (q+q) :=
  let ctl := Transport.controller pk fb enc TwoMarks.pad a ψ unit paired cap s aux body
  project (encoding p w q small) (answerFlip p _) m ctl.plan
    (initial p _) (q+q) ctl.length

theorem blocks_ok :
    LocalParts (encoding p w q small) m
      (Transport.controller pk fb enc TwoMarks.pad a ψ unit paired cap s aux body).plan
      (initial p _) (blocks pk fb enc a ψ unit paired cap s aux body m small) :=
  project_ok _ _ _ _ _ _
    (Transport.controller pk fb enc TwoMarks.pad a ψ unit paired cap s aux body).length
    (layout_extra (canonical p) (2*(q+q)) (2*q) 0 (Vector.replicate p.secBytes (0 : UInt8))
      (.inr (Vector.replicate p.secBytes (0 : UInt8)) : Entry p w) small)
    (layout_clear (canonical p) (2*(q+q)) (2*q) 0 (Vector.replicate p.secBytes (0 : UInt8))
      (.inr (Vector.replicate p.secBytes (0 : UInt8)) : Entry p w) small)
    (controller_safe pk fb enc TwoMarks.pad a ψ unit paired cap s aux body)

theorem realizes {K : Type} [Fintype K] (b : Target p w q K) (h : Tape p) (T : Table p)
    (V : Loader.Mem p → LocalPlan (Data p w q) (q+q))
    (same : V (Loader.loaded h T) =
      blocks pk fb enc a ψ unit paired cap s aux body m small) :
    Columns pk fb enc TwoMarks.pad a ψ unit paired cap s aux body h T m
      (b.make V) := by
  apply b.correct h T m (encoding p w q small)
  · rw [same]; intro i; rfl
  · rw [same]; rfl
  · rw [same]
    exact blocks_ok pk fb enc a ψ unit paired cap s aux body m small
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
