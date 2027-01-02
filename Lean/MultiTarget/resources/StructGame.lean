import StructScore
import StructClock
import UniformBridge

/-! Exact public probabilities for every adaptive source. This result
is for the clocked, typed semantics and has no gate synthesis premise. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open SparseDB GHS5 QuantumDecapInstrument.Sequence
open private Branch.inhabited_of_unit from ControlBranch
variable {u c : ℕ} {D M S R C Z : Type}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)] [Fintype C] [Nonempty S]
local notation "HistoryLabel" => Z ⊕ Option (D × M × S)
local instance (priority := 2000) : Fintype (QuantumChallengeCell.DB (D × M × S) R) :=
  letI : DecidableEq (D × M × S) := Classical.typeDecidableEq _
  inferInstance

variable (pk : Fin u → D) (fb : Fin u → M) (enc : D → M → R → C)
    (pad : M → Equiv.Perm M)
    (a : Code u c D M S R C M Z) (ψ : State Z) (unit : ‖ψ‖ = 1)
    (pair : Transport.Paired a) (cap : Bounded a Finset.univ q q q)
    (s : GHS5.Slot u c → S) (aux : Exchange.Coins (GHS5.Slot u c) D M S C)
    (body : GHS5.Slot u c → C)
    (m : GHS5.Slot u c → M)

def evaluate (q d : ℕ) (mode : Public.Mode) :=
  let V := Transport.context pk fb enc pad s aux body
  let t := Transport.realize V a []
  let m₀ := Classical.arbitrary M
  Control.Structural.score m (t.lower m₀) (Transport.height a) (q+q) d
    (Branch.put m₀ (QuantumChallengeCell.emptyInit ψ)) mode (.inr m₀)

theorem evaluate_eq (clock : Transport.Steps a d) (mode : Public.Mode) :
    evaluate pk fb enc pad a ψ s aux body m q d mode =
      Hybrid.win (Transport.readout pk fb enc pad a ψ unit pair cap s aux body m mode) := by
  let V := Transport.context pk fb enc pad s aux body
  let m₀ := Classical.arbitrary M
  let v : State (Z × QuantumChallengeCell.DB (D × M × S) R) := QuantumChallengeCell.emptyInit ψ
  have hv : ‖v‖ = 1 := empty_unit ψ unit
  let _ := Branch.inhabited_of_unit v hv
  exact score_eq m _ (Branch.Tree.lower_fits _ m₀ (Transport.fits V pair [] cap le_rfl))
    (clock.bound V m₀ []) _ ((Branch.put_norm m₀ v).trans hv) mode (.inr m₀)

end
end Frodo.Security.SeedOnly.UniformGate.Routed
