import StructElementary
import StructDepth
import UniformBridge

/-! Apply the routed tape theorem to the actual measured transport, including
the reply register that is reset after an adaptive decapsulation. -/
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
    (body : GHS5.Slot u c → C) (h : Tape p) (T : Table p)
    (m : GHS5.Slot u c → M) (b : Pieces p w)

def Lowered (q d : ℕ) : Prop :=
  let V := Transport.context pk fb enc pad s aux body
  let t := Transport.realize V a []
  let m₀ := Classical.arbitrary M
  ∃ (e : Layout (recordWeight (right (Y:=M) (weight (X:=D × M × S) (Z:=Z) (R:=R)))
       (HistoryLabel ⊕ M) (Transport.height a)) (2*(q+q)) (Register p (w+1))),
    Elementary e h T m (t.lower m₀) (Branch.put m₀ (QuantumChallengeCell.emptyInit ψ)) b (q+q) d (.inr m₀)

theorem columns (clock : Transport.Steps a d)
    (ok : Lowered pk fb enc pad a ψ s aux body h T m b q d) :
    Columns pk fb enc pad a ψ unit pair cap s aux body h T m (parse w (emit b d (q+q))) := by
  obtain ⟨e,good⟩ := ok
  let V := Transport.context pk fb enc pad s aux body
  let m₀ := Classical.arbitrary M
  let v : State (Z × QuantumChallengeCell.DB (D × M × S) R) := QuantumChallengeCell.emptyInit ψ
  have hv : ‖v‖ = 1 := empty_unit ψ unit
  let _ := Branch.inhabited_of_unit v hv
  have hp : SparseDB.Within (right weight) 0 (Branch.put m₀ v) := by
    rintro ⟨r,i⟩ hi
    change (if r = m₀ then v i else 0) = 0
    split
    · exact empty_within ψ i hi
    · rfl
  have all := Elementary.checks e h T m _ _ b good
    (lower_valid _ m₀ (realize_valid V pair [])) hp
  exact ⟨e, parts e h T m _ _ b ((Branch.put_norm m₀ v).trans hv)
    (Branch.Tree.lower_fits _ m₀ (Transport.fits V pair [] cap le_rfl))
    (clock.bound V m₀ []) all⟩
end
end Frodo.Security.SeedOnly.UniformGate.Routed
