import MatHeaderBoot

/-! Identify the emitted gates with the reference first operation,
all padded probes, and either the selected work bit or rejection. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source PrivateCoins Assembly
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a n k w u c : ℕ}

open RewindAmplify QuantumChallengeCell QuantumSparseStorage.SlotGates
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
def outcome (p : Profile) (i : Option (Fin (w+1))) : Finset (Cells p w) :=
  match i with
  | none => (∅ : Finset (Wires p w)) ×ˢ Finset.univ
  | some j => (Finset.univ.filter fun z : Wires p w => z.2.2.2 j) ×ˢ Finset.univ

variable {J H : Type} (msg : H → J → Field p) {q d : ℕ}

def transcript (T : Table p) (xs : List (Cmd p w)) (i : Option (Fin (w+1))) :
    PlanTree p w msg :=
  sequence (outcome p i) (xs.map (fun x => Ports.work (meaning T x)))

theorem parts (cx : Address (Derive p) a)
    (h : Tape p) (T : Table p) (m : J → Field p)
    (xs : List (Cmd p w)) (i : Option (Fin (w+1)))
    (fit : (transcript msg T xs i).Fits 0 q d) (unit : ‖init p w‖ = 1) :
    BasisParts (flat w cx (2*q) (spare p) (Classical.arbitrary (Field p))) h T m
      (Branch.compile (transcript msg T xs i) fit (init p w) unit).plan
      (parse _ (Assembler.emit (listing p a q xs i))) := by
  rw [Assembler.parse_emit]
  unfold transcript at *
  obtain ⟨first,probes,last⟩ := sequence_plan _ _ fit (init p w) unit
  constructor
  · rewrite [first]
    unfold init
    erw [work_all]
    have hs := start cx q (Classical.arbitrary (Field p)) h T xs
    rw [Suffix.prep (total T xs)] at hs
    exact hs
  · rewrite [probes]
    exact PhysColumns.padding _ h T m (Fin.last (size p w a q (spare p)))
      (fun x _ => idle_signal cx q (spare p) _ x) msg d q
  · rewrite [last]
    cases i with
    | some j => exact decision_correct w cx (2*q) (spare p) (Classical.arbitrary (Field p)) h T j
    | none =>
      refine PhysColumns.literal _ h T (Fin.last (size p w a q (spare p))) ?_
      intro x _
      erw [idle_signal (w:=w) cx q (spare p) (Classical.arbitrary (Field p)) x]
      simp [outcome]
      exact Finset.notMem_empty (α:=Base p w) x

theorem parts_from_transcript (cx : Address (Derive p) a)
    (h : Tape p) (T : Table p) (m : J → Field p)
    (y : Stream p w)
    (r : ℕ) (t : PlanTree p w msg) (hr : r = 0) (ht : t = transcript msg T y.1 y.2)
    (fit : t.Fits r q d) (unit : ‖init p w‖ = 1) :
    ∃ e : Layout (cost p w r) (2*q) (Register p (size p w a q (spare p) + 1)),
      BasisParts e h T m (Branch.compile t fit (init p w) unit).plan
        (parse _ (Assembler.emit (listing p a q y.1 y.2))) := by
  subst r t
  exact ⟨_,parts msg cx h T m y.1 y.2 fit unit⟩

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
