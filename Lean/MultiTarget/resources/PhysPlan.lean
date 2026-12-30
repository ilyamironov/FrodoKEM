import PhysFlat

/-! Match an emitted plan, including its actual history height and probe budget. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w a k : ℕ}
open Source PrivateCoins Assembly
open RewindAmplify QuantumChallengeCell QuantumSparseStorage.SlotGates
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {J H : Type} (msg : H → J → Field p) {q d : ℕ}

abbrev PlanTree (p : Profile) (w : ℕ) {J H : Type} (msg : H → J → Field p) :=
  Branch.Tree (Cells p w) J (Field p) (Wires p w ⊕ Option (Derive p)) H msg

theorem parts_of_sequence (cx : Address (Derive p) a) (k : ℕ)
    (h : Tape p) (T : Table p) (m : J → Field p)
    (i : Fin (w+1)) (xs : List (Translate.Command w))
    (r : ℕ) (t : PlanTree p w msg) (hr : r = 0) (ht : t = straight msg T i xs)
    (fit : t.Fits r q d) (unit : ‖init p w‖ = 1) :
    ∃ e : Layout (cost p w r) (2*q) (Register p (size p w a q k + 1)),
      BasisParts e h T m (Branch.compile t fit (init p w) unit).plan
        (parse _ (Assembler.emit (listing p a q k xs i))) := by
  subst r t
  exact ⟨_,straight_parts msg cx k h T m i xs fit unit⟩
end
end Frodo.Security.SeedOnly.UniformGate.Physical
