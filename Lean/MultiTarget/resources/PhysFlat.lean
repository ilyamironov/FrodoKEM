import PhysDecision
import PhysStart
import PhysLinear
import PhysColumns

/-! A single assembled monitor for work gates and shared expansion calls. -/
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

abbrev size (p : Profile) (w a q k : ℕ) :=
  Translate.width p w + extra p w a (2*q) 0 k

def listing (p : Profile) (a q k : ℕ) (xs : List (Translate.Command w)) (i : Fin (w+1)) :
    Assembler.Listing p (size p w a q k) where
  boot := xs.map (Suffix.push p (extra p w a (2*q) 0 k+1))
  probes := List.replicate q ⟨[], [], [], Fin.last _⟩
  tail := decision p (extra p w a (2*q) 0 k) i
  signal := Fin.last _

variable {J H : Type} (msg : H → J → Field p) {q d : ℕ}
abbrev Cells (p : Profile) (w : ℕ) := Wires p w × DB (Derive p) (Seed p)
local notation "Tree" => Branch.Tree (Cells p w) J (Field p) (Wires p w ⊕ Option (Derive p)) H msg

theorem idle_signal (cx : Address (Derive p) a) (q k : ℕ) (m₀ : Field p)
    (x : Base p w) : ((flat w cx (2*q) k m₀).label x).2 (Fin.last (size p w a q k)) = false := by
  rw [flat_label]
  exact (Suffix.high _ _ (Fin.last _)).trans (aux_last ..)

def init (p : Profile) (w : ℕ) : State (Cells p w) :=
  emptyInit (EuclideanSpace.single (Source.blank p w false) 1)

def straight (T : Table p) (i : Fin (w+1)) (xs : List (Translate.Command w)) : Tree :=
  sequence ((Finset.univ.filter fun z : Wires p w => z.2.2.2 i) ×ˢ Finset.univ)
    (xs.map (fun x => Ports.work (Translate.meaning T x)))

theorem straight_parts (cx : Address (Derive p) a) (k : ℕ)
    (h : Tape p) (T : Table p) (m : J → Field p)
    (i : Fin (w+1)) (xs : List (Translate.Command w))
    (fit : (straight msg T i xs).Fits 0 q d) (unit : ‖init p w‖ = 1) :
    BasisParts (flat w cx (2*q) k (Classical.arbitrary (Field p))) h T m
      (Branch.compile (straight msg T i xs) fit (init p w) unit).plan
      (parse _ (Assembler.emit (listing p a q k xs i))) := by
  rw [Assembler.parse_emit]
  unfold straight at *
  obtain ⟨first,probes,last⟩ := sequence_plan _ _ fit (init p w) unit
  constructor
  · rewrite [first]
    unfold init
    erw [work_sequence]
    have hs := start_correct cx (2*q) k (Classical.arbitrary (Field p)) h T xs
    rw [Suffix.prep (Translate.eval T xs)] at hs
    exact hs
  · rewrite [probes]
    exact PhysColumns.padding _ h T m (Fin.last (size p w a q k))
      (fun x _ => idle_signal cx q k _ x) msg d q
  · rewrite [last]
    exact decision_correct w cx (2*q) k (Classical.arbitrary (Field p)) h T i
end
end Frodo.Security.SeedOnly.UniformGate.Physical
