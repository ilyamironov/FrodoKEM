import PackedEvalRun

/-! Composition at the readout column. The residual block must prepare the
detector bundle from the actual controller bits, including any dynamic
oracle data. Its primitive bill is retained without any bound assumption. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k : ℕ}


open Hardware PrivateCoins Assembly MatrixOracle QuantumChallengeCell RewindAmplify Wire Routed
open Structural.Control StructPort.Route

variable {N t : ℕ} [NeZero u] (d : Public p u c) (e : Physical.Entry p w)
    (idx : Option ℕ) (n : ℕ) (ops : List (Opcode p))

theorem joined_cost (a : Placement d e idx n ops N) (h : ops.length ≤ t)
    (det : PackedDetector.layout p u c w N) (prep : List (Op p N)) (q : ℕ) :
    blockPhysical q ((gates d e idx n ops a ++ prep) ++ PackedDetector.gates det) ≤
      totalTime p w u c t + blockPhysical q prep + 6 * PackedDetector.nodes p u c w + 1 := by
  have ctrl := primitives d e idx n ops a h q
  have test := PackedDetector.primitives det q
  simp only [blockPhysical,List.map_append,List.sum_append] at ctrl test ⊢
  omega

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {users work : ℕ → ℕ} (a : Family p users work) (l : ℕ)
    [NeZero (users l)] (cap : ℕ) [NeZero cap]
    (z : Packet p (users l) cap) (h : Tape p) (T : Table p)
    (m : Slot (users l) cap → Field p)

local notation "E" => Physical.emptyEntry p (work l)
local notation "H" => (2*a.uniform.time l)
local notation "R" => Joint.programs a l cap z h T

theorem joined_column (base : Ietf.Primitives) (i : Option ℕ)
    (x : Physical.Label p (work l) (R).height)
    (ctrl : Placement (rows z) E i H (output a l z.1.keys) (N+1))
    (det : PackedDetector.layout p (users l) cap (work l) (N+1))
    (last : det.dst () = Fin.last N)
    (b r : Register p (N+1)) (prep : List (Op p (N+1)))
    (clean : ∀ j, b.2 (ctrl.tmp j) = false)
    (hist : b.2 ∘ ctrl.src = Physical.records E H x)
    (blank : ∀ j, b.2 (ctrl.dst j) = false)
    (load : Fetch.Pull h T prep (Hardware.add ctrl.dst b (bitsOut a l cap z h T i x)) r)
    (free : ∀ j, r.2 (det.tmp j) = false) (clear : r.2 (det.dst ()) = false)
    (supply : r.2 ∘ det.src =
      prepareDetector (R).height (Stage.context z h T) m (Classical.arbitrary _) x
        ((Hardware.add ctrl.dst b (bitsOut a l cap z h T i x)).2 ∘ ctrl.dst))
    (y : Register p (N+1))
    (hy : prepared (Assembly.gate h T
      (block ((gates (rows z) E i H (output a l z.1.keys) ctrl ++ prep) ++ PackedDetector.gates det))) b y ≠ 0) :
    y.2 (Fin.last N) = true ↔ Control.Structural.test m (R).tree (R).height i x := by
  have run : Fetch.Pull h T (gates (rows z) E i H (output a l z.1.keys) ctrl) b
      (Hardware.add ctrl.dst b (bitsOut a l cap z h T i x)) := by
    unfold bitsOut
    intro ψ
    have eq := (controller (rows z) E i H (output a l z.1.keys)).ok ctrl b clean ψ
    rw [hist] at eq
    rw [gates,block_eq]
    exact eq
  rw [Hardware.clear_read _ _ _ blank] at supply
  have eq := ((run.next load).next (PackedDetector.pull det h T r free)).start
  rw [eq] at hy
  let v := (PackedDetector.circuit p (users l) cap (work l)).eval (r.2 ∘ det.src)
  have yy : y = (r.1,Physical.HeaderGate.put r.2 (det.dst ()) v) := by
    by_contra ne
    unfold v at ne
    exact hy (by simp [Loader.vector,ne])
  rw [yy,← last]
  change Physical.HeaderGate.put _ _ _ _ = _ ↔ _
  rw [Physical.HeaderGate.put_here,clear,Bool.false_xor]
  unfold v
  rw [supply]
  exact readout_iff a l cap z h T m base i x

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
