import ReaderBudget
import PulseRecorded
import RoutePrintFamily
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {u c : ℕ}

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable [NeZero u] (z : Packet p u c)

/-! The source workspace and clock have machine witnesses, but can be
irregular functions. Round up the *total* inner width, assigning every
extra wire to clean scratch. This gives a fixed finite width generator. -/

variable {W Q D : ℕ → ℕ}
theorem envelope (p : Profile) (hw : Poly W) (hq : Poly Q) (hd : Poly D) :
    ∃ K : ℕ → ℕ, Poly K ∧ (∀ i, D i ≤ K i) ∧
      Nonempty (Repeater (fun i => lastWire p (W i) (Q i) (K i))) ∧
      Nonempty (Repeater (fun i => rawWidth p (W i) (Q i) (K i))) := by
  have h : Poly (fun i => innerWidth p (W i) (Q i) (D i)) := by
    have e := Physical.allocated_poly p hw (Poly.const (QuantumSparseStorage.SlotGates.addressWidth p))
      (((Poly.const 2).mul (hq.add hq)).add (Poly.const (Fintype.card (Derive p))))
        ((Poly.const 2).mul hq) hd
    exact e.of_le fun _ => Nat.le_succ _
  obtain ⟨a,d,le⟩ := h
  let P := fun i : ℕ => a*(i+1)^d
  let K := fun i => D i + (P i - innerWidth p (W i) (Q i) (D i))
  have ra : Repeater P :=
    (Repeater.const a).mul ((Repeater.size.add (Repeater.const 1)).pow d)
  have eq (i) : innerWidth p (W i) (Q i) (K i) = P i := by
    calc
      _ = innerWidth p (W i) (Q i) (D i) + (P i - innerWidth p (W i) (Q i) (D i)) := by
        simp only [K,innerWidth,Physical.extra,add_assoc]
      _ = P i := Nat.add_sub_of_le (le i)
  refine ⟨K, (hd.add ra.polynomial).of_le (fun i => Nat.add_le_add_left (Nat.sub_le _ _) _),
    fun i => Nat.le_add_right _ _,?_⟩
  unfold lastWire rawWidth
  simp only [eq]
  have v := ((Repeater.const (MatrixOracle.slots p)).add ra).add (Repeater.const 1)
  exact ⟨⟨(v.add (Repeater.const 1)).add (v.add (Repeater.const 2))⟩,⟨v⟩⟩

variable {users work caps : ℕ → ℕ} (a : Source.Family p users work)
  (sz : Sizes users caps) (bits gates : ℕ)

def required (caps : ℕ → ℕ) (n : ℕ) := workspace p (work n) (users n) (caps n) (a.uniform.time n) bits
def limit (n : ℕ) := lengthBudget p (work n) (a.uniform.time n) gates
def ticks (caps : ℕ → ℕ) (n : ℕ) := rate p (work n) (users n) (caps n) (a.uniform.time n) (limit a gates n)

include sz in
theorem capacities :
    ∃ K : ℕ → ℕ, Poly K ∧ (∀ i, required (caps:=caps) a bits i ≤ K i) ∧
      Nonempty (Repeater (fun i => Stage.width a i (K i))) ∧
      Nonempty (Repeater (fun i => rawWidth p (work i) (a.uniform.time i) (K i))) := by
  obtain ⟨hu,hc⟩ := sz.polynomial
  exact envelope p a.width_poly a.uniform.polynomial
    (bounds p a.width_poly hu hc a.uniform.polynomial bits 0).1

include sz in
theorem ticks_poly : Poly (ticks (caps:=caps) a gates) :=
  (bounds p a.width_poly sz.polynomial.1 sz.polynomial.2 a.uniform.polynomial 0 gates).2

/-! Use the actual dimensions for the compiled width. Equal dimensions
now give identical placements even at different security parameters. -/
open UniformCircuit.Routine.Streaming (UnaryPlan)
/-- The evaluator treats the width as a number. Its equation gives the
exact arithmetic value without normalizing the cardinalities of the fixed
profile's finite function spaces during wire type checking. -/
private opaque computed (p : Profile) (bits w u c q : ℕ) :
    {k : ℕ // k = Focus.padding p bits w u c q} := ⟨_,rfl⟩

def memory (_sz : Sizes users caps) (bits : ℕ) (i : ℕ) :=
  (computed p bits (work i) (users i) (caps i) (a.uniform.time i)).val

theorem memory_eq (i : ℕ) : memory a sz bits i =
    Focus.padding p bits (work i) (users i) (caps i) (a.uniform.time i) :=
  (computed p bits (work i) (users i) (caps i) (a.uniform.time i)).property

theorem memory_poly : Poly (memory a sz bits) := by
  apply Poly.of_le ((bounds p a.width_poly sz.polynomial.1 sz.polynomial.2 a.uniform.polynomial bits 0).1.add
    (Focus.span_poly a sz bits))
  intro i
  rw [memory_eq]
  exact Nat.add_le_add_left (Nat.sub_le _ _) _

theorem spacious (i : ℕ) : required (caps:=caps) a bits i ≤ memory a sz bits i := by
  rw [memory_eq]
  exact Nat.le_add_right _ _

def signalPlan (sz : Sizes users caps) (bits : ℕ) :
    UnaryPlan (fun i => rawWidth p (work i) (a.uniform.time i) (memory a sz bits i)) := by
  simp only [rawWidth,memory_eq,Focus.exact_width]
  exact (UnaryPlan.const (MatrixOracle.slots p)).add
    ((Focus.spanPlan a sz bits).add (UnaryPlan.const 1))

def widthGen (sz : Sizes users caps) (bits : ℕ) :
    Uniform (fun _ (_ : Unit) => [])
      (fun n _ => List.replicate (Stage.width a n (memory a sz bits n)) true) := by
  apply UnaryPlan.uniform
  simp only [Stage.width,lastWire,widthLast,memory_eq,Focus.exact_width]
  let v := (UnaryPlan.const (MatrixOracle.slots p)).add (Focus.spanPlan a sz bits)
  exact ((v.add (UnaryPlan.const 1)).add (UnaryPlan.const 1)).add
    ((v.add (UnaryPlan.const 1)).add (UnaryPlan.const 2))

def signalGen (sz : Sizes users caps) (bits : ℕ) :
    Uniform (fun _ (_ : Unit) => [])
      (fun n _ => List.replicate (rawWidth p (work n) (a.uniform.time n) (memory a sz bits n)) true) :=
  (signalPlan a sz bits).uniform

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
