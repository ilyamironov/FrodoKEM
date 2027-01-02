import MatFull
import MatPhysicalCost

/-! Both rewinding modes for the complete two-level circuit. All
lookups occur during initialization, outside the probe sequence. -/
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
open Wire Games QuantumSparseStorage.SlotGates
open GHS25.Selector.Shift (Law)

variable {users work : ℕ → ℕ} (f : Source.Family p users work)

theorem board_poly :
    Poly (fun n => board p (work n) (f.uniform.time n)) := by
  have t := f.uniform.polynomial
  have alloc := Physical.allocated_poly p f.width_poly (Poly.const (addressWidth p))
    ((Poly.const 2).mul (t.add t)) ((Poly.const 2).mul t) (Poly.const 0)
  have base := (Poly.const (slots p)).add alloc
  simpa only [board,Circuit.dim,Fetch.space,width,Physical.allocated,Nat.add_assoc]
    using (base.add (Poly.const 1)).add (base.add (Poly.const 3))

variable [LinearOrder (Derive p)] (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]

def execute (A : Oracle p) := Assembly.emit (full f n cap A) (probes f n)

theorem full_queries (A : Oracle p) (z : PublicData p (users n) cap) (h : PrivateCoins.Tape p) :
    (Port.fill A z.keys).gates = users n*p.n*rowPrice p ∧
    ((execute f n cap A z).program.lower h).queries = Circuit.expansionReads p ∧
    (execute f n cap A z).program.calls = Circuit.privateReads p := by
  unfold execute Assembly.emit
  rw [full_registered]
  let V := controllers f n cap z (registered A z.keys)
  exact ⟨(Port.fill_cost A z.keys).1,
    Circuit.listing_queries (w:=width p (work n) (f.uniform.time n)) (index p) V _ h,
    Circuit.listing_calls (w:=width p (work n) (f.uniform.time n)) (index p) V _⟩

variable {X : Type} [Fintype X] (μ : Law X) (base : X → Ietf.Primitives)

theorem full_advantage :
    shortJoint μ base (fun x => execute f n cap (ofBase p (base x))) (Circuit.privateReads p) =
    publicJointCPA μ base (fun _ => f.strategy n) cap
      (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (fun _ => f.fit n) :=
  shortJoint_eq μ base _ _ _ _ _ _ _
    (fun x z => (full_queries f n cap (ofBase p (base x)) z (fun _ => Vector.replicate _ 0)).2.2.le)
    (fun x => full_implements f n cap (base x))

theorem fullCCA [Fintype (Setup p (users n))] (large : 4 ≤ Fintype.card (Seed p)) (δ : ℝ)
    (fail : publicJointFail μ base (fun _ => f.strategy n) cap
      (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (fun _ => f.fit n) ≤ δ) :
    let L := 2^logWindow (probes f n)
    publicJointAdv μ base (fun _ => f.strategy n) cap ≤
      publicLoss μ p base (users n) cap (f.uniform.time n) (f.uniform.time n) L
        (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) δ
        (shortJoint μ base (fun x => execute f n cap (ofBase p (base x)))
          (Circuit.privateReads p)) := by
  intro L
  rw [full_advantage]
  exact publicCCA_joint μ base _ cap (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) _
    large L (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _))
    (window_valid (probes f n)) δ fail
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
