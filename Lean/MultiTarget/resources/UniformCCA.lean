import UniformSpace
import UniformBridge
import UniformAdjoint

/-! Resource accounting for a uniform source and its instrumented oracle
presentation. The latter must implement its source columns. No hypothesis
states a cost of the assembled distinguisher or an equality of win rates. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 7500
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open GHS25.Selector.Shift (Law)
open UniformCircuit

variable {users caps work wires : ℕ → ℕ}
    (a : Source.Family p users work) (b : Schedule p users caps wires)

def probes (n : ℕ) := a.uniform.time n + a.uniform.time n

theorem probes_poly : Poly (probes a) := a.uniform.polynomial.add a.uniform.polynomial

/-- Uniform unary public sizes rule out hidden advice in the register or
game dimensions. -/
structure Sizes (u c : ℕ → ℕ) where
  users : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (u n) true)
  caps : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (c n) true)

theorem Sizes.polynomial (z : Sizes users caps) : Poly users ∧ Poly caps := by
  constructor
  · simpa using z.users.output_poly (fun _ => ())
  · simpa using z.caps.output_poly (fun _ => ())

theorem preservation (sizes : Sizes users caps) :
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (fun n => b.time n (probes a n) 0) ∧ Poly (fun n => b.space n (probes a n) 0)) ∧
    (Poly (fun n => b.time n (probes a n) (logWindow (probes a n))) ∧
     Poly (fun n => b.space n (probes a n) (logWindow (probes a n)))) :=
  ⟨a.preservation sizes.polynomial.1, b.both sizes.polynomial.1 sizes.polynomial.2 (probes_poly a)⟩

variable {X : Type} [Fintype X] (μ : Law X) (base : X → Ietf.Primitives)
  (n : ℕ) [NeZero (users n)] [NeZero (caps n)] [LinearOrder (Derive p)]
  [Fintype (Setup p (users n))]

def Corresponds : Prop :=
  ∀ x, Refines (b.build n) (base x) (a.strategy n)
    (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (a.fit n)

/-- Fixed shared-table interpreter, bounded binary private coins and
one readout schedule for the two challenge bits. -/
theorem uniformCCA (ok : Corresponds a b base n)
    (large : 4 ≤ Fintype.card (Seed p)) (δ : ℝ)
    (fail : publicJointFail μ base (fun _ => a.strategy n) (caps n)
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (fun _ => a.fit n) ≤ δ) :
    let q := a.uniform.time n
    let t := probes a n
    let L := 2^logWindow t
    let k := pass (b.uniform.time n)
    let test := b.code t n
    publicJointAdv μ base (fun _ => a.strategy n) (caps n) ≤
      publicLoss μ p base (users n) (caps n) q q L (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) δ
        (shortJoint μ base (fun _ => test) k) ∧
    (∀ l mode, Meter.draws mode = 2^l →
      drawTest (binaryGuess test k l) mode = sampleTest (shortGuess test k) mode) ∧
    ∀ l z (j : Fin (2^l)) (_seed : Coins p (b.bound n l)),
      b.elapsed n t l j z ≤ b.time n t l ∧ b.allocated n t l ≤ b.space n t l := by
  intro q t L k test
  refine ⟨?_,fun l mode h => binaryTest_eq _ _ _ mode h,fun l z j seed => b.limits n t l z j seed⟩
  exact publicCCA_short μ base (fun _ => test) k (fun _ => a.strategy n)
    q q q (fun _ => a.fit n) (fun _ => b.calls t n)
    (fun x => Assembly.assembled _ _ _ _ _ _ _ (ok x).parts) large L
    (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) (window_valid t) δ fail

end
end Frodo.Security.SeedOnly.UniformGate
