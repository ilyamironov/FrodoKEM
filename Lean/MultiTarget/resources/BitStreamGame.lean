import BitStreamPoint

/-! Both modes of the security proof, using the binary description
machine for every packet. The original failure premise is unchanged. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Streamed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit BitBudget
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Figure5LimitedEncoding (bits)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}

open GHS25.Selector.Shift (Law)
variable {users caps work wires : ℕ → ℕ}
variable (s : Sizes users caps) (a : Source.Family p users work)
    (b : Target p users caps wires) {X : Type} [Fintype X]
    (μ : Law X) (base : X → Ietf.Primitives) [LinearOrder (Derive p)]

section
variable (n : ℕ) [NeZero (users n)] [NeZero (caps n)]
def win (x : X) (mode : Public.Mode) (bit : Bool) :=
  let q := unaryValue a.boundGen n
  let l := Nat.clog 2 (Meter.draws mode)
  let k := pass (unaryValue b.clockGen n)
  let test := b.code (q+q) n (ofBase p (base x))
  Hybrid.win (Public.branch (plainKeys p (base x) (users n) (caps n))
    (plainEnc p (base x)) (drawTest (binaryGuess test k l) mode) bit)

def advantage (mode : Public.Mode) :=
  |μ.avg fun x => win a b base n x mode true - win a b base n x mode false|

theorem win_eq (ok : Corresponds a base n b) (x : X) (mode : Public.Mode)
    (l : ℕ) (h : Meter.draws mode = 2^l) (bit : Bool) :
    win a b base n x mode bit = Source.Adaptive.branch a n (base x) (caps n) mode bit := by
  unfold win
  rw [h, Nat.clog_pow 2 _ (by decide)]
  dsimp only
  rw [unaryValue_eq,unaryValue_eq,binaryTest_eq _ _ l mode h]
  rw [Source.Adaptive.branch_eq]
  exact (short_eq _ _ (b.calls (probes a n) n (ofBase p (base x))) (base x) mode bit).trans
    (Shared.branch_eq _ _ _ _ _ _ _ (Assembly.assembled _ _ _ _ _ _ _ (ok x).parts) mode bit)

theorem joint_eq (ok : Corresponds a base n b) (mode : Public.Mode)
    (l : ℕ) (h : Meter.draws mode = 2^l) :
    advantage a b μ base n mode = Source.Adaptive.advantage a n (caps n) μ base mode := by
  simp only [advantage,Source.Adaptive.advantage,fun x => win_eq a b base n ok x mode l h]

end

variable [∀ n, NeZero (users n)] [∀ n, NeZero (caps n)] [∀ n, Fintype (Setup p (users n))]

/-- Pointwise security and resource bounds with the schedule explicit. -/
theorem scheduleCCA (ok : ∀ n, Corresponds a base n b)
    (large : 4 ≤ Fintype.card (Seed p)) (δ : ℕ → ℝ)
    (fail : ∀ n, publicJointFail μ base (fun _ => a.strategy n) (caps n)
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (fun _ => a.fit n) ≤ δ n) :
    ∀ n,
      let q := unaryValue a.boundGen n
      let t := q + q
      let L := 2^logWindow t
      publicJointAdv μ base (fun _ => a.fromMachine n) (caps n) ≤
        publicLoss μ p base (users n) (caps n) q q L
          (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) (δ n)
          (advantage a b μ base n) ∧
      ∀ (l : ℕ → ℕ) (A : Oracle p) z (j : Fin (2^l n)) (_seed : Coins p (b.bound n (l n))),
        setupTime s a n + b.runTime t n (l n) j A z ≤ time s a b l n ∧
        setupSpace s a n + b.allocated n t (l n) ≤ space s a b l n := by
  intro n q t L
  refine ⟨?_,?_⟩
  · unfold publicLoss Transport.price
    rw [joint_eq a b μ base n (ok n) .once 0 rfl,
        joint_eq a b μ base n (ok n) (.amplified _ _) (logWindow t) rfl]
    exact Source.Adaptive.compiledCCA a n (caps n) μ base large (δ n) (fail n)
  · intro l A z j seed
    have ht : t = probes a n := by unfold t q probes; rw [unaryValue_eq]
    rw [ht]
    have lim := b.limits n (probes a n) (l n) A z j seed
    exact ⟨Nat.add_le_add_left lim.1 _,Nat.add_le_add_left lim.2 _⟩


theorem familyCCA (ok : ∀ n, Corresponds a base n b)
    (large : 4 ≤ Fintype.card (Seed p)) (δ : ℕ → ℝ)
    (fail : ∀ n, publicJointFail μ base (fun _ => a.strategy n) (caps n)
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (fun _ => a.fit n) ≤ δ n) :
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (time s a b (fun _ => 0)) ∧ Poly (space s a b (fun _ => 0))) ∧
    (Poly (time s a b (amplify a)) ∧ Poly (space s a b (amplify a))) ∧
    ∀ n,
      let q := unaryValue a.boundGen n
      let t := q + q
      let L := 2^logWindow t
      publicJointAdv μ base (fun _ => a.fromMachine n) (caps n) ≤
        publicLoss μ p base (users n) (caps n) q q L
          (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) (δ n)
          (advantage a b μ base n) ∧
      (∀ T pk, Source.Priced T (a.operations n) ((a.fromMachine n T).play pk)) ∧
      ∀ (l : ℕ → ℕ) (A : Oracle p) z (j : Fin (2^l n)) (_seed : Coins p (b.bound n (l n))),
        setupTime s a n + b.runTime t n (l n) j A z ≤ time s a b l n ∧
        setupSpace s a n + b.allocated n t (l n) ≤ space s a b l n := by
  refine ⟨a.preservation s.polynomial.1, bounds s a b _ (Poly.const 1),
    bounds s a b _ (window_poly (probes_poly a)), ?_⟩
  intro n
  have result := scheduleCCA s a b μ base ok large δ fail n
  exact ⟨result.1, generatedSource a n, result.2⟩


/-- Concrete instantiation for every adaptive input family in the
five-reader construction. Its fixed-profile constants include the bank. -/
theorem legacyCCA
    (large : 4 ≤ Fintype.card (Seed p)) (δ : ℕ → ℝ)
    (fail : ∀ n, publicJointFail μ base (fun _ => a.strategy n) (caps n)
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (fun _ => a.fit n) ≤ δ n) :
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (time s a (legacy s a) (fun _ => 0)) ∧ Poly (space s a (legacy s a) (fun _ => 0))) ∧
    (Poly (time s a (legacy s a) (amplify a)) ∧ Poly (space s a (legacy s a) (amplify a))) ∧
    ∀ n,
      let q := unaryValue a.boundGen n
      let t := q + q
      let L := 2^logWindow t
      publicJointAdv μ base (fun _ => a.fromMachine n) (caps n) ≤
        publicLoss μ p base (users n) (caps n) q q L
          (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) (δ n)
          (advantage a (legacy s a) μ base n) ∧
      (∀ T pk, Source.Priced T (a.operations n) ((a.fromMachine n T).play pk)) ∧
      ∀ (l : ℕ → ℕ) (A : Oracle p) z (j : Fin (2^l n)) (_seed : Coins p ((legacy s a).bound n (l n))),
        setupTime s a n + (legacy s a).runTime t n (l n) j A z ≤ time s a (legacy s a) l n ∧
        setupSpace s a n + (legacy s a).allocated n t (l n) ≤ space s a (legacy s a) l n :=
  familyCCA s a _ μ base (preservation s a base (fun _ => 0) (Poly.const 1)).1 large δ fail

/-- No asymptotic witness in this conclusion. The meter exposes all
six control sizes and runtime bounds, including the exhaustive printer. -/
theorem legacy_bound
    (large : 4 ≤ Fintype.card (Seed p)) (δ : ℕ → ℝ)
    (fail : ∀ n, publicJointFail μ base (fun _ => a.strategy n) (caps n)
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (fun _ => a.fit n) ≤ δ n) :
    ∀ n,
      let q := unaryValue a.boundGen n
      let t := q + q
      let L := 2^logWindow t
      publicJointAdv μ base (fun _ => a.fromMachine n) (caps n) ≤
        publicLoss μ p base (users n) (caps n) q q L
          (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) (δ n)
          (advantage a (legacy s a) μ base n) ∧
      ∀ l, BitContract.Allowed (probes a n) l →
        ∀ A z (j : Fin (2^l)) (_ : Coins p ((legacy s a).bound n l)),
        let cap := budget (BitContract.size (caps:=caps) a n) (meter s a (legacy s a) n)
        setupTime s a n + (legacy s a).runTime t n l j A z ≤ cap.time ∧
        setupSpace s a n + (legacy s a).allocated n t l ≤ cap.space := by
  intro n q t L
  refine ⟨((legacyCCA s a μ base large δ fail).2.2.2 n).1,?_⟩
  have ht : t = probes a n := by unfold t q probes; rw [unaryValue_eq]
  rw [ht]
  exact fun l => pointwise s a _ n l

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Streamed
