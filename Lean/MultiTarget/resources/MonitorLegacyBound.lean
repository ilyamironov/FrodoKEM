import MonitorLegacyBoundPass
import MonitorLegacyBoundSize

/-! Bit bounds for the full adaptive monitor with the restricted printer.
The scale includes the six machines. The exhaustive address count is
displayed separately, including the forced lower bound on that scale. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide.Restricted
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 420
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
open BitContract (Allowed privateCount)
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
variable {U W C V : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  (m : Streamed.Target p U C V)

private theorem metered (i l M : ℕ) (hl : Allowed (probes a i) l)
    (h : radius a sz m i ≤ M) (hc : pass (m.clock i) ≤ M)
    (A : Oracle p) (v : PublicData p (U i) (C i)) (j : Fin (2^l))
    (seed : Coins p (m.bound i l)) :
    let u := (m.code (probes a i) i A v).program
    let hfee := queryWork (m.bound i l) (bits p)
    let cost := 732*M^3 + (2*j.val+1)*u.weighted hfee 1 0
    u.weighted 1 1 0 ≤ M ∧ hfee ≤ 89*M^5 ∧
    setupTime sz a i + m.runTime (probes a i) i l j A v ≤ cost ∧
    cost ≤ 910*M^7 ∧
    setupSpace sz a i + m.allocated i (probes a i) l ≤ 480*M^5 := by
  intro u hfee cost
  obtain ⟨start,localRate,hash,room⟩ := setup_bound a sz m i l M hl h hc
  have hp : 1 ≤ M := by unfold pass at hc; omega
  have hw : 2^l ≤ M :=
    (BitContract.window _ _ hl).trans ((show 2*(2*probes a i+1) ≤ BitContract.size (caps:=C) a i
      by unfold BitContract.size BitContract.scale; omega).trans (max_le_iff.mp h).1)
  have repeatLe : 2*j.val+1 ≤ 2*M := by have := j.isLt; omega
  let xs := m.decoded i A v
  have length : pass xs.length ≤ M := by
    have e : xs = m.words i (m.packet i A v) := (m.generated i A v).2
    rw [e]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 10 (m.fit i _)) 7).trans hc
  have parseEq : parse (V i) xs = m.build i A v := by
    unfold xs Streamed.Target.build
    rw [(m.generated i A v).1,(m.generated i A v).2]
    rfl
  have leaves : u.leaves ≤ M := by
    have t := pass_bound (V i) (probes a i) xs
    rw [parseEq] at t
    exact t.trans length
  have reads : u.weighted 1 1 0 ≤ M :=
    (Program.weighted_le u le_rfl le_rfl (Nat.zero_le _)).trans leaves
  refine ⟨reads,hash,?_,?_,(Nat.add_le_add_left (m.limits i (probes a i) l A v j seed).2 _).trans room⟩
  · have exec := physical_split (probes a i) (V i) (m.bound i l) j.val xs
    rw [parseEq] at exec
    let r := rate p (probes a i) (V i)
    let fixed := pass xs.length - u.weighted 1 1 0
    have fixedLe : fixed ≤ M := (Nat.sub_le _ _).trans length
    have localCost : (2*j.val+1)*(fixed*r) ≤ 116*M^3 :=
      (Nat.mul_le_mul repeatLe (Nat.mul_le_mul fixedLe localRate)).trans (le_of_eq (by ring))
    have extra : 2*j.val*r ≤ 116*M^3 := by
      have h23 := Nat.pow_le_pow_right hp (show 2 ≤ 3 by decide)
      exact (Nat.mul_le_mul (show 2*j.val ≤ 2*M by omega) localRate).trans
        ((le_of_eq (show 2*M*(58*M) = 116*M^2 by ring)).trans (Nat.mul_le_mul_left _ h23))
    change physical (V i) (probes a i) (m.bound i l) j.val xs ≤
      (2*j.val+1)*(u.weighted hfee 1 0 + fixed*r) + 2*j.val*r at exec
    rw [Nat.mul_add] at exec
    have work : setupTime sz a i +
        (m.spent i A v + l + seedBits (m.bound i l) (bits p) + r) ≤ 500*M^3 :=
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (m.spent_le i A v) _) _) _) _).trans start
    unfold cost Streamed.Target.runTime
    rw [← Nat.add_assoc (setupTime sz a i)]
    exact (Nat.add_le_add work exec).trans (by omega)
  · have hi : 1 ≤ 89*M^5 := by
      have : 1 ≤ M^5 := Nat.one_le_pow _ _ hp
      omega
    have hr : u.weighted hfee 1 0 ≤ M*(89*M^5) := by
      have sub {K : Type} [Fintype K] (z : Program p K) :
          z.weighted hfee 1 0 ≤ z.weighted 1 1 0 * (89*M^5) := by
        induction z with
        | block g => exact Nat.le_mul_of_pos_right _ hi
        | lookup => simpa only [Program.weighted,one_mul] using hash
        | seq x y hx hy =>
          rw [Program.weighted, Program.weighted, add_mul]
          exact Nat.add_le_add hx hy
        | inverse _ ih => exact ih
      exact (sub u).trans (Nat.mul_le_mul_right _ reads)
    have h37 := Nat.pow_le_pow_right hp (show 3 ≤ 7 by decide)
    exact (Nat.add_le_add (Nat.mul_le_mul_left 732 h37)
      (Nat.mul_le_mul repeatLe hr)).trans (le_of_eq (by ring))

theorem radius_poly : Poly (radius a sz m) := by
  have lengths : Poly (BitContract.size (caps:=C) a) :=
    BitContract.scale_poly (fun _ => p) Poly.size sz.polynomial.1 sz.polynomial.2
      a.width_poly (probes_poly a) (Poly.const _) (Poly.const _) (Poly.const _)
      (Poly.const _) (Poly.const _) (Poly.const _) (Poly.const _)
  apply (lengths.add (Meter.poly a sz m)).of_le
  intro i
  have g : Streamed.meter sz a m i ≤ Meter.total a sz m i := by
    unfold Meter.total Streamed.meter
    simp only [max_le_iff]
    repeat' constructor
    all_goals omega
  exact max_le (Nat.le_add_right _ _) (g.trans (Nat.le_add_left _ _))

variable [LinearOrder (Derive p)] [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

/-- The polynomial envelope charges all setup, actual public machines,
parsing, matrix rows, amplified execution, retained seed and scratch.
The first inequality prevents interpreting this as polynomial in only the
uncompiled input lengths when the profile varies. -/
theorem explicit_bounds (i l : ℕ) (hl : Allowed (probes a i) l)
    (A : Oracle p) (v : PublicData p (U i) (C i)) (j : Fin (2^l))
    (seed : Coins p ((binary a sz).bound i l)) :
    let b := binary a sz
    let M := radius a sz b i
    let D := privateCount p
    let S := 2^(8*p.seedSEBytes+1)
    let Q := queryWork (b.bound i l) (bits p)
    let cost := 732*M^3 + (2*j.val+1)*(2*D*Q + 2*S)
    2*D + 2*S ≤ M ∧ Q ≤ 89*M^5 ∧
    setupTime sz a i + b.runTime (probes a i) i l j A v ≤ cost ∧
    cost ≤ 910*M^7 ∧
    setupSpace sz a i + b.allocated i (probes a i) l ≤ 480*M^5 := by
  have h := metered a sz (binary a sz) i l _ hl le_rfl
    (pass_clock a sz (monitor a sz) i _ le_rfl) A v j seed
  dsimp only at h
  rw [weighted a sz i A v 1 1, weighted a sz i A v _ 1] at h
  simp only [Nat.mul_one] at h
  exact h

/-- A single polynomial in the explicit source scale covers both modes,
all packets and all executions of the binary transducer. The token
schedule producing the same instructions satisfies the original semantic
contract. The coefficient and exponent can depend on the family and profile. -/
theorem polynomial_bound {X : Type} (base : X → Ietf.Primitives) :
    let b := binary a sz
    (∀ i, MatrixOracle.Corresponds a (monitor a sz) base i) ∧
    (∀ i, Streamed.Corresponds a base i b) ∧
    ∃ c k : ℕ, ∀ i, let M := c * (BitContract.size (caps:=C) a i)^k
                    ∀ l, Allowed (probes a i) l →
                    ∀ A v (j : Fin (2^l)) (_ : Coins p (b.bound i l)),
                      setupTime sz a i + b.runTime (probes a i) i l j A v ≤ 910*M^7 ∧
                      setupSpace sz a i + b.allocated i (probes a i) l ≤ 480*M^5 := by
  intro b
  obtain ⟨c,k,h⟩ := radius_poly a sz b
  refine ⟨corresponds a sz base, binary_corresponds a sz base,c,k,?_⟩
  intro i M l hl A v j seed
  have large : i+1 ≤ BitContract.size (caps:=C) a i := by
    unfold BitContract.size BitContract.scale
    omega
  have inc : radius a sz b i ≤ M :=
    (h i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left large k))
  obtain ⟨_,_,time,price,space⟩ := explicit_bounds a sz i l hl A v j seed
  exact ⟨(time.trans price).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left inc _)),
    space.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left inc _))⟩

end
end Frodo.Security.SeedOnly.UniformGate.Wide.Restricted
