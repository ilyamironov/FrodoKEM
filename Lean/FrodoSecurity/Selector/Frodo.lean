import Selector.Analysis
import Selector.Decode

/-!
# Public selection for Frodo with the modular scalar decoder

The side conditions on a certificate are one-dimensional inequalities for
the coefficient and shift distributions. No premise gives the conditional
or expected decryption failure bound. The LWE tests both use one column
and operate on a random target selected by the test itself.
-/

open Frodo.Algebraic
noncomputable section
namespace GHS25.Selector.Shift.Frodo

variable {D B n L : ℕ} {I : Type} [Fintype I]

/-- Inputs for the chosen tilt and moment calculation at each active
frequency. Only the lift on the support has to be odd. -/
structure Certificate (χ : Law (Residue D)) (u : ℝ) (B L : ℕ) where
  width : B < D
  symm : ∀ a, χ.mass (-a) = χ.mass a
  v : Residue D → ℤ
  lift : ∀ a, (v a : Residue D) = a
  odd : ∀ a, χ.mass a ≠ 0 → v (-a) = -v a
  grid : 0 < L
  z : ℝ
  tilt : 1 < z
  active : Finset (Fin L)
  shifts : Fin L → Law (Residue D)
  α : ℕ
  U : Fin L → ℝ
  norm : Fin L → ℝ
  positive : ∀ j ∈ active, 0 < (shifts j).mass 0
  order : 1 ≤ α
  Upos : ∀ j ∈ active, 0 < U j
  npos : ∀ j ∈ active, 0 ≤ norm j
  root : ∀ j ∈ active, u ≤ U j ^ α
  moment : ∀ j ∈ active, let ρ := conv χ.mass (shifts j).mass
                         let m := Envelope.mark χ.mass v z (Envelope.root L) j
                         (∑ a, ρ a * (χ.mass a * m a / ρ a) ^ α) ≤ norm j ^ α

variable {χ : Law (Residue D)} {u : ℝ}

/-- Construct the abstract estimate by proving its full pointwise
envelope from decryption and the finite Fourier identity. -/
def Certificate.estimate (F : Certificate χ u B L) (n : ℕ) :
    Estimate (Fin L) χ u (cellRate (n := n) χ (decode D B)) where
  active := F.active
  coeff := Envelope.coeff χ.mass F.v F.z (Envelope.root L) (threshold D B)
  mark := Envelope.mark χ.mass F.v F.z (Envelope.root L)
  shifts := F.shifts
  α := F.α
  U := F.U
  norm := F.norm
  positive := F.positive
  order := F.order
  cpos := Envelope.coeff_nonneg χ.mass F.v F.tilt (Envelope.root L) (threshold D B)
  mpos := Envelope.mark_nonneg χ.mass F.v F.z (Envelope.root L)
  env x := Envelope.pointwise χ.nonneg F.symm F.odd
    (Envelope.root_pow F.grid) F.grid F.tilt x (cellRate_le F.width χ F.v F.lift x)
  Upos := F.Upos
  npos := F.npos
  root := F.root
  moment := F.moment

/-- An arbitrary public selector, with abstention. Auxiliary simulation
randomness is integrated into the conditional selection probabilities. -/
structure Rule (I : Type) [Fintype I] (D n : ℕ) where
  choose : (I → Design (Residue D) n) → (I × Fin 8 → Fin n → Residue D) → I → ℝ
  nonneg : ∀ A Y i, 0 ≤ choose A Y i
  total : ∀ A Y, ∑ i, choose A Y i ≤ 1

def Rule.experiment (Q : Rule I D n) (χ : Law (Residue D)) :
    Experiment I (Fin 8) (Design (Residue D) n) (Tape (Residue D) n) (Fin n → Residue D) where
  χ := χ.iid (Fin (n+n))
  φ := response
  choose := Q.choose
  choose_nonneg := Q.nonneg
  choose_total := Q.total

/-- p(t,i), for use with the generic CCA and planting theorems. -/
def p (χ : Law (Residue D)) (B : ℕ) (t : Tapes I (Residue D) (n+n)) (i : I) : ℝ :=
  keyRate χ (decode D B) (fun c => t (i,c))

omit [Fintype I] in
theorem p_row (χ : Law (Residue D)) (B : ℕ) (t : Tapes I (Residue D) (n+n)) (i : I) :
    p χ B t i ≤ 8 * ∑ c : Fin 8, cellRate χ (decode D B) (t (i,c)) :=
  row_union χ (decode D B) (fun c => t (i,c))

omit [Fintype I] in
theorem p_eq_real (hBD : B ≤ D) (χ : Law (Residue D)) (A : Mat D n n)
    (m : Block (ZMod (2^B))) (t : Tapes I (Residue D) (n+n)) (i : I) :
    p χ B t i = realRate χ (encode D B) (decode D B) A (fun c => t (i,c)) m :=
  (frodo_rate hBD χ A _ m).symm

variable [Nonempty I] [DecidableEq I] {e : ℝ}
  (Q : Rule I D n) (F : Certificate χ (Fintype.card I) B L)

theorem Rule.tests
    (plain : (Q.experiment χ).gap (Q.experiment χ).test ≤ e)
    (shifted : ∀ j ∈ F.active,
      (Q.experiment χ).gap ((Q.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    Tests (Q.experiment χ) (F.estimate n) e where
  law := rfl
  additive := response_add
  plain := plain
  shifted := shifted

/-- Full fresh-tape selector bound for Frodo. The only distinguishing
premises concern two families of tests on the same original LWE law. -/
theorem selected_rate
    (plain : (Q.experiment χ).gap (Q.experiment χ).test ≤ e)
    (shifted : ∀ j ∈ F.active,
      (Q.experiment χ).gap ((Q.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    (Q.experiment χ).risk (p χ B) ≤
      (1 + 2 * Fintype.card I * e) * (F.estimate n).delta :=
  fresh (Q.tests F plain shifted) (p χ B) (p_row χ B)

/-- The same result priced in the conventional one-column LWE game.
The random sample for each test is (A, PKE.colFrom A s e) versus (A,y),
with s and e independently drawn from the original coefficient law. -/
theorem selected_rate_lwe
    (plain : columnGap χ (Q.experiment χ).test ≤ e)
    (shifted : ∀ j ∈ F.active,
      columnGap χ ((Q.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    (Q.experiment χ).risk (p χ B) ≤
      (1 + 2 * Fintype.card I * e) * (F.estimate n).delta := by
  apply selected_rate Q F
  · rw [gap_eq_columnGap (Q.experiment χ) χ F.symm rfl rfl]
    exact plain
  · intro j hj
    rw [gap_eq_columnGap (Q.experiment χ) χ F.symm rfl rfl]
    exact shifted j hj

end GHS25.Selector.Shift.Frodo
