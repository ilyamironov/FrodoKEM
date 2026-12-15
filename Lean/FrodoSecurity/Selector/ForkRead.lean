import Selector.Search
import SecurityProofs.Quantum.FirstFailure

/-!
# Address-sensitive growth for the compressed quantum oracle

The projection below acts only on the address held in the visible workspace.
Its norm squared is the probability of each address. Compression acts on the
database and commutes with this projection. We retain the separate cardinals
of the failure sets by restricting the marked-database argument to a single
address at a time.
-/
namespace Frodo.Security.GHS5.Tree
open QuantumDecapInstrument QuantumExtract QuantumPuncture QuantumDecapInstrument.Sequence
open QuantumDecapInstrument.FirstFailure QuantumExtract.SelectedMarked Sequence.Growth
open scoped Classical
open private Sequence.update Sequence.fixed_inv from SecurityProofs.Quantum.DecapCircuit
open private MarkedDB.elsewhere MarkedDB.accumulate from SecurityProofs.Quantum.ExtractMarked

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4000
set_option maxRecDepth 5000

variable {X Y Z : Type} [LinearOrder X] [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Z]

/-- A public measurement on the address wire, prior to the read. -/
def addressPart (P : Port X Y Z) (v : Ket X Y Z) (x : X) : Ket X Y Z :=
  (WithLp.equiv 2 _).symm fun z => if P.address z.1 = x then v z else 0

private theorem restrict_basis (xs : List X) (label : Z → X) (x : X) (v : Amplitudes X Y Z) :
    basisChange xs (restrict (fun _ => label) x v) =
      restrict (fun _ => label) x (basisChange xs v) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    funext db z
    by_cases e : label z = x <;> simp [basisChange, ih, switch, restrict, e]

private theorem compress_address (P : Port X Y Z) (v : Ket X Y Z) (x : X) :
    compress (addressPart P v x) = restrict (fun _ => P.address) x (compress v) := by
  have eq : amplitude (addressPart P v x) = restrict (fun _ => P.address) x (amplitude v) := by
    funext db z
    by_cases h : P.address z = x <;> simp [addressPart, amplitude, restrict, h]
  simp only [compress, eq, restrict_basis]

theorem address_norm (P : Port X Y Z) (v : Ket X Y Z) :
    GHS25.Selector.Search.l2 (fun x => ‖addressPart P v x‖) = ‖v‖ := by
  unfold GHS25.Selector.Search.l2
  simp only [← compress_weight, compress_address, restrict_weight]
  rw [compress_weight, Real.sqrt_sq (norm_nonneg _)]

theorem address_mark (P : Port X Y Z) (B : X → Finset Y) (v : Ket X Y Z) :
    GHS25.Selector.Search.l2 (fun x => stateMark B (addressPart P v x)) = stateMark B v := by
  simp only [stateMark, compress_address]
  exact restrict_mark (fun _ => P.address) (compress v) B

/-- Typed presentation of the port's linear isometry on the joint ket. -/
def addressQuery (P : Port X Y Z) : Ket X Y Z → Ket X Y Z := Sequence.query P

private theorem address_query (P : Port X Y Z) (v : Ket X Y Z) (x : X) :
    addressPart P (addressQuery P v) x = addressQuery P (addressPart P v x) := by
  ext ⟨z, db⟩
  change (if P.address z = x then v ((Sequence.update P (db (P.address z))).symm z, db) else 0) =
    if P.address ((Sequence.update P (db (P.address z))).symm z) = x
    then v ((Sequence.update P (db (P.address z))).symm z, db) else 0
  rw [Sequence.fixed_inv]

private theorem routed_zero (P : Port X Y Z) (v : Ket X Y Z) (x : X) (b : Block X Y)
    (ne : b.1 ≠ x) : routed P.address (compress (addressPart P v x)) b = 0 := by
  rw [compress_address]
  ext z o
  change (if P.address z = b.1 then
    restrict (fun _ => P.address) x (compress v) (table b o) z else 0) = 0
  by_cases h : P.address z = b.1 <;> simp [restrict,h,ne]

theorem address_growth (P : Port X Y Z) (B : X → Finset Y) (v : Ket X Y Z)
    (x : X) (β : ℝ) (cap : (B x).card / (Fintype.card Y : ℝ) ≤ β) :
    stateMark B (addressPart P (addressQuery P v) x) ≤
      stateMark B (addressPart P v x) + 2 * √(2 * β) * ‖addressPart P v x‖ := by
  let q := routed P.address (compress (addressPart P v x))
  have main :
      ‖MarkedDB.mask B (MarkedDB.query (fun _ => Sequence.update P) q)‖ ≤
        ‖MarkedDB.mask B q‖ + (2 * √2 * √β) * ‖q‖ := by
    apply MarkedDB.accumulate _ _ _ _ (by positivity)
    intro b
    by_cases h : MarkedDB.elsewhere B b
    · simp only [MarkedDB.mask, WithLp.equiv_symm_apply, PiLp.toLp_apply, h, ite_true,
        MarkedDB.query, compressed, norm_D, norm_raw]
      exact le_add_of_nonneg_right (by positivity)
    · simp only [MarkedDB.mask, WithLp.equiv_symm_apply, PiLp.toLp_apply, h, ite_false,
        MarkedDB.query]
      by_cases e : b.1 = x
      · have limit : (B b.1).card / (Fintype.card Y : ℝ) ≤ β := e.symm ▸ cap
        exact (compressed_growth (B b.1) (Sequence.update P) (q b)).trans (add_le_add
          le_rfl (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt limit) (by positivity))
            (norm_nonneg _)))
      · have zero : q b = 0 := routed_zero P v x b e
        have z : compressed (Sequence.update P) (q b) = 0 := by
          apply norm_eq_zero.mp
          rw [compressed, norm_D, norm_raw, norm_D, zero, norm_zero]
        rw [z, zero, norm_zero, mul_zero, add_zero]
  rw [address_query, stateMark, compress_transform P (addressPart P v x) _ (by funext db z; rfl)]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
  simpa only [q, ← routed_read, routed_mark, routed_norm, stateMark, mark, magnitude,
    compress_weight, Real.sqrt_sq (norm_nonneg _)] using main

end
end Frodo.Security.GHS5.Tree
