import Selector.FigureCellDefs
import Selector.FigureKeysDefs
import Selector.FigureKeyLawSlots

/-! Reshape a fresh IETF encryption buffer into the eight rows used in
the scalar error analysis. The same secret key stays fixed throughout. -/
namespace Frodo.Security.Figure5Matching
open Frodo.Algebraic
open Frodo.KEM (Profile)
open AdaptiveNoise SampleBudget DeferredSampling
open GHS25.Selector.Shift (Law)
open GHS25.Selector.Shift.Frodo
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
local instance cellRing (d : ℕ) : CommRing (Residue d) := Fin.instCommRing (2 ^ d)

private def blocks (n : ℕ) (X : Type) : (EncSlot n → X) ≃ (Batch X n × Block X) where
  toFun e := (fun i => Fin.addCases (fun j => e (encS' i j)) (fun j => e (encE' i j)),
    fun i j => e (encE'' i j))
  invFun z := fun
    | .inl (i,j) => z.1 i (Fin.castAdd n j)
    | .inr (.inl (i,j)) => z.1 i (Fin.natAdd n j)
    | .inr (.inr (i,j)) => z.2 i j
  left_inv e := by
    funext i
    rcases i with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ <;> simp only [encS',encE',encE'', Fin.addCases_left,Fin.addCases_right]
  right_inv z := by
    apply Prod.ext
    · funext i j
      refine Fin.addCases ?_ ?_ j
      · intro h; simp only [encS', Fin.addCases_left]
      · intro h; simp only [encE', Fin.addCases_right]
    · rfl

private theorem blocks_avg {X : Type} [Fintype X] (n : ℕ) (χ : Law X)
    (f : Batch X n × Block X → ℝ) :
    (χ.iid (EncSlot n)).avg (fun e => f (blocks n X e)) =
      ((χ.iid (Fin (n+n))).iid (Fin 8)).avg (fun y =>
        ((χ.iid (Fin 8)).iid (Fin 8)).avg fun z => f (y,z)) := by
  have mass (e : EncSlot n → X) :
      (χ.iid (EncSlot n)).mass e =
        ((χ.iid (Fin (n+n))).iid (Fin 8)).mass (blocks n X e).1 *
        ((χ.iid (Fin 8)).iid (Fin 8)).mass (blocks n X e).2 := by
    simp only [Law.iid, EncSlot, Fintype.prod_sum_type, Fintype.prod_prod_type,
      Fin.prod_univ_add, blocks, Equiv.coe_fn_mk, Fin.addCases_left, Fin.addCases_right,
      encS', encE', encE'', Finset.prod_mul_distrib, mul_assoc]
  let g := fun z : Batch X n × Block X =>
    ((χ.iid (Fin (n+n))).iid (Fin 8)).mass z.1 *
      (((χ.iid (Fin 8)).iid (Fin 8)).mass z.2 * f z)
  rw [Law.avg]
  simp_rw [mass, mul_assoc]
  rw [Equiv.sum_comp (blocks n X) g]
  simp only [Fintype.sum_prod_type, g, Law.avg, Finset.mul_sum]

private theorem cell_noise (p : Profile) (v : Buffers p)
    (e : EncSlot p.n → Residue p.d) (i j : Fin 8) :
    noise (readKey p v j) ((blocks p.n _ e).1 i) ((blocks p.n _ e).2 i j) =
      HonestBytes.noise (fun h => (readSlots p .key v.1 h : Residue p.d)) e i j := by
  have negmul (x y : Residue p.d) : x * -y = -(x*y) := mul_neg ..
  simp only [noise, HonestBytes.noise, Fin.sum_univ_add, readKey, signedPair,
    Equiv.coe_fn_mk, blocks, Fin.addCases_left, Fin.addCases_right, negmul]
  have hsum (f : Fin p.n → Residue p.d) : (∑ i, -f i) = -(∑ i, f i) := Finset.sum_neg_distrib f
  rw [hsum]
  have alg (x y z : Residue p.d) : z + (x + -y) = x + z - y := by
    exact (add_assoc z x (-y)).symm.trans
      ((congrArg (· + -y) (add_comm z x)).trans (sub_eq_add_neg (x+z) y).symm)
  exact alg _ _ _

private theorem failure_iff (p : Profile) (v w : Buffers p) :
    bufferBad p v w =
      let e := fun h => (readSlots p .enc w.2 h : Residue p.d)
      let z := blocks p.n _ e
      ind (∃ i j, decode p.d p.b (noise (readKey p v j) (z.1 i) (z.2 i j)) ≠ 0) := by
  dsimp only
  simp only [cell_noise]
  obtain ⟨l,b,g⟩ := p
  cases l <;> rfl

/-- Conditioning on the key expansion, the byte decoder has exactly
the error probability of the signed column experiment. -/
theorem rate_eq_key (p : Profile) (v : Buffers p) :
    bufferRate p v = keyRate (wordLaw p) (decode p.d p.b) (readKey p v) := by
  let f := fun z : Batch (Residue p.d) p.n × Block (Residue p.d) =>
    ind (∃ i j, decode p.d p.b (noise (readKey p v j) (z.1 i) (z.2 i j)) ≠ 0)
  unfold bufferRate
  simp_rw [failure_iff]
  exact (enc_law p (fun e => f (blocks p.n _ e))).trans (blocks_avg p.n (wordLaw p) f)

theorem rate_bound (p : Profile) (v : Buffers p) :
    bufferRate p v ≤ 8 * ∑ j, cellRate (wordLaw p) (decode p.d p.b) (readKey p v j) :=
  (rate_eq_key p v).trans_le (row_union _ _ _)

end
end Frodo.Security.Figure5Matching
