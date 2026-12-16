import Selector.FigureBuffers
import SecurityProofs.Shared.PMFLaws

/-! The shared tagged expansion table has exactly the law of a
uniform padded table after discarding the unused half of every row. -/
namespace Frodo.Security.Figure5Matching
open Frodo.KEM (Profile)
open PMFLaws DeferredSampling
open Figure5Expansion (Table tableLaw)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 500000

open private NoiseFull.sample from SecurityProofs.AppendixC.NoiseFullProduct
open private Figure5Expansion.Address Figure5Expansion.FlatTable Figure5Expansion.byteLaw
  Figure5Expansion.flatLaw from SecurityProofs.Figure5.ExpansionLaw

section
variable {I : Type} {B : I → Type} [DecidableEq I]

/-- Exchange one entry of a dependent table with a fresh draw. -/
private def exchange (i : I) : Equiv.Perm (B i × ((j : I) → B j)) :=
  let f := fun x : B i × ((j : I) → B j) => (x.2 i, Function.update x.2 i x.1)
  have inv : Function.Involutive f := by
    rintro ⟨x,t⟩
    refine Prod.ext ?_ ?_
    · simp [f]
    · funext j
      by_cases h : j = i
      · subst j; simp [f]
      · simp [f,h]
  ⟨f, f, inv, inv⟩

variable [Fintype I] [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]

private theorem fill (base : ∀ i, B i) (l : List I) :
    NoiseFull.sample (fun i => PMF.uniformOfFintype (B i)) base l =
      (PMF.uniformOfFintype ((j : I) → B j)).map
        (fun t i => if i ∈ l then t i else base i) := by
  induction l with
  | nil =>
    simp [NoiseFull.sample,PMF.map,Function.comp_def]
  | cons i l ih =>
    let h := fun t : (j : I) → B j => fun j => if j ∈ l then t j else base j
    let g := fun t : (j : I) → B j => fun j => if j ∈ i :: l then t j else base j
    let U := PMF.uniformOfFintype (B i × ((j : I) → B j))
    have eq : (fun x : B i × ((j : I) → B j) => Function.update (h x.2) i x.1) =
        (fun x => g x.2) ∘ exchange (B:=B) i := by
      funext x j
      by_cases hj : j = i
      · subst j; simp [exchange,g]
      · simp [exchange,h,g,hj]
    calc
      _ = U.map (fun x => Function.update (h x.2) i x.1) := by
        rw [NoiseFull.sample, ih]
        simp only [U, uniform_product, independent, PMF.map_bind, PMF.map_comp]
        rfl
      _ = U.map (fun x => g x.2) := by
        rw [eq, ← PMF.map_comp, uniform_map_equiv]
      _ = _ := by
        simp only [U, uniform_product, independent, PMF.map_bind, PMF.map_comp,
          Function.comp_def, PMF.bind_const]
        rfl

end

private def curry (p : Profile) : Figure5Expansion.FlatTable p ≃ Table p where
  toFun t d s := t (d,s)
  invFun T a := T a.1 a.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem uniform_table (p : Profile) :
    tableLaw p = PMF.uniformOfFintype (Table p) := by
  have h : Figure5Expansion.byteLaw p =
      (fun i : Figure5Expansion.Address p => PMF.uniformOfFintype (Figure5Expansion.Row p i.1)) := by
    funext i
    exact uniform_map_equiv (SeededEncryption.bytesEquiv _)
  rw [tableLaw, Figure5Expansion.flatLaw, h, fill]
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true]
  rw [PMF.map_comp]
  exact uniform_map_equiv (curry p)

private def pad (p : Profile) : RawTable p ≃ Table p × Table p where
  toFun t := (unpack p t, fun
    | .key, s => (t (.inr s)).1
    | .enc, s => (t (.inl s)).2)
  invFun t := fun
    | .inl s => (t.1 .key s, t.2 .enc s)
    | .inr s => (t.2 .key s, t.1 .enc s)
  left_inv _ := by funext i; cases i <;> rfl
  right_inv _ := by apply Prod.ext <;> funext d s <;> cases d <;> rfl

theorem unpack_mean (p : Profile) (f : Table p → ℝ) :
    Figure5MixtureSecurity.mean (tableLaw p) f =
      mean (fun t : RawTable p => f (unpack p t)) := by
  rw [uniform_table]
  have h := mean_reindex (pad p) (fun x => f x.1)
  rw [mean_prod] at h
  simp only [mean_const] at h
  apply Eq.trans _ h.symm
  simp only [Figure5MixtureSecurity.mean, mean, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum, div_eq_inv_mul]

end
end Frodo.Security.Figure5Matching
