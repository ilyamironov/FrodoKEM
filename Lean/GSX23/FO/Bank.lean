import FO.Tape
import FO.Read
import FO.Cell

/-!
# Finite tape and scratch registers

The read/write transformation is globally reversible, even on malformed
labels or when capacity would be exceeded. On labels where swapping twice
restores the original tape, its scratch register returns exactly to zero.
-/
noncomputable section
open scoped Classical
namespace FO.Poly
variable {M R W X Y : Type} {q : ℕ}

lemma unpack_pack (q : ℕ) (l : List (M × R)) (h : l.length ≤ q) :
    unpack (pack q l) = l := by
  induction q generalizing l with
  | zero =>
    simp only [Nat.le_zero, List.length_eq_zero_iff] at h
    simp [h, unpack]
  | succ q ih =>
    cases l with
    | nil => simp [unpack, pack, List.ofFn_const]
    | cons a l =>
      have ht := ih l (by simpa using h)
      simpa [unpack, pack, List.ofFn_succ, List.filterMap_cons] using! congrArg (List.cons a) ht

lemma unpack_length (t : Tape M R q) : (unpack t).length ≤ q :=
  (List.length_filterMap_le id (List.ofFn t)).trans_eq List.length_ofFn

lemma mix_zero (v : Box M R q) : mix v (zeroBox M R q) = v := by
  simp [mix, zeroBox]

lemma mix_self (v : Box M R q) : mix v v = zeroBox M R q := by
  simp [mix, zeroBox]

lemma mix_twice (v b : Box M R q) : mix v (mix v b) = b := by
  simp [mix, Equiv.swap_apply_self]

section
variable [LinearOrder M]

lemma addScratch_involutive (x : M) : Function.Involutive (addScratch (q:=q) (R:=R) x) := by
  intro z
  simp only [addScratch, mix_twice]

lemma exchange_involutive (x : M) : Function.Involutive (exchange (q:=q) (R:=R) x) := by
  intro z
  simp only [exchange, addScratch_involutive x _, Prod.swap_swap]

lemma exchange_clean (x : M) (b : Box M R q) (h : swapFn x (swapFn x b) = b) :
    exchange x (b,zeroBox M R q) = (swapFn x b,zeroBox M R q) := by
  simp only [exchange, addScratch, Prod.swap_prod_mk, mix_zero, h, mix_self]

end

section
variable [Fintype M] [Fintype R] [Fintype W]

lemma bankRead_iso (a : Probe X Y W) (f : Tape M R q → X → Y) :
    Iso (bankRead a f) := by
  refine ⟨fun _ _ => rfl, fun u => ?_⟩
  unfold mass
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ => (readW_iso a (f b.1.1)).2 (fun w => u (b,w))

lemma bankRow_iso (q : ℕ) {A : Vec W → Vec W} (h : Iso A) :
    Iso (bankRow (M:=M) (R:=R) (q:=q) A) := by
  constructor
  · intro u v
    funext ⟨b,w⟩
    exact congrFun (h.1 (fun i => u (b,i)) (fun i => v (b,i))) w
  · intro u
    unfold mass
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ => h.2 (fun w => u (b,w))

variable [Nonempty R] [LinearOrder M]

private def onCell (v : Vec (Bank M R q)) : Vec (Bank M R q) :=
  fun z => reflectCell (fun r => v (workCell z r)) z.1.2

omit [LinearOrder M] in
private lemma onCell_mass (v : Vec (Bank M R q)) :
    mass (onCell v) = mass v := by
  unfold mass
  conv_lhs => rw [Fintype.sum_prod_type_right]
  conv_rhs => rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun t _ => reflectCell_iso.2 (fun r => v ((t,r),s))

omit [Nonempty R] in
private lemma exchange_mass (x : M) (v : Vec (Bank M R q)) :
    mass (v ∘ exchange x) = mass v :=
  Equiv.sum_comp (Function.Involutive.toPerm _ (exchange_involutive x))
    (fun z => (v z)^2)

lemma bankRot_iso (q : ℕ) (a : W → Option M) : Iso (bankRot (q:=q) (R:=R) a) := by
  constructor
  · intro u v
    funext ⟨z,w⟩
    cases hx : a w with
    | none => simp [bankRot, hx]
    | some x =>
      let b := exchange x z
      let restrict := fun g : State M R W q => fun r => g (exchange x (workCell b r),w)
      simp only [bankRot, hx, Pi.sub_apply]
      exact congrFun (reflectCell_iso.1 (restrict u) (restrict v)) b.1.2
  · intro u
    unfold mass
    conv_lhs => rw [Fintype.sum_prod_type_right]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun w _ => ?_
    cases hx : a w with
    | none => simp only [bankRot, hx]
    | some x =>
      let v : Vec (Bank M R q) := fun z => u (z,w)
      simp only [bankRot, hx]
      exact (exchange_mass x (onCell (v ∘ exchange x))).trans
        ((onCell_mass _).trans (exchange_mass x v))

end
end FO.Poly
