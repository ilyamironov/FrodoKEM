import FO.Exchange
import FO.Physical
import FO.SortedSecurity
import FO.TreeSparse

/-! Equality of the finite-tape and logical simulations along every adaptive
path, with two spare cells beyond the budget of G requests. -/
noncomputable section
open scoped Classical
namespace FO.Poly
variable {M C R K W : Type} [LinearOrder M] [Fintype M] [Fintype R] [Nonempty R] [Fintype W]
variable {n q : ℕ}

lemma embed_g (test : M → Prop) (g : M → R) (a : Probe M R W)
    (u : St M R W) (hu : Sparse n u) (h : n+3 ≤ q) :
    bankG q test g a (embed q u) = embed q (gOp test g a u) := by
  let A := gAddr test a
  let f := fun (d : DB M R) x => if test x then some (g x) else d x
  let F := fun (t : Tape M R q) x => if test x then some (g x) else findKey x (unpack t)
  have hf : ∀ d, (populated d).card ≤ q → F (pack q (entries d)) = f d := by
    intro d hd
    funext x
    dsimp only [F, f]
    rw [unpack_pack _ _ ((entries_length d).trans_le hd), findKey_entries]
  simp only [bankG,gOp]
  rw [embed_rot A _ hu (by omega), embed_read a.withBlank f F hf]
  exact embed_rot _ _ ((hu.rot_step A).read a.withBlank f) h

variable [DecidableEq C]

lemma bankGate_embed (E : M → R → C) (c0 : C) (g : M → R) (H : M → K)
    (t : Gate M R C K W) (u : St M R W) (hu : Sparse n u)
    (h : t.isG = true → n+3 ≤ q) :
    bankGate q E c0 g H t (embed q u) =
      embed q (simGate (fun x => E x (g x) = c0) g H (fastAns E c0 H) t u) := by
  cases t with
  | localOp A hA => exact embed_row _ _ hA _
  | coins a => exact embed_g _ _ _ _ hu (h rfl)
  | hash a => exact embed_row _ _ (readW_iso a H) _
  | decap a =>
    apply embed_read a
    intro d hd
    funext c
    simp only [bankAnswer, route, fastAns, unpack_pack _ _ ((entries_length d).trans_le hd)]
    split <;> rfl

theorem bank_eval (E : M → R → C) (c0 : C) (g : M → R) (H : M → K)
    (s : Tree (Gate M R C K W) W) (win : W → Prop)
    (u : St M R W) (hu : Sparse n u) (hc : n + s.cost Gate.isG + 2 ≤ q) :
    s.eval (bankGate q E c0 g H) Prod.snd win (embed q u) =
      s.eval (simGate (fun x => E x (g x) = c0) g H (fastAns E c0 H)) Prod.snd win u := by
  induction s generalizing u n with
  | stop =>
    rw [Tree.eval, Tree.eval, embed_cut]
    exact embed_mass _ ((hu.project _).weaken (by omega))
  | step t s ih =>
    rw [Tree.cost] at hc
    rw [Tree.eval,Tree.eval,bankGate_embed _ _ _ _ _ u hu (by intro ht; rw [ite_eq_left ht] at hc; omega)]
    have hn : n + s.cost Gate.isG + 2 ≤ q := by omega
    cases t with
    | localOp A hA => exact ih _ (hu.gate hA) hn
    | coins a =>
      exact ih _ (hu.g (fun x => E x (g x) = c0) g a) (by simp only [Gate.isG,ite_true] at hc; omega)
    | hash a => exact ih _ (hu.read a (fun _ => H)) hn
    | decap a => exact ih _ (hu.read a (fastAns E c0 H)) hn
  | branch p s t ihs iht =>
    rw [Tree.cost] at hc
    rw [Tree.eval,Tree.eval,embed_cut, show cut (fun i => ¬p i.2) (embed q u) = _ from
      embed_cut q (fun w => ¬p w) u]
    exact congrArg₂ (· + ·) (ihs _ (hu.project _) (by omega)) (iht _ (hu.project _) (by omega))

end FO.Poly
