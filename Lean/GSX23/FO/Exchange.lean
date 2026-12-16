import FO.Embed
import FO.Bank
import FO.Sorted
import FO.Rotation
import FO.Tape

/-!
# A compressed cell reflection on a packed table

A reversible exchange isolates the selected cell, leaving that address
absent from the sorted tape. Applying the same exchange to each new
cell label reinserts it in sorted order and clears both work registers.
-/
noncomputable section
namespace FO.Poly
variable {M R W : Type} [LinearOrder M] [Fintype M] {n q : ℕ}

lemma updated_card (x : M) (d : DB M R) (v : Option R) :
    (populated (Function.update d x v)).card ≤ (populated d).card + 1 := by
  refine (Finset.card_le_card ?_).trans (Finset.card_insert_le x (populated d))
  intro y hy
  by_cases he : y = x
  · simp [he]
  · exact Finset.mem_insert_of_mem (by simpa [populated, Function.update_of_ne he] using hy)

lemma swapFn_encoded (x : M) (d : DB M R) (v : Option R) (h : (populated d).card ≤ q) :
    swapFn x (pack q (entries d),v) = (pack q (entries (Function.update d x v)), d x) := by
  have hl : (entries d).length ≤ q := (entries_length d).trans_le h
  simp only [swapFn, unpack_pack q _ hl, alter_entries, findKey_entries]

/-- A second computation of the same reversible function erases its history
on every canonical encoding for which both the old and new tapes fit. -/
lemma exchange_encoded (x : M) (d : DB M R) (v : Option R)
    (h : (populated d).card ≤ q) (hv : (populated (Function.update d x v)).card ≤ q) :
    exchange x ((pack q (entries d),v),zeroBox M R q) =
      ((pack q (entries (Function.update d x v)),d x),zeroBox M R q) := by
  rw [exchange_clean, swapFn_encoded x d v h]
  rw [swapFn_encoded x d v h, swapFn_encoded x _ _ hv]
  simp only [Function.update_idem, Function.update_self, Function.update_eq_self]

lemma exchange_workCell (x : M) (d : DB M R) (v : Option R)
    (h : (populated d).card + 1 ≤ q) :
    exchange x (workCell (exchange x (code q d)) v) = code q (Function.update d x v) := by
  have hfit (r : Option R) := (updated_card x d r).trans h
  have h₂ : (populated (Function.update (Function.update d x none) x v)).card ≤ q := by
    rw [Function.update_idem]
    exact hfit v
  unfold code
  rw [exchange_encoded x d none (by omega) (hfit none)]
  simp only [workCell]
  rw [exchange_encoded x _ v (hfit none) h₂]
  simp only [Function.update_idem, Function.update_self]

lemma exchange_label (x : M) (d : DB M R) (h : (populated d).card + 1 ≤ q) :
    (exchange x (code q d)).1.2 = d x := by
  unfold code
  rw [exchange_encoded x d none (by omega) ((updated_card x d none).trans h)]

variable [Fintype W] [Fintype R] [Nonempty R]

/-- On states supported on at most n entries, the packed reflection
implements the logical one exactly. For output tables of size up to
n+1 the amplitude formula accesses tables of size up to n+2. -/
lemma embed_rot (a : W → Option M) (u : St M R W) (h : Sparse n u) (hn : n+2 ≤ q) :
    bankRot a (embed q u) = embed q (rot a u) := by
  have hq : Sparse q u := fun d w hd => h d w (by omega)
  apply embed_ext (n:=n+1) (by omega) (h.rot_step a)
  · rw [(bankRot_iso q a).2, embed_mass u hq, (rot_iso a).2]
  · intro d w hd
    have hd' : (populated d).card + 1 ≤ q := by omega
    cases hw : a w with
    | none =>
      simp only [bankRot, rot, hw]
      exact embed_apply u d w (by omega)
    | some x =>
      have he (v : Option R) :
          embed q u (exchange x (workCell (exchange x (code q d)) v),w) =
            u (Function.update d x v,w) := by
        rw [exchange_workCell x d v hd']
        exact embed_apply u _ _ ((updated_card x d v).trans hd')
      simp only [bankRot, rot, hw, he, exchange_label x d hd']

end FO.Poly
