import FO.Tape
import FO.Bank
import FO.Sorted
import FO.Rotation

/-!
# Isometric embedding on sparse states

Only logical tables fitting the current capacity have an encoding. All
other physical labels, including nonempty work registers, have amplitude
zero. Equality at the occupied labels and conservation of mass suffice to
certify that a physical operation clears its scratch space.
-/
noncomputable section
open scoped Classical
namespace FO.Poly
variable {M R W X Y : Type} [LinearOrder M] [Fintype M] {q : ℕ}

def code (q : ℕ) (d : DB M R) : Bank M R q :=
  ((pack q (entries d),none), zeroBox M R q)

private def fits (b : Bank M R q) : Prop :=
  ∃ d : DB M R, (populated d).card ≤ q ∧ code q d = b

def embed (q : ℕ) (u : St M R W) : State M R W q :=
  fun z => if h : fits z.1 then u (h.choose,z.2) else 0

lemma code_inj {d e : DB M R} (hd : (populated d).card ≤ q)
    (he : (populated e).card ≤ q) (h : code q d = code q e) : d = e := by
  have ht : pack q (entries d) = pack q (entries e) :=
    congrArg (fun z => z.1.1) h
  apply entries_injective
  exact (unpack_pack q (entries d) (by rwa [entries_length])).symm.trans
    ((congrArg unpack ht).trans (unpack_pack q (entries e) (by rwa [entries_length])))

lemma embed_apply (u : St M R W) (d : DB M R) (w : W) (h : (populated d).card ≤ q) :
    embed q u (code q d,w) = u (d,w) := by
  have hb : fits (code q d) := ⟨d,h,rfl⟩
  unfold embed
  rw [dite_eq_left hb, code_inj hb.choose_spec.1 h hb.choose_spec.2]

private lemma embed_off (u : St M R W) (b : Bank M R q) (w : W) (h : ¬fits b) :
    embed q u (b,w) = 0 := dite_eq_right h

lemma code_blank (q : ℕ) :
    code (M:=M) (R:=R) q (fun _ => none) = (zeroBox M R q, zeroBox M R q) := by
  simp [code, zeroBox, entries_blank]
  funext i
  exact List.getElem?_nil

lemma embed_blank (q : ℕ) (v : Vec W) :
    embed (M:=M) (R:=R) q (blank v) =
      fun z => if z.1 = (zeroBox M R q,zeroBox M R q) then v z.2 else 0 := by
  let d₀ : DB M R := fun _ => none
  have h₀ : (populated d₀).card ≤ q := by simp [d₀,populated]
  funext ⟨b,w⟩
  rw [← code_blank]
  by_cases hb : fits b
  · obtain ⟨d,hd,rfl⟩ := hb
    rw [embed_apply _ _ _ hd]
    have he : code q d = code q d₀ ↔ d = d₀ :=
      ⟨code_inj hd h₀, congrArg _⟩
    simp only [blank, ← show d₀ = (fun _ => none) from rfl, he]
  · have he : b ≠ code q d₀ := fun h => hb ⟨d₀,h₀,h.symm⟩
    rw [embed_off _ _ _ hb, ite_eq_right he]

lemma embed_cut (q : ℕ) (p : W → Prop) (u : St M R W) :
    cut (p ∘ Prod.snd) (embed q u) = embed q (cut (p ∘ Prod.snd) u) := by
  funext ⟨b,w⟩
  by_cases hb : fits b <;> simp [cut,embed,hb]

lemma embed_read (a : Probe X Y W) (f : DB M R → X → Y) (g : Tape M R q → X → Y)
    (h : ∀ d, (populated d).card ≤ q → g (pack q (entries d)) = f d) (u : St M R W) :
    bankRead a g (embed q u) = embed q (readDB a f u) := by
  funext ⟨b,w⟩
  by_cases hb : fits b
  · obtain ⟨d,hd,rfl⟩ := hb
    simp only [bankRead, embed_apply _ _ _ hd, readDB]
    simp [code,h d hd]
  · simp [bankRead, embed_off _ b _ hb]

variable [Fintype W]

lemma embed_row (q : ℕ) (A : Vec W → Vec W) (h : Iso A) (u : St M R W) :
    bankRow A (embed q u) = embed q (row A u) := by
  funext ⟨b,w⟩
  by_cases hb : fits b
  · obtain ⟨d,hd,rfl⟩ := hb
    simp only [bankRow, embed_apply _ _ _ hd, row]
  · have hz : A 0 = 0 := by simpa using h.1 0 0
    simp only [bankRow, embed_off _ b _ hb]
    exact congrFun hz w

variable [Fintype R]

lemma embed_mass (u : St M R W) (h : Sparse q u) :
    mass (embed q u) = mass u := by
  let s := Finset.univ.filter (fun z : DB M R × W => (populated z.1).card ≤ q)
  let t := Finset.univ.filter (fun z : Bank M R q × W => fits z.1)
  have hs : ∀ z : DB M R × W, z ∈ s ↔ (populated z.1).card ≤ q := by simp [s]
  have ht : ∀ z : Bank M R q × W, z ∈ t ↔ fits z.1 := by simp [t]
  symm
  calc
    _ = ∑ z ∈ s, (u z)^2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      rintro ⟨d,w⟩ _ hn
      rw [h d w (lt_of_not_ge (mt (hs (d,w)).mpr hn)), zero_pow (by decide : 2 ≠ 0)]
    _ = ∑ z ∈ t, (embed q u z)^2 := by
      apply Finset.sum_bij (fun z _ => (code q z.1,z.2))
      · intro z hz
        exact (ht _).mpr ⟨z.1, (hs _).mp hz,rfl⟩
      · intro x hx y hy he
        exact Prod.ext (code_inj ((hs _).mp hx) ((hs _).mp hy)
          (Prod.mk.inj he).1) (Prod.mk.inj he).2
      · rintro ⟨b,w⟩ hb
        obtain ⟨d,hd,hb⟩ := (ht _).mp hb
        exact ⟨(d,w), (hs _).mpr hd, Prod.ext hb rfl⟩
      · intro z hz
        rw [embed_apply _ _ _ ((hs _).mp hz)]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      rintro ⟨b,w⟩ _ hn
      rw [embed_off _ _ _ (mt (ht (b,w)).mpr hn), zero_pow (by decide : 2 ≠ 0)]

lemma embed_ext {n : ℕ} {u : St M R W} {v : State M R W q}
    (hn : n ≤ q) (hu : Sparse n u) (hm : mass v = mass u)
    (h : ∀ d w, (populated d).card ≤ n → v (code q d,w) = u (d,w)) :
    v = embed q u := by
  have ha (z : Bank M R q × W) : v z = embed q u z ∨ embed q u z = 0 := by
    rcases z with ⟨b,w⟩
    by_cases hb : fits b
    · obtain ⟨d,hd,rfl⟩ := hb
      rw [embed_apply _ _ _ hd]
      exact (le_or_gt (populated d).card n).imp (h _ _) (hu _ _)
    · exact Or.inr (embed_off _ _ _ hb)
  have hle (z : Bank M R q × W) (_ : z ∈ Finset.univ) : (embed q u z)^2 ≤ (v z)^2 := by
    rcases ha z with e|e
    · exact le_of_eq (by rw [e])
    · simpa [e] using sq_nonneg (v z)
  have he : mass (embed q u) = mass v :=
    (embed_mass _ (fun d w hq => hu d w (lt_of_le_of_lt hn hq))).trans hm.symm
  funext z
  rcases ha z with e|e
  · exact e
  · have he' := (Finset.sum_eq_sum_iff_of_le hle).mp he z (Finset.mem_univ _)
    rw [e] at he' ⊢
    exact sq_eq_zero_iff.mp (by simpa using he'.symm)
end FO.Poly
