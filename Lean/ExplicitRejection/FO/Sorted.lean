import FO.Scan
import Mathlib.Data.Finset.Sort

/-!
# Canonical finite database representation

The list of entries is a specification of a basis encoding. Its definition
may enumerate the message space. The simulator starts on the empty list
and maintains this encoding by the streaming operations from `FO.Scan`.
-/
noncomputable section
namespace FO.Poly
variable {M R C : Type} [LinearOrder M]

def ordered (l : List (M × R)) : Prop :=
  l.Pairwise fun a b => a.1 < b.1

section Encoding
variable [Fintype M]

def entries (d : DB M R) : List (M × R) :=
  ((Finset.univ : Finset M).sort (· ≤ ·)).filterMap (fun x => (d x).map (fun r => (x,r)))

lemma mem_entries (d : DB M R) (x : M) (r : R) : (x,r) ∈ entries d ↔ d x = some r := by
  simp only [entries, List.mem_filterMap, Finset.mem_sort, Finset.mem_univ, true_and,
    Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨y,s,hy,rfl,rfl⟩
    exact hy
  · intro h
    exact ⟨x,r,h,rfl,rfl⟩

lemma ordered_entries (d : DB M R) : ordered (entries d) := by
  apply List.Pairwise.filterMap _ _ (Finset.sortedLT_sort (Finset.univ : Finset M)).pairwise
  intro x y h a ha b hb
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp hb
  exact h

lemma entries_length (d : DB M R) : (entries d).length = (populated d).card := by
  have h : ((entries d).map Prod.fst).toFinset = populated d := by
    ext x
    rw [List.mem_toFinset, List.mem_map]
    simp only [populated, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨y,v⟩,hv,rfl⟩
      rw [(mem_entries _ _ _).mp hv]
      simp
    · intro hx
      cases h : d x with
      | none => exact False.elim (hx h)
      | some r => exact ⟨(x,r),(mem_entries _ _ _).mpr h,rfl⟩
  have hn : ((entries d).map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.mpr (ordered_entries d)
  rw [← h, List.toFinset_card_of_nodup hn.nodup, List.length_map]

lemma entries_blank : entries (M:=M) (R:=R) (fun _ => none) = [] := by
  apply List.length_eq_zero_iff.mp
  simp [entries_length, populated]

lemma entries_injective : Function.Injective (entries (M:=M) (R:=R)) := by
  intro d e he
  funext x
  apply Option.ext
  intro r
  rw [← mem_entries, he, mem_entries]

end Encoding

lemma findKey_spec (x : M) (r : R) {l : List (M × R)} (h : ordered l) :
    findKey x l = some r ↔ (x,r) ∈ l := by
  induction l with
  | nil => simp [findKey]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    by_cases he : x = a.1
    · have hn : (x,r) ∉ l := by
        intro hm
        have hh : a.1 < x := ha _ hm
        exact (ne_of_lt hh) he.symm
      simp [findKey, he, Prod.ext_iff, he ▸ hn, eq_comm]
    · simp [findKey, he, Prod.ext_iff, ih hl]

lemma findKey_entries [Fintype M] (x : M) (d : DB M R) :
    findKey x (entries d) = d x := by
  apply Option.ext
  intro r
  rw [findKey_spec x r (ordered_entries _), mem_entries]

omit [LinearOrder M] in
private lemma mem_putHead (x : M) (v : Option R) (l : List (M × R)) (y : M) (r : R) :
    (y,r) ∈ putHead x v l ↔ (y = x ∧ v = some r) ∨ (y,r) ∈ l := by
  cases v <;> simp [putHead, eq_comm]

lemma mem_alter (x : M) (v : Option R) {l : List (M × R)} (h : ordered l) (y : M) (r : R) :
    (y,r) ∈ alter x v l ↔ if y = x then v = some r else (y,r) ∈ l := by
  induction l with
  | nil => by_cases he : y = x <;> simp [alter, mem_putHead, he]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    by_cases hlt : x < a.1
    · by_cases he : y = x
      · subst y
        have hn : (x,r) ∉ l := by
          intro hm
          exact (not_lt_of_ge hlt.le) (ha _ hm)
        simp [alter, hlt, mem_putHead, Prod.ext_iff, ne_of_lt hlt, hn]
      · simp [alter, hlt, mem_putHead, he]
    · by_cases hea : x = a.1
      · by_cases he : y = x
        · subst y
          have hn : (x,r) ∉ l := by
            intro hm
            exact (ne_of_lt (ha _ hm)) hea.symm
          rw [alter, ite_eq_right hlt, ite_eq_left hea, mem_putHead]
          simp [hn]
        · have hne : y ≠ a.1 := he ∘ (fun hya => hya.trans hea.symm)
          rw [alter, ite_eq_right hlt, ite_eq_left hea, mem_putHead]
          simp [he, Prod.ext_iff, hne]
      · rw [alter, ite_eq_right hlt, ite_eq_right hea, List.mem_cons, ih hl]
        by_cases he : y = x
        · subst y
          simp [Prod.ext_iff, hea]
        · simp [he]

lemma ordered_alter (x : M) (v : Option R) {l : List (M × R)} (h : ordered l) :
    ordered (alter x v l) := by
  induction l with
  | nil => cases v <;> simp [ordered, alter, putHead]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    by_cases hlt : x < a.1
    · rw [alter, ite_eq_left hlt]
      cases v with
      | none => exact h
      | some r =>
        apply List.pairwise_cons.mpr
        refine ⟨?_, h⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hlt
        · exact hlt.trans (ha b hb)
    · rw [alter, ite_eq_right hlt]
      by_cases he : x = a.1
      · rw [ite_eq_left he, he]
        cases v with
        | none => exact hl
        | some r => exact List.pairwise_cons.mpr ⟨ha, hl⟩
      · rw [ite_eq_right he]
        apply List.pairwise_cons.mpr
        refine ⟨?_, ih hl⟩
        rintro ⟨y,r⟩ hm
        rw [mem_alter x v hl] at hm
        split at hm
        next hy => subst y; exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm he)
        next => exact ha _ hm

lemma alter_entries [Fintype M] (x : M) (v : Option R) (d : DB M R) :
    alter x v (entries d) = entries (Function.update d x v) := by
  let rel : M × R → M × R → Prop := fun a b => a.1 < b.1
  let : Std.Antisymm rel := ⟨fun _ _ h k => False.elim (lt_asymm h k)⟩
  let : Std.Irrefl rel := ⟨fun a => lt_irrefl a.1⟩
  apply List.Pairwise.eq_of_mem_iff (r := rel) (ordered_alter x v (ordered_entries d))
    (ordered_entries _)
  rintro ⟨y,r⟩
  rw [mem_alter x v (ordered_entries d), mem_entries, mem_entries]
  by_cases he : y = x
  · subst y; simp
  · simp [he]

variable [DecidableEq C]
omit [LinearOrder M] in
private lemma firstMatch_aux (E : M → R → C) (c : C) (l : List (M × R)) {x : M}
    (h : firstMatch E c l = some x) : ∃ r, (x,r) ∈ l ∧ E x r = c := by
  induction l with
  | nil => simp [firstMatch] at h
  | cons a l ih =>
    rw [firstMatch] at h
    split at h
    next hc =>
      cases Option.some.inj h
      exact ⟨a.2,List.mem_cons_self, hc⟩
    next =>
      obtain ⟨r,hr,he⟩ := ih h
      exact ⟨r,List.mem_cons_of_mem _ hr,he⟩

omit [LinearOrder M] in
private lemma firstMatch_no (E : M → R → C) (c : C) (l : List (M × R)) :
    firstMatch E c l = none ↔ ¬∃ x r, (x,r) ∈ l ∧ E x r = c := by
  induction l with
  | nil => simp [firstMatch]
  | cons a l ih =>
    rw [firstMatch]
    split
    next h => exact iff_of_false (by simp) (fun hn => hn ⟨a.1,a.2,List.mem_cons_self,h⟩)
    next h =>
      rw [ih]
      constructor
      · rintro hn ⟨x,r,hm,he⟩
        rcases List.mem_cons.mp hm with hxr | hm
        · rw [← hxr] at h; contradiction
        · exact hn ⟨x,r,hm,he⟩
      · rintro hn ⟨x,r,hm,he⟩
        exact hn ⟨x,r,List.mem_cons_of_mem _ hm,he⟩

variable [Fintype M]

lemma firstMatch_spec (E : M → R → C) (c : C) (d : DB M R) {x : M}
    (h : firstMatch E c (entries d) = some x) : hit E c d x := by
  obtain ⟨r,hr,he⟩ := firstMatch_aux E c (entries d) h
  exact ⟨r,(mem_entries _ _ _).mp hr,he⟩

lemma firstMatch_none (E : M → R → C) (c : C) (d : DB M R) :
    firstMatch E c (entries d) = none ↔ ¬∃ x, hit E c d x := by
  simp only [firstMatch_no, hit, mem_entries]

end FO.Poly
