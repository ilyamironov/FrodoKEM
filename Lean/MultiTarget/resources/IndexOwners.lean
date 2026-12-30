import IndexTrie
import Polynomial

/-! A digest can index several public keys. Retain all of their user
indices, in ascending order, even if the public keys coincide. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed

abbrev Owners (u : ℕ) := Trie (List (Fin u))

namespace Owners
variable {u : ℕ}

def bucket (t : Owners u) (k : Bits) : List (Fin u) := (t.get k).getD []

def add (t : Owners u) (k : Bits) (i : Fin u) : Owners u :=
  t.put k (i :: t.bucket k)

def ofList (f : Fin u → Bits) : List (Fin u) → Owners u
  | [] => .empty
  | i :: is => add (ofList f is) (f i) i

def build (f : Fin u → Bits) : Owners u := ofList f (List.finRange u)

theorem bucket_list (f : Fin u → Bits) (xs : List (Fin u)) (k : Bits) :
    (ofList f xs).bucket k = xs.filter (fun i => decide (f i = k)) := by
  induction xs with
  | nil => simp [bucket,ofList]
  | cons i xs ih =>
    unfold bucket at *
    by_cases e : f i = k
    · simp [ofList,add,bucket,e,ih]
    · simp [ofList,add,e,Ne.symm e,ih]

theorem mem_build (f : Fin u → Bits) (k : Bits) (i : Fin u) :
    i ∈ (build f).bucket k ↔ f i = k := by
  simp [build,bucket_list,List.mem_finRange]

theorem nodup_build (f : Fin u → Bits) (k : Bits) :
    ((build f).bucket k).Nodup := by
  rw [build,bucket_list]
  exact (List.nodup_finRange u).filter _

theorem bucket_le (f : Fin u → Bits) (k : Bits) :
    ((build f).bucket k).length ≤ u := by
  rw [build,bucket_list]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

theorem unique (f : Fin u → Bits) (h : Function.Injective f) (k : Bits) :
    ((build f).bucket k).length ≤ 1 := by
  have n := nodup_build f k
  have m := mem_build f k
  cases e : (build f).bucket k with
  | nil => simp
  | cons i xs =>
    cases xs with
    | nil => simp
    | cons j xs =>
      rw [e] at n m
      have ei := (m i).mp (by simp)
      have ej := (m j).mp (by simp)
      have hij := h (ei.trans ej.symm)
      exact ((List.nodup_cons.mp n).1 (by simp [hij])).elim

/-- The multiplicity is used only for bounds. Running the build never
computes a maximum or compares pairs of users. -/
def mult (f : Fin u → Bits) : ℕ :=
  Finset.univ.sup fun i => ((build f).bucket (f i)).length

theorem le_mult (f : Fin u → Bits) (k : Bits) :
    ((build f).bucket k).length ≤ mult f := by
  by_cases h : ∃ i, f i = k
  · obtain ⟨i,rfl⟩ := h
    exact Finset.le_sup (f:=fun j => ((build f).bucket (f j)).length) (Finset.mem_univ i)
  · have e : (build f).bucket k = [] := List.eq_nil_iff_forall_not_mem.mpr fun i m =>
      h ⟨i,(mem_build f k i).mp m⟩
    simp [e]

theorem mult_le (f : Fin u → Bits) : mult f ≤ u :=
  Finset.sup_le fun _ _ => bucket_le _ _

theorem mult_unique (f : Fin u → Bits) (h : Function.Injective f) : mult f ≤ 1 :=
  Finset.sup_le fun _ _ => unique _ h _

structure Count (u : ℕ) where
  idx : Owners u
  time : ℕ
  nodes : ℕ
  cells : ℕ

/-- The keys f i are already encoded. Account for a trie lookup, one
list cons and a trie insertion. Each list cons retains a pointer to the
old bucket. Count all allocated nodes, including replaced paths. -/
def meter (f : Fin u → Bits) : List (Fin u) → Count u
  | [] => ⟨.empty,0,0,0⟩
  | i :: is =>
    let m := meter f is
    let k := f i
    let r := m.idx.fetch k
    let v := m.idx.insert k (i :: r.1.getD [])
    ⟨v.1,m.time+r.2+1+v.2,m.nodes+(k.length+1),m.cells+1⟩

def charge (f : Fin u → Bits) := meter f (List.finRange u)

theorem meter_eq (f : Fin u → Bits) (xs : List (Fin u)) :
    meter f xs = ⟨ofList f xs, (xs.map fun i => 3*(f i).length+3).sum,
      (xs.map fun i => (f i).length+1).sum, xs.length⟩ := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [meter,ih,Trie.fetch_eq,Trie.insert_eq,List.map_cons,List.sum_cons,
      List.length_cons,ofList,add,bucket,Count.mk.injEq]
    exact ⟨trivial,by omega,by omega,trivial⟩

theorem measured (f : Fin u → Bits) : (charge f).idx = build f := by
  rw [charge,meter_eq]
  rfl

theorem allocated (f : Fin u → Bits) (xs : List (Fin u)) :
    (ofList f xs).nodes ≤ (meter f xs).nodes := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i xs ih =>
    rw [ofList,add]
    exact (Trie.nodes_put ..).trans (Nat.add_le_add_right ih _)

theorem bounds (f : Fin u → Bits) (w : ℕ) (h : ∀ i, (f i).length ≤ w) :
    (charge f).time ≤ u*(3*w+3) ∧ (charge f).nodes ≤ u*(w+1) ∧
    (charge f).cells = u ∧ (build f).nodes ≤ (charge f).nodes := by
  refine ⟨?_,?_,?_,allocated f (List.finRange u)⟩
  · rw [charge,meter_eq]
    have a (xs : List (Fin u)) :
        (xs.map fun i => 3*(f i).length+3).sum ≤ xs.length*(3*w+3) := by
      induction xs with
      | nil => simp
      | cons i xs ih =>
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul xs.length]
        have := h i
        omega
    exact (a _).trans_eq (by rw [List.length_finRange])
  · rw [charge,meter_eq]
    have a (xs : List (Fin u)) :
        (xs.map fun i => (f i).length+1).sum ≤ xs.length*(w+1) := by
      induction xs with
      | nil => simp
      | cons i xs ih =>
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul xs.length]
        have := h i
        omega
    exact (a _).trans_eq (by rw [List.length_finRange])
  · simp [charge,meter_eq]

end Owners
end Frodo.Security.Figure5Matching.Resources.Indexed
