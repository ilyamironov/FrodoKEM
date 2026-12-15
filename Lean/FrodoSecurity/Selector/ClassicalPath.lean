import Selector.SeedPrefix

/-!
# Classical paths through a tagged table

After fixing the coins, the set of entries inspected on a path certifies
which changes to the tables can affect the result. The certificate uses
distinct entries, even when the path asks for an entry several times.
-/

namespace GHS25.Selector.ClassicalAccess
open scoped Classical
noncomputable section

/-- A certificate of bounded, local access to the key and encryption tables.
The encryption read set itself must be stable under changes off the path. -/
structure Reads {I R V U : Type} (a : (I → V) → (R → V) → U → ℝ) (q L : ℕ) where
  keys : (I → V) → (R → V) → Finset I
  enc : (I → V) → (R → V) → Finset R
  keyCap : ∀ T D, (keys T D).card ≤ q
  encCap : ∀ T D, (enc T D).card ≤ L
  keyStable : ∀ T D T', (∀ i ∈ keys T D, T i = T' i) → a T D = a T' D
  encStable : ∀ T D D', (∀ r ∈ enc T D, D r = D' r) → enc T D = enc T D' ∧ a T D = a T D'

/-- An adaptive prefix, after the random tape and public input have been
fixed. The two indices bound tagged calls and encryption-only calls along
each path. A leaf can abstain or randomize over the users. -/
inductive Tree (I R V U : Type) [Fintype U] : ℕ → ℕ → Type where
  | done {q e : ℕ} (a : U → ℝ) (valid : Seed.IsSelection a) : Tree I R V U q e
  | tagged {q e : ℕ} (x : I ⊕ R) (next : V → Tree I R V U q e) : Tree I R V U (q+1) e
  | localEnc {q e : ℕ} (r : R) (next : V → Tree I R V U q e) : Tree I R V U q (e+1)

namespace Tree

/-- The two read sets and the terminal subdistribution. -/
structure Trace (I R U : Type) [Fintype U] where
  keys : Finset I
  enc : Finset R
  mass : U → ℝ
  valid : Seed.IsSelection mass

variable {I R V U : Type} [Fintype U] {q e : ℕ}

def Trace.add (s : Trace I R U) : I ⊕ R → Trace I R U
  | .inl i => { s with keys := insert i s.keys }
  | .inr r => { s with enc := insert r s.enc }

def run (T : I → V) (D : R → V) : {q e : ℕ} → Tree I R V U q e → Trace I R U
  | _, _, .done a h => ⟨∅, ∅, a, h⟩
  | _, _, .tagged x next => (run T D (next (Sum.elim T D x))).add x
  | _, _, .localEnc r next => (run T D (next (D r))).add (.inr r)

def choose (t : Tree I R V U q e) (T : I → V) (D : R → V) : U → ℝ :=
  (t.run T D).mass

theorem valid (t : Tree I R V U q e) (T : I → V) (D : R → V) :
    Seed.IsSelection (t.choose T D) :=
  (t.run T D).valid

theorem caps (t : Tree I R V U q e) (T : I → V) (D : R → V) :
    (t.run T D).keys.card ≤ q ∧ (t.run T D).enc.card ≤ q + e := by
  induction t with
  | done => simp [run]
  | tagged x next ih =>
    cases x with
    | inl i =>
      obtain ⟨hk,hd⟩ := ih (T i)
      simp only [run, Sum.elim_inl, Trace.add]
      exact ⟨(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hk), by omega⟩
    | inr r =>
      obtain ⟨hk,hd⟩ := ih (D r)
      simp only [run, Sum.elim_inr, Trace.add]
      exact ⟨by omega, (Finset.card_insert_le _ _).trans (by omega)⟩
  | localEnc r next ih =>
    obtain ⟨hk,hd⟩ := ih (D r)
    simp only [run, Trace.add]
    exact ⟨hk, (Finset.card_insert_le _ _).trans (by omega)⟩

/-- Two tables that agree at each inspection on the first path give the
same path, in particular the same read sets and terminal distribution. -/
theorem stable (t : Tree I R V U q e) (T T' : I → V) (D D' : R → V)
    (hk : ∀ i ∈ (t.run T D).keys, T i = T' i)
    (hd : ∀ r ∈ (t.run T D).enc, D r = D' r) :
    t.run T D = t.run T' D' := by
  induction t with
  | done => rfl
  | tagged x next ih =>
    cases x with
    | inl i =>
      simp only [run, Sum.elim_inl, Trace.add] at hk hd
      have h := hk i (Finset.mem_insert_self _ _)
      rw [run, run, Sum.elim_inl, Sum.elim_inl, ← h]
      rw [ih (T i) (fun j hj => hk j (Finset.mem_insert_of_mem hj)) hd]
    | inr r =>
      simp only [run, Sum.elim_inr, Trace.add] at hk hd
      have h := hd r (Finset.mem_insert_self _ _)
      rw [run, run, Sum.elim_inr, Sum.elim_inr, ← h]
      rw [ih (D r) hk (fun j hj => hd j (Finset.mem_insert_of_mem hj))]
  | localEnc r next ih =>
    simp only [run, Trace.add] at hk hd
    have h := hd r (Finset.mem_insert_self _ _)
    rw [run, run, ← h]
    rw [ih (D r) hk (fun j hj => hd j (Finset.mem_insert_of_mem hj))]

/-- Repeated addresses cost one distinct entry. The encryption tag can be
reached by both kinds of calls, but only tagged calls can reach key entries. -/
def reads [Fintype R] (t : Tree I R V U q e) :
    Reads t.choose q (min (Fintype.card R) (q + e)) where
  keys T D := (t.run T D).keys
  enc T D := (t.run T D).enc
  keyCap T D := (t.caps T D).1
  encCap T D := le_min (Finset.card_le_univ _) (t.caps T D).2
  keyStable T D T' hk := congrArg Trace.mass (t.stable T T' D D hk (fun _ _ => rfl))
  encStable T D D' hd := by
    have h := t.stable T T D D' (fun _ _ => rfl) hd
    exact ⟨congrArg Trace.enc h, congrArg Trace.mass h⟩

end Tree
end
end GHS25.Selector.ClassicalAccess
