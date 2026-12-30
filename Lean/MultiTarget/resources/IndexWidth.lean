import IndexStream
import IndexCache
import IndexParse

/-! Bound every cache key reachable in the compiled program. The proof
allows inconsistent replies from the oracle. In particular the index of
matches stays within the parser's width without any consistency premise. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Games OracleComp Figure5Game Figure5Profile
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7500
variable {u : ℕ} {PK SK C M S D R K SS X O : Type}

/-- Only the public hash requests carry arbitrary bit strings. -/
def requestWidth (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit))
    (t : (Source u D R K SS C S).domain i) : ℕ :=
  match i, t with
  | .inl (.inr .G₁),x => x.length
  | .inl (.inr .G₂),x => x.length
  | .inl (.inr .F),x => x.length
  | _,_ => 0

def SourceWidth (raw : ℕ) (A : OracleComp (Source u D R K SS C S) X) : Prop :=
  A.construct' (C := fun _ => Prop) (fun _ => True)
    (fun i t _ rest => requestWidth (u:=u) (D:=D) (R:=R) (K:=K) (SS:=SS) (C:=C) (S:=S) i t ≤ raw ∧
      ∀ y, rest y) True

def Plan.Narrow (W : ℕ) : Plan O u M C → Prop
  | .done _ => True
  | @Plan.draw _ _ _ _ _ _ _ f => ∀ y, (f y).Narrow W
  | .challenge _ _ _ f => ∀ y, (f y).Narrow W
  | .read x f => x.length ≤ W ∧ ∀ y, (f y).Narrow W
  | .bill _ _ _ p => p.Narrow W

theorem Plan.Narrow.address [Fintype O] [Fintype C] {W : ℕ} {p : Plan O u M C}
    (h : p.Narrow W) : ∀ x ∈ Lazy.addresses p.tree, x.length ≤ W := by
  induction p with
  | done => simp [Plan.tree,Lazy.addresses]
  | bill _ _ _ _ ih => exact ih h
  | draw _ _ ih | challenge _ _ _ _ ih =>
    intro x hx
    obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp hx
    exact ih y (h y) x hy
  | read x f ih =>
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | late
    · exact h.1
    obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp late
    exact ih y (h.2 y) z hy

/-- Every stored value fits the derivation field. The trie keys here are
ciphertexts, whose widths need not coincide with this bound. -/
def ShortRows (H : ℕ) (t : Trie Bits) := ∀ j x, t.get j = some x → x.length ≤ H

variable (k : Keys u D M S C)

theorem bucket_short (target : Fin u → C × S) (x : Bits) (t : Trie Bits) (is : List (Fin u))
    (hx : x.length ≤ k.splitWidth) (h : ShortRows k.splitWidth t) :
    ShortRows k.splitWidth (bucketRun k target x t is).table := by
  induction is with
  | nil => exact h
  | cons i is ih =>
    intro j z hz
    simp only [bucketRun,Trie.fetch_eq,Trie.insert_eq,Trie.get_put] at hz
    split at hz
    · let key := k.cipher i (target i)
      let b := bucketRun k target x t is
      change some (prefer x (b.table.get key)).1 = some z at hz
      cases old : b.table.get key with
      | none => rw [old] at hz; exact Option.some.inj hz ▸ hx
      | some y =>
        have hy := ih key y old
        simp only [old,prefer,Option.some.injEq] at hz
        split at hz <;> subst z <;> assumption
    · exact ih j z hz

theorem indexRow_short (owners : Owners u) (enc : Fin u → M → R → C)
    (t : Trie Bits) (x : Bits) (r : R) (h : ShortRows k.splitWidth t) :
    ShortRows k.splitWidth (indexRow k owners enc t x r).table := by
  unfold indexRow
  cases e : k.split x with
  | none => exact h
  | some row =>
    obtain ⟨d,m,s⟩ := row
    exact bucket_short k _ x t _ (k.split_len x d m s e) h

variable (w : Wire PK C M S D K K)
variable [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype SS] [Nonempty SS]
variable (P : ExplicitPKE PK SK C M R) (dummy : M) (pub : Fin u → PK)
variable {raw W : ℕ}

theorem stream_narrow (cap : ℕ) (fb : Fin u → K) (owners : Owners u)
    (A : OracleComp (Source u D R K SS C S) X) (st : Store)
    (fit : SourceWidth raw A) (short : ShortRows k.splitWidth st.matchesByKey)
    (hr : raw ≤ W) (hp : ∀ pk, (w.pk pk).length ≤ W)
    (hf : ∀ ct v, (encode w ct v).length ≤ W) (hd : k.splitWidth ≤ W) :
    (stream k w P dummy pub cap fb owners A st).Narrow W := by
  induction A using OracleComp.inductionOn generalizing st with
  | pure | failure => exact True.intro
  | query_bind i t f ih =>
    rw [stream_query]
    obtain ⟨here,tail⟩ := fit
    have h := here.trans hr
    have next := fun y st => ih y st (tail y)
    rcases i with (j | (⟨⟩ | ⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩)
    · exact fun y => next y st short
    · exact ⟨h,fun y => next _ st short⟩
    · simp only [step,Plan.Narrow]
      split
      · trivial
      refine ⟨h,fun y => ?_⟩
      exact next _ _ (indexRow_short k owners _ _ _ _ short)
    · exact ⟨h,fun y => next _ st short⟩
    · simp only [step,Plan.Narrow]
      split
      · refine fun m s => ⟨hp _,fun dg => ?_⟩
        dsimp only
        split
        · trivial
        exact fun c z => next _ _ short
      · trivial
    · obtain ⟨j,ct⟩ := t
      simp only [step,Plan.Narrow]
      split
      · exact next none st short
      split
      · rename_i x hit
        exact ⟨(short _ x hit).trans hd,fun y => ⟨hf _ _,fun z => next _ st short⟩⟩
      · exact ⟨hf _ _,fun z => next _ st short⟩

omit [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype SS] [Nonempty SS] in
theorem warm_narrow (is : List (Fin u)) (f : Owners u → Plan (Lazy.Cell D R SS K) u M C)
    (hp : ∀ pk, (w.pk pk).length ≤ W) (h : ∀ owners, (f owners).Narrow W) :
    (warm k w pub is f).Narrow W := by
  induction is generalizing f with
  | nil => exact h _
  | cons i is ih =>
    rw [warm]
    exact ih _ fun owners => ⟨hp _,fun y => h _⟩

variable [Fintype K] [Nonempty K] [Fintype D] [Fintype R] [Fintype C]

theorem program_width (cap : ℕ) (A : Attack u PK D R K SS C S)
    (fit : SourceWidth raw (A pub)) (hr : raw ≤ W) (hp : ∀ pk, (w.pk pk).length ≤ W)
    (hf : ∀ ct v, (encode w ct v).length ≤ W) (hd : k.splitWidth ≤ W) :
    keyWidth (program k w P dummy pub cap A).tree ≤ W := by
  apply keyWidth_le
  apply Plan.Narrow.address
  exact fun fb => warm_narrow k w pub _ _ hp fun owners =>
    stream_narrow k w P dummy pub cap fb owners _ {} fit
      (by simp [ShortRows]) hr hp hf hd

open Figure5Expansion
attribute [local instance] bytesSampler finiteBody

def cacheWidth (p : Profile) (raw : ℕ) :=
  max (max raw (8*p.pkBytes))
    (max (bodyWidth p + 8*p.saltBytes + 8*p.secBytes) (8*p.secBytes+8*p.secBytes+8*p.saltBytes))

theorem profile_width (p : Profile) (u cap raw : ℕ)
    (P : ExplicitPKE (Pub p) SK (Body p) (Field p) (Seed p)) (dummy : Field p)
    (pub : Fin u → Pub p) (A : Attacker p u) (fit : SourceWidth raw (A pub)) :
    keyWidth (program (keys p u) (wire p) P dummy pub cap A).tree ≤ cacheWidth p raw := by
  apply program_width _ _ _ _ _ _ _ fit
  · exact (le_max_left ..).trans (le_max_left ..)
  · intro pk
    exact (pk_len p pk).trans ((le_max_right ..).trans (le_max_left ..))
  · intro ct v
    exact (final_len p ct v).trans ((le_max_left ..).trans (le_max_right ..))
  · exact (le_max_right ..).trans (le_max_right ..)

end
end Frodo.Security.Figure5Matching.Resources.Indexed
