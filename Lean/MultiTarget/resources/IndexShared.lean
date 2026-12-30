import IndexStream
import IndexParse
import IndexEncryption
import SharedStream

/-! # Shared expansion calls of the indexed classical simulator

A public derivation supplies a single seed. Every candidate owner uses
the same expansion row for that seed, even when digests collide. Warm-up,
replay tests and decapsulation lookups need no expansion calls.
-/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Frodo Figure5Profile Figure5Expansion Games Figure5Game
open Frodo.KEM (Profile)
open OracleComp OracleSpec
open Shared (Access Reads)
open USimulation (Within)
open Figure5CrossReject (publicG₂)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6500
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

variable {p : Profile} {u : ℕ}
local notation "Src" => Source u (Field p) (Seed p) (Field p) (Field p) (Body p) (Salt p)
local notation "Cell" => Lazy.Cell (Field p) (Seed p) (Field p) (Field p)

/-- Clamp the derivation count on arbitrary answers to a tagged read.
Such answers need not be consistent with any one table. -/
private def limit (A : OracleComp Src Bool) (g : ℕ) : OracleComp Src Bool :=
  A.construct' (C := fun _ => ℕ → OracleComp Src Bool)
    (fun x _ => pure x)
    (fun i t _ next n =>
      if publicG₂ i ≤ n then
        OracleComp.lift (query (spec := Src) i t) >>= fun y => next y (n-publicG₂ i)
      else failure)
    (fun _ => failure) g

private theorem limit_step (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit)) (t : (Src).domain i)
    (k : (Src).range i → OracleComp Src Bool) (g : ℕ) :
    limit (OracleComp.lift (query (spec := Src) i t) >>= k) g =
      if publicG₂ i ≤ g then OracleComp.lift (query (spec := Src) i t) >>=
        fun y => limit (k y) (g-publicG₂ i) else failure := rfl

private theorem limit_eq (A : OracleComp Src Bool) (g : ℕ) (h : Within publicG₂ A g) :
    limit A g = A := by
  induction A using OracleComp.inductionOn generalizing g with
  | pure | failure => rfl
  | query_bind i x k ih =>
    obtain ⟨cost, next⟩ := h
    refine (limit_step i x k g).trans ?_
    rw [ite_eq_left cost]
    simp only [fun y => ih y _ (next y)]
    rfl

private theorem within_public {A : Table p → OracleComp Src Bool} {b a : ℕ}
    (src : Reads b a A) (T : Table p) : Within publicG₂ (A T) a := by
  induction src with
  | pure | failure => trivial
  | lookup x _ _ ih => exact ih (Shared.read T x)
  | @step b a i _ _ _ ih =>
    have h : publicG₂ i ≤ 1 := by
      rcases i with (j | (⟨⟩ | ⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩) <;> simp [publicG₂]
    exact ⟨by omega,fun y => (ih y).mono (by omega)⟩

variable (base : Ietf.Primitives) (dummy : Field p) (pub : Fin u → Pub p)
local notation "P" => fun T => pke p (primitives p base T)
local notation "K" => keys p u

private def withRow (v : Shared.Answer p) (i : Fin u) (m : Field p) (_ : Seed p) :=
  (Encryption.body p base (pub i) m (Shared.Program.buffer v).2).val

private theorem row_eq (owners : Owners u) (mt : Trie Bits) (x : Bits)
    (r : Seed p) (T : Table p) :
    indexRow K owners (fun i => (P T).encrypt (pub i)) mt x r =
      indexRow K owners (withRow base pub (Shared.read T (.inr r))) mt x r := by
  have h (i : Fin u) (m : Field p) :
      withRow base pub (Shared.read T (.inr r)) i m r = (P T).encrypt (pub i) m r :=
    (Encryption.checked base (pub i) m r T).1
  unfold indexRow
  cases (keys p u).split x with
  | none => rfl
  | some z =>
    obtain ⟨d,m,s⟩ := z
    simp only [h]

/-- Only a nonempty batch needs to ask for expansion. In particular, a
failed parse and an empty digest bucket both reuse the existing trie. -/
private theorem row_access (owners : Owners u) (mt : Trie Bits) (x : Bits)
    (r : Seed p) {q : ℕ} (k : Batch → Table p → Shared.Sim p u)
    (next : ∀ z, Access q (k z)) :
    Access (q+1) (fun T => k (indexRow K owners (fun i => (P T).encrypt (pub i)) mt x r) T) := by
  cases e : (K).split x with
  | none =>
    simp only [indexRow, e]
    exact (next _).weaken (Nat.le_succ _)
  | some z =>
    obtain ⟨d,m,s⟩ := z
    cases es : owners.bucket ((K).digest d) with
    | nil =>
      simp only [indexRow, e, es, bucketRun]
      exact (next _).weaken (Nat.le_succ _)
    | cons =>
      simp only [row_eq base pub]
      exact .oracle (.inr r)
        (fun v => k (indexRow K owners (withRow base pub v) mt x r))
        (fun _ => next _)

theorem warm_access (is : List (Fin u)) (f : Owners u → Table p → Plan Cell u (Field p) (Body p))
    {q : ℕ} (h : ∀ t, Access q (fun T => (f t T).tree)) :
    Access q (fun T => (warm K (wire p) pub is (fun t => f t T)).tree) := by
  induction is generalizing f with
  | nil => exact h .empty
  | cons i is ih =>
    simp only [warm]
    refine ih (fun t T => .read ((wire p).pk (pub i)) fun y =>
      let key := (K).digest y.1
      .bill (5*key.length+16) (key.length+4) 0 (f (Owners.add t key i) T)) ?_
    intro t
    apply Access.hash
    exact fun y => h _

private theorem stream_access (cap : ℕ) (fb : Fin u → Field p) (owners : Owners u)
    {A : Table p → OracleComp Src Bool} {b a : ℕ} (src : Reads b a A)
    (g : ℕ) (st : Store) :
    Access (b+g) (fun T =>
      (stream K (wire p) (P T) dummy pub cap fb owners (limit (A T) g) st).tree) := by
  induction src generalizing g st with
  | pure | failure => exact .done false
  | lookup x k _ ih =>
    rw [Nat.succ_add]
    exact .oracle x (fun y T =>
      (stream K (wire p) (P T) dummy pub cap fb owners (limit (k y T) g) st).tree)
        (fun y => ih y g st)
  | @step b a i t k _ ih =>
    simp only [limit_step]
    by_cases ok : publicG₂ i ≤ g
    · simp only [ite_eq_left ok]
      have eq (T : Table p) :
          (stream K (wire p) (P T) dummy pub cap fb owners
            (OracleComp.lift (query (spec := Src) i t) >>=
               fun y => limit (k y T) (g-publicG₂ i)) st).tree =
          (step K (wire p) (P T) dummy pub cap fb owners i t
            (fun y => stream K (wire p) (P T) dummy pub cap fb owners
              (limit (k y T) (g-publicG₂ i))) st).tree := rfl
      simp only [eq]
      rcases i with (n | (⟨⟩ | ⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩) <;>
        simp only [publicG₂, Nat.sub_zero] at ok ⊢
      · apply Access.draw
        exact fun y => ih y g st
      · apply Access.hash
        exact fun y => ih y.1 g st
      · simp only [step]
        split
        · exact .done true
        apply Access.hash
        intro y
        simp only [Plan.tree]
        apply Access.weaken (q := b+(g-1)+1) _ (by omega)
        refine row_access base pub owners st.matchesByKey t y.2.1 (q := b+(g-1)) (fun z T =>
          (stream K (wire p) (P T) dummy pub cap fb owners
            (limit (k (y.2.1,y.2.2.2) T) (g-1)) (storeRow K st t z)).tree) ?_
        exact fun z => ih _ (g-1) _
      · apply Access.hash
        exact fun y => ih y.2.2.1 g st
      · simp only [step]
        split
        · apply Access.draw
          intro m
          apply Access.draw
          intro s
          apply Access.hash
          intro dg
          dsimp only
          split
          · exact .done true
          apply Access.challenge
          intro c
          apply Access.draw
          exact fun z => ih _ g _
        · exact .done false
      · obtain ⟨j,ct⟩ := t
        simp only [step]
        split
        · exact ih none g st
        cases st.matchesByKey.get ((K).cipher j ct) with
        | none =>
          apply Access.hash
          exact fun y => ih _ g st
        | some x =>
          apply Access.hash
          intro y
          apply Access.hash
          exact fun z => ih _ g st
    · simp only [ite_eq_right ok]
      exact .done false

theorem program_access_g (p : Profile) (u cap : ℕ) (base : Ietf.Primitives)
    (dummy : Field p) (pub : Fin u → Pub p) (A : Table p → Attacker p u) (b a g : ℕ)
    (src : Reads b a (fun T => A T pub)) (hg : ∀ T, Within publicG₂ (A T pub) g) :
    Access (b+g) (fun T =>
      (program (keys p u) (wire p) (pke p (primitives p base T)) dummy pub cap (A T)).tree) := by
  unfold program
  apply Access.draw
  intro fb
  apply warm_access
  intro owners
  have h := stream_access base dummy pub cap fb owners src g {}
  simp only [fun T => limit_eq _ _ (hg T)] at h
  exact h

theorem program_access (p : Profile) (u cap : ℕ) (base : Ietf.Primitives)
    (dummy : Field p) (pub : Fin u → Pub p) (A : Table p → Attacker p u) (b a : ℕ)
    (src : Reads b a (fun T => A T pub)) :
    Access (b+a) (fun T =>
      (program (keys p u) (wire p) (pke p (primitives p base T)) dummy pub cap (A T)).tree) :=
  program_access_g p u cap base dummy pub A b a a src (within_public src)

end
end Frodo.Security.Figure5Matching.Resources.Indexed
