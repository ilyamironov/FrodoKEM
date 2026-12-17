import PublicPrefixTrace
import Selector.Budget

/-!
Count the adversary's expansion queries on its own batched program.
Compiling tagged transform lanes, answering a challenge and simulating a
decapsulation add no adversarial key-domain reads. Each reply continuation
has the same remaining cap, including replies of probability zero.
-/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5Expansion Figure5Matching
open Frodo.KEM (Profile)
open GHS25.Selector
open Games
open scoped Classical
open private Parallel.lane Parallel.lanes from SecurityProofs.Quantum.Figure5.MeasuredMultiParallel
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 700000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 5000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {W : Type} [Fintype W] {n u : ℕ} {X V : Type}
local notation "Prog" => (X → V) → Parallel.Program p W n u
local notation "Work" => Parallel.Work p W n

/-- A single source program, uniform in the changing table. The charge
is one per local expansion instruction, even in superposition. -/
inductive DirectReads : ℕ → (Prog) → Prop where
  | done {q : ℕ} (E : Finset Work) : DirectReads q (fun _ => .done E)
  | abort {q : ℕ} : DirectReads q (fun _ => .abort)
  | gate {q : ℕ} (U : Unitary Work) {t : Prog} (h : DirectReads q t) :
      DirectReads q (fun T => .gate U (t T))
  | query {q : ℕ} (U : (X → V) → Unitary Work) (a : Work → X)
      (loc : Multiplex.localAt U a) {t : Prog} (h : DirectReads q t) :
      DirectReads (q+1) (fun T => .gate (U T) (t T))
  | layer {q : ℕ} (s : Parallel.Layer p W n) {t : Prog} (h : DirectReads q t) :
      DirectReads q (fun T => .layer s (t T))
  | observe {q : ℕ} (a : Work → Work) {t : Work → Prog} (h : ∀ o, DirectReads q (t o)) :
      DirectReads q (fun T => .observe a fun o => t o T)
  | challenge {q : ℕ} (i : Fin u) {t : Figure5MeasuredCCA.Cipher p × Field p → Prog}
      (h : ∀ o, DirectReads q (t o)) :
      DirectReads q (fun T => .challenge i fun o => t o T)
  | decap {q : ℕ} (i : Fin u) (ct : Figure5MeasuredCCA.Cipher p)
      {t : Option (Field p) → Prog} (h : ∀ o, DirectReads q (t o)) :
      DirectReads q (fun T => .decap i ct fun o => t o T)

namespace DirectReads

variable {q : ℕ}

theorem mono {t : Prog} (h : DirectReads q t) {k : ℕ} (le : q ≤ k) : DirectReads k t := by
  induction h generalizing k with
  | done E => exact .done E
  | abort => exact .abort
  | gate U _ ih => exact .gate U (ih le)
  | query U a loc _ ih =>
    cases k with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ k => exact .query U a loc (ih (Nat.le_of_succ_le_succ le))
  | layer s _ ih => exact .layer s (ih le)
  | observe a _ ih => exact .observe a (fun o => ih o le)
  | challenge i _ ih => exact .challenge i (fun o => ih o le)
  | decap i ct _ ih => exact .decap i ct (fun o => ih o le)

theorem zero {t : Prog} (h : DirectReads 0 t) (T T' : X → V) : t T = t T' := by
  generalize bound : 0 = k at h
  induction h with
  | done | abort => rfl
  | gate _ _ ih | layer _ _ ih => simp only [ih bound]
  | query => cases bound
  | observe _ _ ih | challenge _ _ ih | decap _ _ _ ih =>
    simp only [fun o => ih o bound]

theorem constant (t : Parallel.Program p W n u) :
    DirectReads q (fun _ : X → V => t) := by
  induction t with
  | done E => exact .done E
  | abort => exact .abort
  | gate U _ ih => exact .gate U ih
  | layer s _ ih => exact .layer s ih
  | observe a _ ih => exact .observe a ih
  | challenge i _ ih => exact .challenge i ih
  | decap i ct _ ih => exact .decap i ct ih

/-- Fixing the encryption answers turns each controlled call to the
joint oracle into at most one controlled call to the key table. -/
theorem fixEnc {Y : Type} [Nonempty X]
    {t : (X ⊕ Y → V) → Parallel.Program p W n u} (h : DirectReads q t) (D : Y → V) :
    DirectReads q (fun T : X → V => t (Sum.elim T D)) := by
  induction h with
  | done E => exact .done E
  | abort => exact .abort
  | gate U _ ih => exact .gate U ih
  | query U a loc _ ih => exact .query _ _ (Budget.local_restrict loc D) ih
  | layer s _ ih => exact .layer s ih
  | observe a _ ih => exact .observe a ih
  | challenge i _ ih => exact .challenge i ih
  | decap i ct _ ih => exact .decap i ct ih

section Compile

variable {c : ℕ} (tabs : Tables u (Field p) (Field p) (Salt p) (Body p) (Field p))
    (g : G₁ p) (d : Fin u → Field p) (hist : History p u c)
    (l : GHS5.History u (Body p) (Salt p))

private theorem lanes_free (L : List (Fin n)) (t : (X → V) → Parallel.Seq p W n u)
    (h : PlanReads q (fun T => lower tabs d (emit g (t T) hist) l)) :
    PlanReads q (fun T => lower tabs d (emit g (Parallel.lanes L (t T)) hist) l) := by
  induction L with
  | nil => exact h
  | cons j js ih =>
    simp only [Parallel.lanes,Parallel.lane,emit,lower]
    exact .gate _ (.readG _ (.gate _ ih))

/-- The compiler preserves the per-path cap for arbitrary public transcripts
and fixed simulation tapes, with no challenge or decapsulation surcharge. -/
theorem compile {t : Prog} (h : DirectReads q t) :
    PlanReads q (fun T => lower tabs d (emit g (Parallel.compile (t T)) hist) l) := by
  induction h generalizing hist l with
  | done E => exact .done E
  | abort => exact .done ∅
  | gate U _ ih => exact .gate U (ih hist l)
  | query U a loc _ ih => exact .query U a loc (ih hist l)
  | layer s t ih =>
    simp only [Parallel.compile,emit,lower]
    exact .gate s.prepare
      (lanes_free tabs g d hist l s.active.toList _ (ih hist l))
  | observe a _ ih =>
    simp only [Parallel.compile,emit,lower]
    exact .observe a (fun o => ih o hist l)
  | challenge i _ ih =>
    by_cases room : (hist.entries i).length < c
    · simp only [Parallel.compile,emit,dite_eq_left room,lower]
      exact .challenge _ (fun o =>
        ih ((o.1,o.2.1),o.2.2) (hist.record i (o.1,o.2.1) room) _)
    · simp only [Parallel.compile,emit,dite_eq_right room,lower]
      exact .done ∅
  | decap i ct _ ih =>
    by_cases replay : GHS5.Plan.forbidden false d l i ct.1 ct.2
    · simp only [Parallel.compile,emit,lower,ite_eq_left replay]
      exact ih none hist l
    · simp only [Parallel.compile,emit,lower,ite_eq_right replay]
      exact .decap i ct.1 ct.2 (fun o =>
        ih (some (o.getD (tabs.final (ct.1,ct.2,tabs.fallback i)))) hist l)

end Compile
end DirectReads

/-- Source condition for the computational selector bound. A program may
use the encryption table freely. Oracle preparation touching the key table
must appear as counted queries rather than advice in the initial state. -/
structure SourceCounted (A : Table p → Parallel.Strategy p W n u) (q : ℕ) : Prop where
  initial : ∀ (pk : Fin u → Pub p) (D T : Seed p → Buffers p),
    (A (unpack p (Sum.elim T D))).initial pk = (A (unpack p (Sum.elim D D))).initial pk
  reads : ∀ (pk : Fin u → Pub p) (D : Seed p → Buffers p),
    DirectReads q (fun T : Seed p → Buffers p => (A (unpack p (Sum.elim T D))).play pk)

variable {A : Table p → Parallel.Strategy p W n u} {q : ℕ}

/-- A single combined cap on the two domains suffices. -/
theorem SourceCounted.of_tagged
    (init : ∀ (pk : Fin u → Pub p) (T T' : Table p), (A T).initial pk = (A T').initial pk)
    (reads : ∀ pk, DirectReads q (fun T : RawTable p => (A (unpack p T)).play pk)) :
    SourceCounted A q :=
  ⟨fun pk _ _ => init pk _ _,fun pk D => (reads pk).fixEnc D⟩

theorem SourceCounted.constant (B : Parallel.Strategy p W n u) :
    SourceCounted (fun _ => B) q :=
  ⟨fun _ _ _ => rfl,fun _ _ => DirectReads.constant _⟩

theorem SourceCounted.mono (h : SourceCounted A q) {k : ℕ} (le : q ≤ k) :
    SourceCounted A k :=
  ⟨h.initial,fun pk D => (h.reads pk D).mono le⟩

/-- With no key queries, fixing the encryption table fixes the entire
strategy, including its state preparation and all reply continuations. -/
theorem SourceCounted.zero (h : SourceCounted A 0) (T T' : Table p)
    (same : T .enc = T' .enc) : A T = A T' := by
  let K : Seed p → Buffers p := fun s => (T .key s,T .enc s)
  let D : Seed p → Buffers p := fun s => (T' .key s,T' .enc s)
  have left : unpack p (Sum.elim K D) = T := by
    funext tag s
    cases tag with
    | key => rfl
    | enc => exact congrFun same.symm s
  have right : unpack p (Sum.elim D D) = T' := by
    funext tag s
    cases tag <;> rfl
  have init : (A T).initial = (A T').initial := by
    funext pk
    simpa only [left,right] using h.initial pk D K
  have play : (A T).play = (A T').play := by
    funext pk
    simpa only [left,right] using (h.reads pk D).zero K D
  revert init play
  cases A T
  cases A T'
  simp only [Parallel.Strategy.mk.injEq]
  exact fun i p => ⟨i,p⟩

/-- A zero key-query cap permits arbitrary dependence on the
encryption table and rules out any further table dependence. -/
theorem SourceCounted.zero_iff :
    SourceCounted A 0 ↔ ∀ T T' : Table p, T .enc = T' .enc → A T = A T' := by
  refine ⟨fun h => h.zero,fun h => ?_⟩
  have eq (D T : Seed p → Buffers p) :
      A (unpack p (Sum.elim T D)) = A (unpack p (Sum.elim D D)) := h _ _ rfl
  constructor
  · intro pk D T
    rw [eq D T]
  · intro pk D
    simp only [eq D]
    exact DirectReads.constant _

theorem SourceCounted.compile (h : SourceCounted A q) (c : ℕ) : Counted A c q :=
  ⟨h.initial,fun pk D g fb k f =>
    DirectReads.compile ⟨k,f,fb⟩ g (g ∘ pk)
      (Hist.empty : History p u c) [] (h.reads pk D)⟩

end
end Frodo.Security.SeedOnly.Wire
