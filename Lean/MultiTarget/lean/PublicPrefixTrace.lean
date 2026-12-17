import PublicPrefix
import PublicSlot
import SelTransferTable
import SecurityProofs.Quantum.AlignedDatabase

/-!
# The public query prefix of the actual Figure 5 simulation

A family of programs indexed by the key subtable must have one control
tree. The only instructions that can depend on the table are local
queries. The public encryption subtable, displayed keys and independently
sampled simulator coins are fixed throughout the tree. Each outcome of an
observation, challenge or extraction inherits the remaining query cap.

The proof follows the existing selectorTrace, including the compressed
basis measurement at decapsulation. A trial ends just before the selected
derivation read. There is no hypothesis about the resulting output law.
-/

namespace Frodo.Security.SeedOnly.Wire
open Frodo GHS5 QuantumDecapInstrument QuantumPuncture
open QuantumDecapInstrument.Sequence
open GHS25.Selector
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 700000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 5000
attribute [local instance 2000] Aligned.orderedDatabaseFinite

section Reads

variable {X V P M R C S K Z : Type} [Fintype Z] {u c : ℕ}
local notation "CodeT" => (X → V) → Plan u c P M R C S K Z

/-- Syntactic budget on all continuations, including arbitrary replies. -/
inductive PlanReads : ℕ → (CodeT) → Prop where
  | done {q : ℕ} (E : Finset Z) : PlanReads q (fun _ => .done E)
  | gate {q : ℕ} (U : Unitary Z) {t : CodeT} (h : PlanReads q t) :
      PlanReads q (fun T => .gate U (t T))
  | query {q : ℕ} (U : (X → V) → Unitary Z) (a : Z → X)
      (loc : Multiplex.localAt U a) {t : CodeT} (h : PlanReads q t) :
      PlanReads (q+1) (fun T => .gate (U T) (t T))
  | readG {q : ℕ} (r : Port (P × M × S) R Z) {t : CodeT} (h : PlanReads q t) :
      PlanReads q (fun T => .readG r (t T))
  | readH {q : ℕ} (r : Port (P × M × C × S) K Z) {t : CodeT} (h : PlanReads q t) :
      PlanReads q (fun T => .readH r (t T))
  | observe {q : ℕ} (a : Z → Z) {t : Z → CodeT} (h : ∀ o, PlanReads q (t o)) :
      PlanReads q (fun T => .observe a fun o => t o T)
  | challenge {q : ℕ} (i : Slot u c) {t : C × S × K → CodeT}
      (h : ∀ o, PlanReads q (t o)) :
      PlanReads q (fun T => .challenge i fun o => t o T)
  | decap {q : ℕ} (i : Fin u) (ct : C) (s : S) {t : Option K → CodeT}
      (h : ∀ o, PlanReads q (t o)) :
      PlanReads q (fun T => .decap i ct s fun o => t o T)

variable {A : Type} [Fintype A] [Nonempty X]

/-- The probability mass in a set of addresses at a given read. -/
private def massAt (B : Finset A) (j : ℕ) (t : Search.Trace A) : ℝ :=
  ∑ x ∈ B, Search.address t j x

private theorem fork_mass {I : Type} [Fintype I] (B : Finset A) (j : ℕ)
    (t : I → Search.Trace A) :
    massAt B j (Search.branch t) = ∑ i, massAt B j (t i) := by
  simp only [massAt, Search.branch, Search.address]
  rw [Finset.sum_comm]
  exact Fintype.sum_equiv (Search.index I) _ _ (fun _ => rfl)

private theorem terminal {q : ℕ} (B : Finset A) (j : ℕ) {I : Type} [Fintype I] :
    Measured q (fun (_ : X → V) (_ : State I) => massAt B j .done) := by
  simpa only [massAt, Search.address, QROM.acceptMass, Finset.sum_empty,
    Finset.sum_const_zero] using
    (Measured.stop (X:=X) (V:=V) (q:=q) (∅ : Finset I))

variable [LinearOrder A] [Fintype R] [Nonempty R]
local notation "Space" => Z × DB A R

/-- Use the same enumeration of partial databases as the read isometry. -/
private abbrev Observed (q : ℕ) (f : (X → V) → EuclideanSpace ℂ (Space) → ℝ) : Prop :=
  @Measured (Space) X V (Aligned.spaceFinite A R Z) q f

private theorem Observed.realize {q : ℕ} {f : (X → V) → EuclideanSpace ℂ (Space) → ℝ}
    (h : Observed q f) (ψ : State Z) (unit : ‖ψ‖ = 1) :
    GHSFrodo.Reprogram.Realized (fun T => f T (uniformTable ψ)) q :=
  Measured.realized h (uniformTable (X:=A) (Y:=R) ψ)
    ((uniform_norm (X:=A) (Y:=R) ψ).trans unit)

private theorem Observed.stop {q : ℕ} (E : Finset (Space)) :
    Observed (A:=A) (R:=R) (Z:=Z) q (fun (_ : X → V) v => QROM.acceptMass E v) :=
  Measured.stop E

private theorem Observed.branch {J : Type} [Fintype J] [Nonempty J] {q : ℕ}
    (a : (Space) → J) (f : J → (X → V) → EuclideanSpace ℂ (Space) → ℝ)
    (h : ∀ i, Observed q (f i)) :
    Observed q (fun T ψ => ∑ i, f i T (Measured.part a ψ i)) :=
  Measured.branch a f h

/-- Querying a visible register on an entangled input costs the same
one call. The private database register is untouched. -/
private theorem lifted_local (U : (X → V) → Unitary Z) (a : Z → X)
    (h : Multiplex.localAt U a) :
    Multiplex.localAt (fun T => Aligned.liftWork (X:=A) (Y:=R) (U T))
      (fun i : Space => a i.1) := by
  intro T T' ψ eq
  rw [Aligned.liftWork_eq, Aligned.liftWork_eq]
  ext ⟨z,d⟩
  let v : State Z := (WithLp.equiv 2 _).symm fun i => ψ (i,d)
  have agree (i : Z) (nz : v i ≠ 0) : T (a i) = T' (a i) :=
    eq (i,d) nz
  exact congrArg (fun w : State Z => w z) (h T T' v agree)

private def marked (B : Finset A) (r : Port A R Z) : Finset (Space) :=
  Finset.univ.filter fun b : Space => r.address b.1 ∈ B

private theorem read_mass (fi : Fintype (Space)) (B : Finset A) (r : Port A R Z) (v : Ket A R Z)
    (t : Search.Trace A) :
    massAt B 0 (.read (fun x =>
      (@PiLp.instNorm 2 (Space) (fun _ => ℂ) fi (fun _ => inferInstance)).norm
        (Tree.addressPart r v x)) t) =
      QROM.acceptMass (marked B r) v := by
  rw [Subsingleton.elim fi (inferInstance : Fintype (Space))]
  simp only [massAt, Search.address, PiLp.norm_sq_eq_of_L2 (fun _ : Space => ℂ),
    QROM.acceptMass, marked, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr
  · ext i; simp
  intro i _
  by_cases e : r.address i.1 ∈ B
  · rw [ite_eq_left e, Finset.sum_eq_single_of_mem _ e]
    · simp [Tree.addressPart]
    · intro x _ ne
      simp [Tree.addressPart, Ne.symm ne]
  · rw [ite_eq_right e]
    exact Finset.sum_eq_zero (fun x hx => by
      have ne : r.address i.1 ≠ x := fun eq => e (eq.symm ▸ hx)
      simp [Tree.addressPart, ne])

/-- The GHS25 simulated extraction is a measurement of the least matching
address after changing to the compressed basis. -/
private theorem extract_part (B : A → Finset R) (v : Ket A R Z) (a : Option A) :
    extPart B v a =
      Aligned.changeIso (X:=A) (Y:=R) (Z:=Z)
        (Measured.part (fun i : Space => QuantumExtract.extraction B i.2)
          (Aligned.changeIso (X:=A) (Y:=R) (Z:=Z) v) a) := by
  let y := Measured.part (fun i : Space => QuantumExtract.extraction B i.2)
    (Aligned.changeIso (X:=A) (Y:=R) (Z:=Z) v) a
  have e : recordBranch (fun _ : Z => B) (compress v) a =
      (fun d z => y (z,d)) := by
    refine funext fun d => funext fun z => ?_
    simp only [Aligned.changeIso_apply, Figure5MeasuredCompiler.changeDB, Sparse.asCompressed, recordBranch,
      y, Measured.part, WithLp.equiv_symm_apply, PiLp.toLp_apply]
  ext ⟨z,d⟩
  change QuantumExtract.basisChange _ (recordBranch (fun _ : Z => B) (compress v) a) d z = _
  rw [e]
  rfl

private theorem Observed.extract {q : ℕ} (B : A → Finset R)
    (f : Option A → (X → V) → EuclideanSpace ℂ (Space) → ℝ)
    (h : ∀ a, Observed q (f a)) :
    Observed q (fun T ψ => ∑ a, f a T (extPart B ψ a)) := by
  let C₀ := Aligned.changeIso (X:=A) (Y:=R) (Z:=Z)
  simp only [extract_part]
  exact Measured.gate C₀
    (Measured.branch (fun e : Space => QuantumExtract.extraction B e.2)
      (fun a T ψ => f a T (C₀ ψ))
      (fun a => Measured.gate C₀ (h a)))

variable [Fintype P] [Fintype M] [Nonempty M] [Fintype S] [LinearOrder (P × M × S)]
    [Fintype C] [Fintype K] [Nonempty K] [Nonempty S] [Nonempty Z]
local notation "AddrT" => P × M × S
local notation "SpaceT" => Z × DB (P × M × S) R

private theorem measured_trace
    (enc : P → M → R → C) (pk : Fin u → P) (z : R) (salt : Slot u c → S)
    (w : Tape u c P M C S K) (b : Bool) (B : Finset (AddrT)) {q : ℕ} {t : CodeT}
    (h : PlanReads q t) (l : History u C S) (F : Finset (AddrT)) (j : ℕ) :
    Observed q (fun T ψ => massAt B j ((t T).selectorTrace enc pk z salt w b l F ψ)) := by
  induction h generalizing l F j with
  | done E =>
    simp only [Plan.selectorTrace]
    exact terminal B j
  | gate U _ ih =>
    simp only [Plan.selectorTrace]
    simpa only [Aligned.liftWork_eq] using
      Measured.gate (Aligned.liftWork (X:=AddrT) (Y:=R) U) (ih l F j)
  | query U a loc _ ih =>
    simp only [Plan.selectorTrace]
    simpa only [Aligned.liftWork_eq] using
      Measured.query _ _ (lifted_local (A:=AddrT) (R:=R) U a loc) (ih l F j)
  | readG r _ ih =>
    cases j with
    | zero =>
      simp only [Plan.selectorTrace, read_mass]
      exact Observed.stop (X:=X) (V:=V) (marked B r)
    | succ j =>
      simp only [Plan.selectorTrace, massAt, Search.address]
      exact Measured.gate (Sequence.query r) (ih l F j)
  | readH r _ ih =>
    simp only [Plan.selectorTrace]
    simpa only [Aligned.liftWork_eq] using
      Measured.gate (Aligned.liftWork (X:=AddrT) (Y:=R) (fixedQuery r w.1)) (ih l F j)
  | @observe q a t _ ih =>
    simp only [Plan.selectorTrace, fork_mass]
    exact Observed.branch (fun i : SpaceT => a i.1)
      (fun o T ψ => massAt B j ((t o T).selectorTrace enc pk z salt w b l F ψ))
      (fun o => ih o l F j)
  | @challenge q i t _ ih =>
    let x := (pk i.1, w.2.1 i, salt i)
    let ct := fun r => enc (pk i.1) (w.2.1 i) r
    let out := fun r => (ct r, salt i, if b then w.1 (pk i.1,w.2.1 i,ct r,salt i) else w.2.2 i)
    let history := fun r => (i.1,ct r,salt i)::l
    simp only [Plan.selectorTrace, fork_mass]
    exact Observed.branch (fun e : SpaceT => (e.2 x).getD z)
      (fun r T ψ => massAt B j ((t (out r) T).selectorTrace enc pk z salt w b
        (history r) (insert x F) ψ))
      (fun r => ih (out r) (history r) (insert x F) j)
  | @decap q i ct s t _ ih =>
    by_cases hf : Plan.forbidden true pk l i ct s
    · simp only [Plan.selectorTrace, ite_eq_left hf]
      exact terminal B j
    · let fibers' := mask F (fibers enc (pk i) ct s)
      let out := Plan.outcome w.1 (pk i) ct s
      simp only [Plan.selectorTrace, ite_eq_right hf, fork_mass]
      exact Observed.extract fibers'
        (fun a T ψ => massAt B j ((t (out a) T).selectorTrace enc pk z salt w b l F ψ))
        (fun a => ih (out a) l F j)

end Reads

section Slot

variable {X V P M R C S K Z : Type} [Fintype Z] [Fintype P] [Fintype M] [Nonempty M]
    [Fintype R] [Nonempty R] [Fintype C] [Fintype S] [Fintype K] [Nonempty S] [Nonempty K]
    [LinearOrder (P × M × S)] [Nonempty X] {u c : ℕ}

private theorem owned_mass (pk : Fin u → P) (S₀ : Finset (Fin u))
    (t : Search.Trace (P × M × S)) (j : ℕ) :
    (∑ i ∈ S₀, ∑ x, if publicOwner pk x = some i then Search.address t j x else 0) =
    massAt (Finset.univ.filter fun x => ∃ i ∈ S₀, publicOwner pk x = some i) j t := by
  rw [Finset.sum_comm, massAt, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases h : publicOwner pk x with
  | none => simp
  | some i => by_cases hi : i ∈ S₀ <;> simp [hi]

private theorem slot_realized (tabs : Tables u P M S C K) (pk : Fin u → P)
    (salt : Slot u c → S) (m : Slot u c → M) (dummy : Slot u c → K) (b : Bool)
    (enc : P → M → R → C) (z : R) (a : (X → V) → Code u c P M S R C K Z)
    (ψ : State Z) (unit : ‖ψ‖ = 1) (j : ℕ) (S₀ : Finset (Fin u)) {q : ℕ}
    (h : PlanReads q (fun T => lower tabs pk (a T) [])) :
    GHSFrodo.Reprogram.Realized
      (fun T => ∑ i ∈ S₀, querySlot tabs pk salt m dummy b enc z (a T) ψ j i) q := by
  have : Nonempty Z := by
    by_contra hn
    have e : ψ = 0 := by ext i; exact (hn ⟨i⟩).elim
    simp [e] at unit
  let B := Finset.univ.filter fun x : P × M × S => ∃ i ∈ S₀, publicOwner pk x = some i
  simp only [querySlot, owned_mass]
  exact (measured_trace enc pk z salt (tabs.hash,m,dummy) b B h [] ∅ j).realize ψ unit

end Slot

open Figure5Profile Figure5QuantumCPA Figure5MeasuredMulti Figure5Expansion Figure5Matching
open Frodo.KEM (Profile)
open Games
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W]

/-- Uniform in the key table. The fixed initial state may depend on
the public keys and the encryption subtable. Any preprocessing queries
to the key subtable have to be in the program. -/
structure Counted (A : Table p → Parallel.Strategy p W n u) (c q : ℕ) : Prop where
  initial : ∀ (pk : Fin u → Pub p) (D T : Seed p → Buffers p),
    (A (unpack p (Sum.elim T D))).initial pk = (A (unpack p (Sum.elim D D))).initial pk
  reads : ∀ (pk : Fin u → Pub p) (D : Seed p → Buffers p) (g : G₁ p)
    (fb : Fin u → Field p) (k : Derive p → Field p) (f : F p),
    PlanReads q (fun T : Seed p → Buffers p =>
      lower ⟨k,f,fb⟩ (g ∘ pk)
        (emit g (Parallel.compile ((A (unpack p (Sum.elim T D))).play pk))
          (Hist.empty : Figure5MeasuredMulti.History p u c)) [])

variable [NeZero u] [LinearOrder (Derive p)]

/-- Re-encryption in the reference procedure uses only the fixed
encryption subtable. The two tables here can differ at every key seed. -/
private theorem enc_fixed (base : Ietf.Primitives) (D T : Seed p → Buffers p) :
    (pke p (primitives p base (unpack p (Sum.elim T D)))).encrypt =
    (pke p (primitives p base (unpack p (Sum.elim D D)))).encrypt := by
  funext y msg r
  rw [← Figure5CoeffPKE.frozen_raw p base _, ← Figure5CoeffPKE.frozen_raw p base _]
  rfl

/-- A single trial with all simulator tapes fixed realizes the entire
subset event at the source query budget, including measurements and
masked extraction on the shared oracle. -/
theorem trialSlot_realized (base : Ietf.Primitives)
    (A : Table p → Parallel.Strategy p W n u) (c : ℕ) (b : Bool) (D : Seed p → Buffers p)
    (pk : Fin u → Pub p) (g : G₁ p) (fb : Fin u → Field p)
    (k : Derive p → Field p) (f : F p) (v m : GHS5.Slot u c → Field p)
    (s : GHS5.Slot u c → Salt p) (j : ℕ) (S : Finset (Fin u)) {q : ℕ} (h : Counted A c q) :
    GHSFrodo.Reprogram.Realized (fun T : Seed p → Buffers p => ∑ i ∈ S,
      trialSlot base (A (unpack p (Sum.elim T D))) c b (unpack p (Sum.elim T D))
        pk g fb k f v m s j i) q := by
  let e := unpack p (Sum.elim D D)
  let enc := fun x => (pke p (primitives p base e)).encrypt (pk (Function.invFun (g ∘ pk) x))
  let a := fun T : Seed p → Buffers p =>
    emit g (Parallel.compile ((A (unpack p (Sum.elim T D))).play pk))
      (Hist.empty : Figure5MeasuredMulti.History p u c)
  simp only [trialSlot, enc_fixed base D, h.initial pk D]
  exact slot_realized ⟨k,f,fb⟩ (g ∘ pk) s m v b enc (Classical.arbitrary _) a
    ((A e).initial pk) ((A e).unit pk) j S (h.reads pk D g fb k f)

end
end Frodo.Security.SeedOnly.Wire
