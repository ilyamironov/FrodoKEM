import Selector.ForkRead
import Selector.ForkIndex
import SecurityProofs.Quantum.GHS5.FailureSearch

/-!
# Public weighted search on the GHS25 failure game

The trace of a genuine GHS5.Tree uses only public address norms, ordinary
challenge answers and masked extractions. Its definition omits the secret
verification predicate. The local certificates required by Search are
constructed from the actual fork's state vectors. In particular, the
decapsulation step continues the reference process even on an extraction
that terminates the actual game.
-/
namespace Frodo.Security.GHS5.Tree
open QuantumDecapInstrument QuantumExtract QuantumPuncture QuantumDecapInstrument.Sequence
open QuantumDecapInstrument.FirstFailure QuantumExtract.SelectedMarked Sequence.Growth
open Measured (visible visible_sub visible_total)
open GHS25.Selector
open scoped Classical
open private marked_stop split_mark from SecurityProofs.Quantum.GHS5.FailureBranch
open private Consistent.gate from SecurityProofs.Quantum.GHS5.FailureSearch

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4000
set_option maxRecDepth 6000

variable {X Y Z : Type} [LinearOrder X] [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Z]

/-- All listed norms refer to the public process before a query. Taking
a norm here records its Born mass, it does not modify the child state. -/
def publicTrace : Tree X Y Z → Finset X → Ket X Y Z → Search.Trace X
  | .done _, _, _ => .done
  | .gate U t, F, v => publicTrace t F (compute U v)
  | .read P t, F, v => .read (fun x => ‖addressPart P v x‖) (publicTrace t F (addressQuery P v))
  | .observe f t, F, v => Search.branch (fun i => publicTrace (t i) F (visible f v i))
  | .draw x z t, F, v => Search.branch fun i =>
      publicTrace (t i) (insert x F) (cut x (fun o => o.getD z) v i)
  | .decap r t, F, v => Search.branch fun i =>
      publicTrace (t i) F (extPart (mask F r.S) v i)

/-- The public trace uses only v. The separate frame compares v to the
actual game on u. -/
def frame (t : Tree X Y Z) (B : X → Finset Y) (F : Finset X) (u v : Ket X Y Z) :
    Search.Frame where
  hit := √(t.ffp u)
  gap := ‖u-v‖
  mark := stateMark (mask F B) v
  norm := ‖v‖
  hit_nn := Real.sqrt_nonneg _
  gap_nn := norm_nonneg _
  mark_nn := Real.sqrt_nonneg _
  norm_nn := norm_nonneg _

private theorem gate_frame (U : Unitary Z) (t : Tree X Y Z) (B : X → Finset Y) (F : Finset X)
    (u v : Ket X Y Z) :
    frame (.gate U t) B F u v = frame t B F (compute U u) (compute U v) := by
  simp only [frame, ffp, compute_dist, compute_norm, stateMark, mark_compute]

private def continueAt (r : Request X Y) (i : Option X) (a : Ket X Y Z) : Ket X Y Z :=
  match i with
  | none => a
  | some _ => cut r.x r.verify a true

/-- The fork's audit_continue theorem takes a bound on all possible child
inputs. It suffices to keep the continuation at just the one reachable input. -/
private theorem continue_one (r : Request X Y) (ε : ℝ) (small : r.Small ε)
    (v : Ket X Y Z) (i : Option X) (good : i = none ∨ i = r.answer true)
    (a ref : Ket X Y Z) (next : Option X → Ket X Y Z → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (step : Real.sqrt (next i (continueAt r i a)) ≤ ‖continueAt r i a - ref‖ + c) :
    let w := extPart r.S v i
    Real.sqrt (audit r next i a) ≤ ‖a-w‖ + 2 * √ε * ‖w‖ + ‖w-ref‖ + c := by
  let short : Option X → Ket X Y Z → ℝ :=
    fun j b => if b = continueAt r j a then next j b else 0
  have eq : audit r short i a = audit r next i a := by
    cases i with
    | none => simp [audit,short,continueAt]
    | some j =>
      have miss : r.answer false ≠ some j := by simp [Request.answer]
      simp only [audit, Fintype.sum_bool, ite_eq_right miss, short, continueAt, ite_true]
  rw [← eq]
  apply audit_continue r ε small v i good a ref short c hc
  intro b
  by_cases e : b = continueAt r i a
  · subst b
    simpa only [short, ite_true] using step
  · simp only [short, ite_eq_right e, Real.sqrt_zero]
    exact add_nonneg (norm_nonneg _) hc

/-- The masked reference uses every child. Full extraction and verification
are charged separately on the actual side. -/
private theorem decap_run (B : X → Finset Y) (F : Finset X) (β : X → ℝ)
    (r : Request X Y) (ε : ℝ) (lo : 0 ≤ ε) (T : ℕ) (small : r.Small ε)
    (badMark : ∀ i y, y ∈ r.S i → r.fails i y = true → y ∈ B i)
    (few : ∃ H : Finset X, (∀ x ∈ F, x ∉ H → r.S x = ∅) ∧ H.card ≤ T)
    (u v : Ket X Y Z) (miss : ∀ x ∈ F, ∀ z db, inFiber (r.S x) (db x) → v (z,db) = 0)
    (t : Option X → Tree X Y Z) (g d : ℕ)
    (ih : ∀ i a, let ref := extPart (mask F r.S) v i
      Search.Run β (2 * (1 + √(T:ℝ)) * √ε) ((t i).publicTrace F ref) g d
        ((t i).frame B F a ref)) :
    Search.Run β (2 * (1 + √(T:ℝ)) * √ε) (publicTrace (.decap r t) F v) g (d+1)
      (frame (.decap r t) B F u v) := by
  let next := fun i => (t i).ffp
  let w := extPart r.S v
  let ref := extPart (mask F r.S) v
  let a := extPart r.S u
  let actual := fun i => √(audit r next i (a i))
  let child := fun i => (t i).frame B F (continueAt r i (a i)) (ref i)
  let dist := fun i => ‖a i - w i‖
  let diff := fun i => ‖w i - ref i‖
  have hd : Search.l2 dist = ‖u-v‖ := by
    simp only [dist,a,w,←ext_sub,Search.l2,ext_total,Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨H,possible,size⟩ := few
  have diff_bound : Search.l2 diff ≤ 2 * √(T:ℝ) * √ε * ‖v‖ := by
    have hm := mask_close F H r.S ε T lo small possible size v miss
    rw [Real.sqrt_mul' _ lo, ← mul_assoc] at hm
    exact hm
  have total : √(ffp (.decap r t) u) = Search.l2 actual := by
    rw [ffp]
    exact (Search.l2_root _ (fun i => audit_nonneg r next (fun j => ffp_nonneg (t j))
      i (a i))).symm
  rw [publicTrace]
  refine Search.Run.extract (v:=child) ε T actual dist (fun i => ‖w i‖) diff
    (fun _ => Real.sqrt_nonneg _) total hd.le (norm_split w v (ext_total ..)).le
    diff_bound (split_mark (mask F r.S) (mask F B) v).le (norm_split ref v (ext_total ..)).le
    ?_ (fun _ => norm_nonneg _) (fun i => ih i (continueAt r i (a i)))
  intro i
  by_cases good : i = none ∨ i = r.answer true
  · exact Or.inl (fun c hc bound => continue_one r ε small v i good (a i) (ref i) next c hc bound)
  · refine Or.inr ⟨?_, marked_stop r B F badMark i good v⟩
    apply (audit_stop r i good (a i) next).trans
    change ‖a i‖ ≤ ‖a i - w i‖ + ‖w i - ref i‖ + ‖ref i‖
    linarith only [norm_sub_norm_le (a i) (w i), norm_sub_norm_le (w i) (ref i)]

/-- Every valid adaptive failure tree supplies the local certificate
for the query-weighted bound. β can depend on the address and on the
fixed keys. -/
theorem selector_run (B : X → Finset Y) (β : X → ℝ) (ε : ℝ) (lo : 0 ≤ ε)
    (rate : ∀ x, (B x).card / (Fintype.card Y : ℝ) ≤ β x)
    (T : ℕ) (t : Tree X Y Z) (F : Finset X) (p : X → Option Y → Prop)
    (g d : ℕ) (cap : Valid B ε T t F p g d)
    (u v : Ket X Y Z) (ok : Consistent F p v) :
    Search.Run β (2 * (1 + √(T:ℝ)) * √ε) (publicTrace t F v) g d (frame t B F u v) := by
  induction t generalizing F p g d u v with
  | done =>
    rw [publicTrace]
    exact Search.Run.done (by simp only [frame,ffp,Real.sqrt_zero])
  | gate U t ih =>
    rw [gate_frame,publicTrace]
    exact ih F p g d cap (compute U u) (compute U v) (Consistent.gate ok U)
  | read P t ih =>
    obtain ⟨pos,tail⟩ := cap
    cases g with
    | zero => exact (Nat.lt_irrefl _ pos).elim
    | succ g =>
      have holds : Consistent F p (addressQuery P v) := by
        intro x mem z db nz
        exact ok x mem ((queryPerm P).symm (z,db)).1 db nz
      have cap' (x : X) : (mask F B x).card / (Fintype.card Y : ℝ) ≤ β x := by
        apply le_trans _ (rate x)
        by_cases e : x ∈ F
        · simp [mask,e]
          positivity
        · simp [mask,e]
      rw [publicTrace]
      refine Search.Run.read
        (fun x => stateMark (mask F B) (addressPart P v x))
        (fun x => stateMark (mask F B) (addressPart P (addressQuery P v) x))
        (ih F p g d tail (addressQuery P u) (addressQuery P v) holds)
        (fun _ => norm_nonneg _) (address_norm P v).le (fun _ => Real.sqrt_nonneg _)
        (address_mark P _ v) (address_mark P _ (addressQuery P v))
        (fun x => address_growth P _ v x _ (cap' x)) ?_ ?_ ?_
      · rfl
      · simp only [frame, addressQuery, ← map_sub, LinearIsometryEquiv.norm_map, le_refl]
      · simp only [frame, addressQuery, LinearIsometryEquiv.norm_map, le_refl]
  | observe l t ih =>
    rw [publicTrace]
    refine Search.Run.observe
      (v:=fun i => (t i).frame B F (visible l u i) (visible l v i))
      ?_ ?_ (mark_visible _ _ _).le (norm_split _ _ (visible_total l v)).le ?_
    · exact (Search.l2_root _ (fun i => ffp_nonneg (t i) (visible l u i))).symm
    · apply le_of_eq
      apply norm_split (fun i => visible l u i - visible l v i) (u-v)
      simp only [←visible_sub,visible_total]
    · intro i
      apply ih i F p g d (cap i)
      intro x mem z db nz
      apply ok x mem z db
      intro eq
      exact nz (by simp [visible,eq])
  | draw x z t ih =>
    let f := fun o : Option Y => o.getD z
    have sub (a : X) : mask (insert x F) B a ⊆ mask F B a := by
      by_cases eq : a = x <;> simp [mask,eq]
    have off : mask (insert x F) B x = ∅ := by simp [mask]
    rw [publicTrace]
    refine Search.Run.observe
      (v:=fun y => (t y).frame B (insert x F) (cut x f u y) (cut x f v y))
      ?_ ?_ (drop_mark _ _ x off sub f v) (norm_split _ _ (cut_total x f v)).le ?_
    · exact (Search.l2_root _ (fun i => ffp_nonneg (t i) (cut x f u i))).symm
    · apply le_of_eq
      apply norm_split (fun i => cut x f u i - cut x f v i) (u-v)
      simp only [←cut_sub,cut_total]
    · intro y
      obtain ⟨p',step,tail⟩ := cap y
      apply ih y (insert x F) p' g d tail
      intro a mem i db nz
      have ne : v (i,db) ≠ 0 := fun e => nz (by simp [cut,e])
      refine step a mem _ (fun m => ok a m i db ne) ?_
      rintro rfl
      by_contra bad
      exact nz (by simp [cut,bad])
  | decap r t ih =>
    obtain ⟨pos,small,wrong,few,away,tail⟩ := cap
    cases d with
    | zero => exact (Nat.lt_irrefl _ pos).elim
    | succ d =>
      have miss (x : X) (mem : x ∈ F) (z : Z) (db : DB X Y) (hit : inFiber (r.S x) (db x)) :
          v (z,db) = 0 := by
        by_contra ne
        exact away x mem _ (ok x mem z db ne) hit
      apply decap_run B F β r ε lo T small wrong few u v miss t g d
      intro i a
      apply ih i F p g d (tail i)
      intro x mem
      exact ext_support (mask F r.S) x (by simp [mask,mem]) (p x) v (ok x mem) i

theorem selector_clean (B : X → Finset Y) (t : Tree X Y Z) (ψ : State Z) (unit : ‖ψ‖ = 1) :
    Search.Clean (t.frame B ∅ (uniformTable ψ) (uniformTable ψ)) := by
  simp only [Search.Clean, frame, sub_self, norm_zero, stateMark, uniform_clean, uniform_norm, unit,
    and_self]

/-- A direct bound on the fork's ffp probability, with the weighted public
query score replacing the maximum failure rate in the original theorem. -/
theorem selector_uniform (B : X → Finset Y) (β : X → ℝ) (ε : ℝ) (lo : 0 ≤ ε)
    (rate : ∀ x, (B x).card / (Fintype.card Y : ℝ) ≤ β x)
    (T : ℕ) (t : Tree X Y Z) (g d : ℕ) (cap : Valid B ε T t ∅ (fun _ _ => True) g d)
    (ψ : State Z) (unit : ‖ψ‖ = 1) :
    t.ffp (uniformTable ψ) ≤
      (2 * g * √(2 * Search.score (t.publicTrace ∅ (uniformTable ψ)) g β)
       + d * (2 * (1 + √(T:ℝ)) * √ε))^2 := by
  have r := selector_run B β ε lo rate T t ∅ _ g d cap (uniformTable ψ) (uniformTable ψ)
    (by intro x mem; simp at mem)
  have hn : ∀ x, 0 ≤ β x := fun x => le_trans (by positivity) (rate x)
  have h := Search.search_uniform r hn (by positivity) (selector_clean B t ψ unit)
  exact (Real.sq_sqrt (ffp_nonneg ..)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)

end
end Frodo.Security.GHS5.Tree
