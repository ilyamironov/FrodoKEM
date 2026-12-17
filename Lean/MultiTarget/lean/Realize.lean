import Fused
namespace Frodo.Security.SeedOnly.Transport
open GHS5 QuantumDecapInstrument QuantumDecapInstrument.Sequence QuantumPuncture
open Rewind Rewind.ReplyLayer
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3000
set_option pp.maxSteps 350

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]
local notation "J" => Slot u c
local notation "X" => D × M × S
local notation "I" => Z × QuantumChallengeCell.DB (D × M × S) R
local notation "A" => Code u c D M S R C M Z
local notation "H" => (Slot u c → M) × (Slot u c → R) × Bool
local notation "Y" => Z ⊕ Option (D × M × S)
local notation "B" => Branch.Tree I J M Y H Prod.fst

attribute [local instance 2000] Classical.typeDecidableEq

variable (V : View u c D M S R C)

/-- A common, public tree. All hidden inputs are confined to the alternate
actions of marked probes. The tree is evaluated only on paired programs. -/
def realize : A → List J → B
  | .done e, _ => .done (e ×ˢ Finset.univ)
  | .gate U a, l => .gate (Ports.work U) (realize a l)
  | .pair p (.final f a), l =>
    if stable : ∀ y z, f.address (p.write y z) = f.address z then
      .probe (fused V p f)
        (fun h => (changed V l p h).trans (Ports.work (fixedQuery f (last V h))))
        (fused_same V l p f stable) (realize a l)
    else .done ∅
  | .pair _ _, _ | .final _ _, _ => .done ∅
  | .observe f a, l => .split (fun w => .inl (f w.1)) fun
    | .inl o => realize (a o) l
    | .inr _ => .done ∅
  | .challenge j a, l => realize (a (V.body j, V.salt j, V.ret j)) (j::l)
  | .decap i ct s a, l =>
    if Plan.forbidden false V.pk (issued V l) i ct s then realize (a none) l else
      .split (fun w => .inr (select V i ct s w)) fun
        | .inl _ => .done ∅
        | .inr x => .ask
          (Ports.replyCandidates (dg V) V.body V.salt V.pad V.tables.pre (V.pk i) ct s (V.tables.fallback i) x)
          (response V.tables V.pk i ct s x)
          (fun h => response (patched V h) V.pk i ct s x)
          (fun h => Ports.reply_same (dg V) V.body V.salt V.pad V.tables.pre V.tables.final (V.pk i)
            ct s (V.tables.fallback i) x h.1 V.ret h.2.2)
          (fun k => realize (a (some k)) l)

theorem changed_at (l : List J) (p : Port X (R × M) Z) (h : H) (ψ : State I) :
    changed V l p h (undo V l h ψ) =
      undo V l h (Frame.gRead (seedPort (pre V h) p) ψ) := by
  unfold changed
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]

theorem work_at (l : List J) (U : Unitary Z) (h : H) (ψ : State I) :
    Ports.work U (undo V l h ψ) = undo V l h (compute U ψ) := by
  exact (Ports.work_undo _ _ _ _ _).trans (congrArg (undo V l h) (Ports.work_apply _ _))

private theorem univ_eq {W : Type} (a b : Fintype W) :
    @Finset.univ W a = @Finset.univ W b := by rw [Subsingleton.elim a b]

theorem score (inj : Function.Injective V.pk) (h : H) (ok : Consistent V h)
    {a : A} (pair : Paired a) (l : List J) (ψ : State I) :
    (realize V a l).score h (undo V l h ψ) =
      swapped (patched V h) V.pk V.salt h.1 h.2.1 V.ret V.enc a (issued V l) ψ := by
  induction pair generalizing l ψ with
  | done e =>
    rw [realize,Branch.Tree.score,swapped]
    refine (Frame.undo_decision (xs (dg V) V.salt h.1) h.2.1 (fun _ => l) ψ e).trans ?_
    exact congrArg (fun t => QROM.acceptMass (e ×ˢ t) ψ) (univ_eq _ _)
  | gate U _ ih =>
    rw [realize,Branch.Tree.score,work_at,ih,swapped]
  | @lane p f a stable _ ih =>
    rw [realize,dite_eq_left stable,Branch.Tree.score,swapped,swapped]
    change (realize V a l).score h
      (Ports.work (fixedQuery f (last V h)) (changed V l p h (undo V l h ψ))) = _
    rw [changed_at,work_at]
    exact ih _ _
  | observe f _ ih =>
    rw [realize,Branch.Tree.score,swapped,Fintype.sum_sum_type]
    simp only [Branch.Tree.score, QROM.acceptMass, Finset.sum_empty,Finset.sum_const_zero,add_zero]
    exact Finset.sum_congr rfl fun o _ => by rw [observe_same,ih]
  | @challenge j a _ ih =>
    rw [realize,swapped]
    have eq := ih (V.body j,V.salt j,V.ret j) (j::l)
      (QuantumChallengeCell.frame (V.pk j.1,h.1 j,V.salt j) (h.2.1 j) ψ)
    rw [issue_same] at eq
    rw [← ok j]
    exact eq
  | @decap i ct s a _ ih =>
    rw [realize,swapped]
    split
    · exact ih _ _ _
    next legal =>
      rw [Branch.Tree.score,Fintype.sum_sum_type]
      simp only [Branch.Tree.score, QROM.acceptMass, Finset.sum_empty,Finset.sum_const_zero,zero_add]
      apply Finset.sum_congr rfl
      intro x _
      rw [token_same V inj h ok l i ct s legal]
      exact ih _ _ _

attribute [-instance] Classical.typeDecidableEq
local instance (priority := 2000) : Fintype (QuantumChallengeCell.DB (D × M × S) R) :=
  letI : DecidableEq (D × M × S) := Classical.typeDecidableEq _
  inferInstance
variable [Fintype C]
theorem fits {a : A} (pair : Paired a) (l : List J)
    {n q d : ℕ} {slots : Finset J} (bd : Bounded a slots q q d) (depth : height a ≤ n) :
    (realize V a l).Fits n (q+d) (2*occupancy (fun _ : J => ()) V.salt) := by
  induction pair generalizing l slots q d n with
  | done e => trivial
  | gate U _ ih => exact ih _ bd depth
  | @lane p f a stable _ ih =>
    rw [realize,dite_eq_left stable,Branch.Tree.Fits]
    simp only [Bounded] at bd
    rw [show q+d-1 = (q-1)+d by omega]
    exact ⟨by omega,le_rfl,ih _ bd.2.2 depth⟩
  | @observe f a _ ih =>
    rw [realize,Branch.Tree.Fits]
    rw [height] at depth
    refine ⟨by omega,?_⟩
    rintro (o|x)
    · exact ih o l (bd o) ((Finset.le_sup (f:=fun y => height (a y)) (Finset.mem_univ o)).trans (by omega))
    · trivial
  | @challenge j a _ ih =>
    rw [realize]
    rw [height] at depth
    exact ih _ _ (bd.2 _) ((Finset.le_sup (f:=fun y => height (a y)) (Finset.mem_univ _)).trans depth)
  | @decap i ct s a _ ih =>
    rw [height] at depth
    rw [Bounded] at bd
    have dep (o) : height (a o) ≤ n - 2 :=
      (Finset.le_sup (f:=fun y => height (a y)) (Finset.mem_univ o)).trans (by omega)
    rw [realize]
    split
    · have inc : ∀ {b : A} {s q k d}, Bounded b s q k d → Bounded b s q k (d+1) := by
        intro b s q k d hbd
        induction b generalizing s q k d with
        | done => trivial
        | gate _ _ ih => exact ih hbd
        | pair _ _ ih | final _ _ ih => exact ⟨hbd.1,ih hbd.2⟩
        | observe _ _ ih => exact fun o => ih o (hbd o)
        | challenge _ _ ih => exact ⟨hbd.1,fun o => ih o (hbd.2 o)⟩
        | decap _ _ _ _ ih =>
          refine ⟨by omega,fun o => ?_⟩
          have hx := ih o (hbd.2 o)
          rw [Nat.sub_add_cancel hbd.1] at hx
          exact hx
      have more := inc (bd.2 none)
      rw [Nat.sub_add_cancel bd.1] at more
      exact ih none _ more ((dep _).trans (Nat.sub_le ..))
    · simp only [Branch.Tree.Fits]
      refine ⟨by omega,?_⟩
      rintro (o|x)
      · trivial
      · simp only [Branch.Tree.Fits]
        refine ⟨by omega,by omega,Ports.reply_bound ..,fun y => ?_⟩
        rw [show q+d-1=q+(d-1) by omega]
        exact ih _ _ (bd.2 _) (dep _)

end
end Frodo.Security.SeedOnly.Transport
