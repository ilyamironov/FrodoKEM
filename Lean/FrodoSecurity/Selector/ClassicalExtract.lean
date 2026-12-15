import Selector.ClassicalBudget
import SecurityProofs.GHS.Recovery
import SecurityProofs.GHS.CheckBridge

/-! The classical extraction algorithm carries through the attack's tagged
table lookups. Its extra randomness and private lazy cells use no such lookups. -/
namespace Frodo.Security.GHS.Extract
open Games OracleComp OracleSpec UChallenge UChallengeGame USimulation UCandidateRows
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {I R V PK M S C K α β : Type} {u cap b q : ℕ}

private theorem draw_xbudget (d : ProbComp β)
    (k : β → (I ⊕ R → V) → OracleComp (Theorem7.Source u PK M S C R) (Fin u × M))
    (hk : ∀ y, XBudget Theorem7.jointCost b q (k y)) :
    XBudget Theorem7.jointCost b q (fun T => Theorem7.draw d (fun y => k y T)) := by
  induction d using OracleComp.inductionOn with
  | pure y => exact hk y
  | failure => exact .failure
  | query_bind n t a ih =>
    exact XBudget.step (spec := Theorem7.Source u PK M S C R) (.inl (.inl n)) t
      (fun y T => Theorem7.draw (a y) (fun z => k z T)) (Nat.zero_le _) ih

variable [DecidableEq PK] [DecidableEq M] [DecidableEq C] [DecidableEq S] [SelectableType K]

private theorem lazyCell_xbudget (cache : CellCache PK M C S K) (x : Cell PK M C S)
    (k : K → CellCache PK M C S K → (I ⊕ R → V) →
      OracleComp (Theorem7.Source u PK M S C R) (Fin u × M))
    (hk : ∀ y c, XBudget Theorem7.jointCost b q (k y c)) :
    XBudget Theorem7.jointCost b q (fun T => lazyCell cache x fun y c => k y c T) := by
  unfold lazyCell
  cases cache () x with
  | some y => exact hk y cache
  | none =>
    exact draw_xbudget ($ᵗ K) (fun y => k y (cache.cacheQuery () x y)) (fun y => hk y _)

variable [NeZero u]

private theorem body_xbudget (cache : CellCache PK M C S K) (p : Fin u → PK) (dummy : M)
    (a : (I ⊕ R → V) → OracleComp (Theorem8.Source u PK M S C R K) α)
    (h : Hist u cap ((PK × C) × S)) (xs : List (Address M (PK × C) S))
    (ha : XBudget (UQueryExtraction.gCost + UQueryExtraction.fCost) b q a) :
    XBudget Theorem7.jointCost b q (fun T => bodyWith lazyCell p dummy (a T) cache h xs) := by
  induction ha generalizing cache h xs with
  | pure | failure => exact .pure (pick p dummy h.entries xs)
  | @lookup b q x k next ih =>
    exact .lookup x (fun v T => bodyWith lazyCell p dummy (k v T) cache h xs)
      fun v => ih v cache h xs
  | @step b q i t k cost next ih =>
    rcases i with (n | (⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩)
    · exact XBudget.step (spec := Theorem7.Source u PK M S C R) (.inl (.inl n)) t
        (fun y T => bodyWith lazyCell p dummy (k y T) cache h xs) cost
        fun y => ih y cache h xs
    · exact XBudget.step (spec := Theorem7.Source u PK M S C R) (.inl (.inr ())) t
        (fun y T => bodyWith lazyCell p dummy (k y T) cache h xs) cost
        fun y => ih y cache h xs
    · rcases t with ⟨⟨pk,m⟩,c,s⟩
      let ct := ((pk,c),s)
      let follow := fun (ok : Bool) (y : K) (c' : CellCache PK M C S K) (T : I ⊕ R → V) =>
        bodyWith lazyCell p dummy (k y T) c' h (if ok then (m,ct)::xs else xs)
      let cont := fun (ok : Bool) (T : I ⊕ R → V) =>
        lazyCell cache (ct,if ok then none else some m) fun y c' => follow ok y c' T
      have good (ok : Bool) : XBudget Theorem7.jointCost b (q-1) (cont ok) :=
        lazyCell_xbudget _ _ (follow ok) (fun y c' => ih y c' h _)
      change XBudget _ _ _ (fun T => check p m ct (fun ok => cont ok T))
      unfold check
      dsimp only
      by_cases e : p (owner p ct) = ct.1.1
      · simp only [ite_eq_left e]
        exact XBudget.step (spec := Theorem7.Source u PK M S C R) (.inr (.inr ())) (owner p ct,m,c,s) cont cost good
      · simp only [ite_eq_right e]
        exact (good false).mono (Nat.sub_le _ _)
    · change XBudget _ _ _ (fun T => if room : (h.entries t).length < cap then _ >>= _ else pure _)
      by_cases room : (h.entries t).length < cap
      · simp only [dite_eq_left room]
        exact XBudget.step (spec := Theorem7.Source u PK M S C R) (.inr (.inl ())) t
          (fun ct T => Theorem7.draw ($ᵗ K) fun z =>
            bodyWith lazyCell p dummy (k (ct,z) T) cache (h.record t ((p t,ct.1),ct.2) room) xs)
          cost fun ct => draw_xbudget ($ᵗ K)
            (fun z T => bodyWith lazyCell p dummy (k (ct,z) T) cache
              (h.record t ((p t,ct.1),ct.2) room) xs)
            (fun z => ih (ct,z) cache _ xs)
      · simp only [dite_eq_right room]
        exact .pure (pick p dummy h.entries xs)
    · rcases t with ⟨j,c,s⟩
      change XBudget _ _ _ (fun T => if ((p j,c),s) ∈ h.entries j then _ else _)
      by_cases e : ((p j,c),s) ∈ h.entries j
      · simp only [ite_eq_left e]
        exact ih none cache h xs
      · simp only [ite_eq_right e]
        exact lazyCell_xbudget cache (((p j,c),s),none)
          (fun y c' T => bodyWith lazyCell p dummy (k (some y) T) c' h xs)
          (fun y c' => ih (some y) c' h xs)

/-- A bound for the input family suffices for the extracted solver. -/
theorem xbudget (cap : ℕ) (dummy : M)
    (A : (I ⊕ R → V) → Theorem8.Attack u PK M S C R K) (pk : Fin u → PK) {b q : ℕ}
    (h : XBudget (UQueryExtraction.gCost + UQueryExtraction.fCost) b q (fun T => A T pk)) :
    XBudget Theorem7.jointCost b q (fun T => solver cap dummy (A T) pk) :=
  body_xbudget ∅ pk dummy (fun T => A T pk) (Hist.empty (limit:=cap)) [] h

end
end Frodo.Security.GHS.Extract
