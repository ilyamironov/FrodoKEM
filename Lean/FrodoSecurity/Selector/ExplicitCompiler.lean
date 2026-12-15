import SecurityProofs.GHS.Theorem8Game
import SecurityProofs.AppendixC.UQueryExtraction
import SecurityProofs.AppendixC.UEmbedBudget

/-!
# A classical simulator for explicit rejection

The public log stores the addresses and answers of G calls. The challenge
log implements the per-user exclusion rule. Both a refused query and an
invalid ciphertext return `none`. A legal cache hit uses one H query.
-/
namespace Frodo.Security.GHS.ClassicalExplicit
open Games OracleComp OracleSpec USimulation UQueryExtraction
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {PK M S C R K α : Type} {u : ℕ}
  [DecidableEq PK] [DecidableEq C] [DecidableEq S]

local notation "O" => Theorem8.Source u PK M S C R K

/-- The most recently disclosed matching record is sufficient. -/
def findMessage (enc : PK → M → R → C) (p : PK) (c : C) (s : S)
    (seen : List ((PK × M × S) × R)) : Option M :=
  (seen.find? fun x => decide (x.1.1 = p ∧ x.1.2.2 = s ∧ enc p x.1.2.1 x.2 = c)).map
    fun x => x.1.2.1

/-- Forward all requests except decapsulation. In particular the simulator
never queries G on behalf of a decapsulation or an issued challenge. -/
def compile (enc : PK → M → R → C) (pk : Fin u → PK) (a : OracleComp O α) :
    List ((PK × M × S) × R) → List (Fin u × C × S) → OracleComp O α :=
  a.construct' (fun x _ _ => pure x) (fun i x _ next seen issued => match i,x,next with
    | .inl (.inl n),t,k =>
      OracleComp.lift (query (spec:=O) (.inl (.inl n)) t) >>= fun v => k v seen issued
    | .inl (.inr (.inl ())),((p,m),s),k =>
      OracleComp.lift (query (spec:=O) (.inl (.inr (.inl ()))) ((p,m),s)) >>=
        fun r => k r (((p,m,s),r)::seen) issued
    | .inl (.inr (.inr ())),x,k =>
      OracleComp.lift (query (spec:=O) (.inl (.inr (.inr ()))) x) >>= fun v => k v seen issued
    | .inr (.inl ()),i,k =>
      OracleComp.lift (query (spec:=O) (.inr (.inl ())) i) >>=
        fun v => k v seen ((i,v.1.1,v.1.2)::issued)
    | .inr (.inr ()),(i,c,s),k =>
      match (if (i,c,s) ∈ issued then none else findMessage enc (pk i) c s seen) with
      | none => k none seen issued
      | some m =>
        OracleComp.lift (query (spec:=O) (.inl (.inr (.inr ()))) ((pk i,m),c,s)) >>=
          fun y => k (some y) seen issued)
    (fun _ _ => failure)

/-- The compiled attack starts with empty public and challenge logs. -/
def passive (enc : PK → M → R → C) (A : Theorem8.Attack u PK M S C R K) :
    Theorem8.Attack u PK M S C R K :=
  fun pk => compile enc pk (A pk) [] []

variable (enc : PK → M → R → C) (pk : Fin u → PK)
  (seen : List ((PK × M × S) × R)) (issued : List (Fin u × C × S))

@[simp] theorem compile_pure (x : α) :
    compile (K:=K) enc pk (pure x) seen issued = pure x := rfl

@[simp] theorem compile_failure :
    compile (K:=K) (α:=α) enc pk failure seen issued = failure := rfl

@[simp] theorem compile_coin (n : ℕ) (t : unifSpec.domain n)
    (k : unifSpec.range n → OracleComp O α) :
    compile enc pk (liftM (query (spec:=O) (.inl (.inl n)) t) >>= k) seen issued =
      OracleComp.lift (query (spec:=O) (.inl (.inl n)) t) >>=
        fun v => compile enc pk (k v) seen issued := rfl

@[simp] theorem compile_g (p : PK) (m : M) (s : S) (k : R → OracleComp O α) :
    compile enc pk (liftM (query (spec:=O) (.inl (.inr (.inl ()))) ((p,m),s)) >>= k)
      seen issued =
      OracleComp.lift (query (spec:=O) (.inl (.inr (.inl ()))) ((p,m),s)) >>=
        fun r => compile enc pk (k r) (((p,m,s),r)::seen) issued := rfl

@[simp] theorem compile_h (x : (PK × M) × C × S) (k : K → OracleComp O α) :
    compile enc pk (liftM (query (spec:=O) (.inl (.inr (.inr ()))) x) >>= k)
      seen issued =
      OracleComp.lift (query (spec:=O) (.inl (.inr (.inr ()))) x) >>=
        fun v => compile enc pk (k v) seen issued := rfl

@[simp] theorem compile_challenge (i : Fin u) (k : (C × S) × K → OracleComp O α) :
    compile enc pk (liftM (query (spec:=O) (.inr (.inl ())) i) >>= k) seen issued =
      OracleComp.lift (query (spec:=O) (.inr (.inl ())) i) >>=
        fun v => compile enc pk (k v) seen ((i,v.1.1,v.1.2)::issued) := rfl

@[simp] theorem compile_decap (i : Fin u) (c : C) (s : S) (k : Option K → OracleComp O α) :
    compile enc pk (liftM (query (spec:=O) (.inr (.inr ())) (i,c,s)) >>= k) seen issued =
      match (if (i,c,s) ∈ issued then none else findMessage enc (pk i) c s seen) with
      | none => compile enc pk (k none) seen issued
      | some m =>
        OracleComp.lift (query (spec:=O) (.inl (.inr (.inr ()))) ((pk i,m),c,s)) >>=
          fun y => compile enc pk (k (some y)) seen issued := rfl

private def charge (w : ((ℕ ⊕ (Unit ⊕ Unit)) ⊕ (Unit ⊕ Unit)) → ℕ) :
    ((ℕ ⊕ (Unit ⊕ Unit)) ⊕ (Unit ⊕ Unit)) → ℕ
  | .inr (.inr ()) => w (.inl (.inr (.inr ())))
  | i => w i

private theorem compile_budget (a : OracleComp O α) (w) (q : ℕ) (h : Within (charge w) a q) :
    Within w (compile enc pk a seen issued) q := by
  induction a using OracleComp.inductionOn generalizing seen issued q with
  | pure | failure => trivial
  | query_bind i t k ih =>
    obtain ⟨hq,hk⟩ := h
    rcases i with (n | (⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩)
    · exact ⟨hq, fun y => ih y _ _ _ (hk y)⟩
    · rcases t with ⟨⟨p,m⟩,s⟩
      exact ⟨hq, fun r => ih r _ _ _ (hk r)⟩
    · exact ⟨hq, fun y => ih y _ _ _ (hk y)⟩
    · exact ⟨hq, fun v => ih v _ _ _ (hk v)⟩
    · rcases t with ⟨j,c,s⟩
      rw [compile_decap enc pk seen issued j c s k]
      split
      · exact (ih none _ _ _ (hk none)).mono (Nat.sub_le _ _)
      · exact ⟨hq, fun y => ih (some y) _ _ _ (hk _)⟩

private theorem free (a : OracleComp O α) : Within (charge dCost) a 0 := by
  induction a using OracleComp.inductionOn with
  | pure | failure => trivial
  | query_bind i t k ih =>
    rcases i with (n | (⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩) <;> exact ⟨le_rfl, ih⟩

/-- No decapsulation port is used. A public G call is forwarded once. -/
theorem passive_g_budget (A : Theorem8.Attack u PK M S C R K) (g : ℕ)
    (hg : ∀ p, Within gCost (A p) g) (p : Fin u → PK) :
    Within gCost (passive enc A p) g := by
  apply compile_budget
  have eq : charge gCost = gCost := by
    funext i
    rcases i with (n | (⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩) <;> rfl
  rw [eq]
  exact hg p

/-- Bounds hold on every path, including prefixes ending at failure. -/
theorem passive_budget (A : Theorem8.Attack u PK M S C R K) (g h d : ℕ)
    (hg : ∀ p, Within gCost (A p) g) (hf : ∀ p, Within fCost (A p) h)
    (hd : ∀ p, Within dCost (A p) d) (p : Fin u → PK) :
    Within (gCost + fCost) (passive enc A p) (g+h+d) ∧
    Within fCost (passive enc A p) (h+d) ∧ Within dCost (passive enc A p) 0 := by
  have fh : Within fCost (passive enc A p) (h+d) := by
    apply compile_budget
    have eq : charge fCost = fun i => fCost i + dCost i := by
      funext i
      rcases i with (n | (⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩) <;> rfl
    rw [eq]
    exact UEmbedSolver.within_add _ _ _ _ _ (hf p) (hd p)
  rw [Nat.add_assoc]
  exact ⟨UEmbedSolver.within_add _ _ _ _ _ (passive_g_budget enc A g hg p) fh,
    fh, compile_budget enc p [] [] _ _ _ (free _)⟩

end
end Frodo.Security.GHS.ClassicalExplicit
