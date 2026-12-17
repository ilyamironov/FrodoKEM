import Branch
import SecurityProofs.Quantum.ChallengeCell

/-! Transform a measured, secret-dependent reply into a marked unitary query,
    a measured outcome and a public reset of a single reusable register. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Branch
open scoped Classical
open QuantumChallengeCell
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

variable {I J M Y H : Type} [Fintype I] [Fintype M] {msg : H → J → M}

def put (a : M) (ψ : State I) : State (M × I) :=
  WithLp.toLp 2 fun i => if i.1 = a then ψ i.2 else 0

theorem put_norm (a : M) (ψ : State I) : ‖put a ψ‖ = ‖ψ‖ := by
  have sq : ‖put a ψ‖^2 = ‖ψ‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : M × I => ℂ), PiLp.norm_sq_eq_of_L2 (fun _ : I => ℂ),
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp [put]
    · intro b _ ne
      simp [put,ne]
    · simp
  simpa using congrArg Real.sqrt sq

private def large (M : Type) [Fintype M] (U : Unitary I) : Unitary (M × I) :=
  act fun _ => U

private theorem large_put (U : Unitary I) (a : M) (ψ : State I) :
    large M U (put a ψ) = put a (U ψ) := by
  ext ⟨b,i⟩
  rw [large,act_apply]
  let v : State I := (WithLp.equiv 2 _).symm fun j => put a ψ (b,j)
  change U v i = _
  by_cases eq : b = a
  · have hv : v = ψ := by ext j; simp [v,put,eq]
    simp [hv, put, eq]
  · have hv : v = 0 := by ext j; simp [v,put,eq]
    simp [hv, put, eq]

private def liftProbe (q : Probe I J M) : Probe (M × I) J M where
  prepare := large M q.prepare
  reference := large M q.reference
  candidates i := q.candidates i.2
  cost := q.cost
  bound i := q.bound i.2

private theorem liftSame (q : Probe I J M) (U : H → Unitary I)
    (same : ∀ h ψ, q.reference (keep (q.layer (msg h)).marked ψ) =
      U h (keep (q.layer (msg h)).marked ψ)) (h : H) (v : State (M × I)) :
    (liftProbe q).reference (keep ((liftProbe q).layer (msg h)).marked v) =
      large M (U h) (keep ((liftProbe q).layer (msg h)).marked v) := by
  ext ⟨b,i⟩
  let w : State I := WithLp.toLp 2 fun j => v (b,j)
  have eq : ((WithLp.equiv 2 _).symm fun j =>
      keep ((liftProbe q).layer (msg h)).marked v (b,j) : State I) =
      keep (q.layer (msg h)).marked w := by
    ext j
    simp [w,keep,Probe.layer,liftProbe]
  change large M q.reference _ (b,i) = _
  rw [large,large,act_apply,act_apply,eq,same]

private def switch (I : Type) [Fintype I] (a b : M) : Unitary (M × I) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ((Equiv.swap a b).prodCongr (Equiv.refl I))

private theorem switch_put (a b : M) (ψ : State I) :
    switch I a b (put a ψ) = put b ψ := by
  ext ⟨m,i⟩
  change put a ψ ((Equiv.swap a b).symm m, i) = _
  have eq : (Equiv.swap a b).symm m = a ↔ m = b := by
    rw [Equiv.symm_apply_eq,Equiv.swap_apply_left]
  simp only [put,PiLp.toLp_apply,eq]

private def request (I : Type) [Fintype I] (cand : Finset (J × M)) (blank ref : M) :
    Probe (M × I) J M where
  prepare := LinearIsometryEquiv.refl ℂ _
  reference := switch I blank ref
  candidates _ := cand
  cost := cand.card
  bound _ := le_rfl

private theorem request_same (I : Type) [Fintype I] (cand : Finset (J × M)) (blank ref : M)
    (key : H → M) (same : ∀ h, ¬(∃ a ∈ cand, msg h a.1 = a.2) → key h = ref)
    (h : H) (v : State (M × I)) :
    (request I cand blank ref).reference
        (keep ((request I cand blank ref).layer (msg h)).marked v) =
      switch I blank (key h) (keep ((request I cand blank ref).layer (msg h)).marked v) := by
  by_cases hit : ∃ a ∈ cand, msg h a.1 = a.2
  · have all : keep ((request I cand blank ref).layer (msg h)).marked v = 0 := by
      ext x
      simp [keep,Probe.layer,request,hit]
    rw [all,map_zero,map_zero]
  · rw [same h hit]
    rfl

def Tree.lower (t : Tree I J M Y H msg) (blank : M) :
    Control.Tree (M × I) J M (Y ⊕ M) H msg :=
  match t with
  | .done E => .done ({blank} ×ˢ E)
  | .gate U t => .gate (large M U) (t.lower blank)
  | .split f t => .split (fun i => .inl (f i.2)) fun
    | .inl y => (t y).lower blank
    | .inr _ => .done ∅
  | .probe q V same t =>
    .probe (liftProbe q) (fun h => large M (V h)) (liftSame q V same) (t.lower blank)
  | .ask cand ref key same t =>
    .probe (request I cand blank ref) (fun h => switch I blank (key h))
      (request_same I cand blank ref key same) (.split (fun i => .inr i.1) fun
        | .inl _ => .done ∅
        | .inr a => .gate (switch I a blank) ((t a).lower blank))

theorem Tree.lower_fits (t : Tree I J M Y H msg) (blank : M) {n q k : ℕ}
    (fit : t.Fits n q k) : (t.lower blank).Fits n q k := by
  induction t generalizing n q with
  | done => trivial
  | gate U t ih => exact ih fit
  | split f t ih =>
    simp only [Tree.lower,Control.Tree.Fits]
    refine ⟨fit.1, ?_⟩
    rintro (y|a)
    · exact ih y (fit.2 y)
    · trivial
  | probe p U h t ih => exact ⟨fit.1,fit.2.1,ih fit.2.2⟩
  | ask cand ref key same t ih =>
    simp only [Tree.lower,Control.Tree.Fits]
    refine ⟨fit.2.1,fit.2.2.1,fit.1,?_⟩
    rintro (y|a)
    · trivial
    · exact ih a (fit.2.2.2 a)

variable [Fintype Y]

private theorem lift_cut (f : I → Y) (y : Y) (a : M) (ψ : State I) :
    Control.cut (fun i : M × I => Sum.inl (β := M) (f i.2)) (.inl y) (put a ψ) =
      put a (Control.cut f y ψ) := by
  ext ⟨b,i⟩
  by_cases e : f i = y <;> simp [Control.cut,put,e]

private theorem read_cut (a b : M) (ψ : State I) :
    Control.cut (fun i : M × I => Sum.inr (α := Y) i.1) (.inr b) (put a ψ) =
      if b = a then put a ψ else 0 := by
  ext ⟨c,i⟩
  by_cases eq : c = b
  · subst c
    by_cases h : b = a <;> simp [put,Control.cut,h]
  · by_cases h : b = a
    · subst b
      simp [put,Control.cut,eq]
    · simp [put,Control.cut,eq,h]

private theorem zero (t : Control.Tree I J M Y H msg) (h : H) : t.score h 0 = 0 := by
  induction t with
  | done => simp [Control.Tree.score,QROM.acceptMass]
  | gate _ _ ih | probe _ _ _ _ ih => simp [Control.Tree.score,ih]
  | split f t ih =>
    have e (y : Y) : Control.cut f y 0 = 0 := by ext; simp [Control.cut]
    simp [Control.Tree.score,e,ih]

theorem Tree.lower_score (t : Tree I J M Y H msg) (blank : M) (h : H) (ψ : State I) :
    (t.lower blank).score h (put blank ψ) = t.score h ψ := by
  induction t generalizing ψ with
  | done E =>
    simp [lower,Control.Tree.score,score,QROM.acceptMass,put]
  | gate U t ih =>
    rw [lower,Control.Tree.score,score,large_put,ih]
  | probe p V same t ih =>
    rw [lower,Control.Tree.score,score]
    change (t.lower blank).score h (large M (V h) (large M p.prepare (put blank ψ))) = _
    rw [large_put,large_put,ih]
  | split f t ih =>
    simp only [lower,Control.Tree.score,Fintype.sum_sum_type,score,lift_cut,ih]
    simp [QROM.acceptMass]
  | ask cand ref key same t ih =>
    rw [lower,Control.Tree.score,score]
    have prep : (request I cand blank ref).prepare (put blank ψ) = put blank ψ := rfl
    simp only [prep,switch_put,Control.Tree.score,
      Fintype.sum_sum_type,read_cut (Y := Y)]
    simp only [QROM.acceptMass,Finset.sum_empty,Finset.sum_const_zero,zero_add]
    rw [Finset.sum_eq_single (key h)]
    · rw [ite_eq_left rfl,switch_put,ih]
    · intro b _ ne
      rw [ite_eq_right ne,map_zero,zero]
    · simp
end
end Frodo.Security.QuantumPuncture.Rewind.Branch
