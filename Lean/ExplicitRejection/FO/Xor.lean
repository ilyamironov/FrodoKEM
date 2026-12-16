import FO.Compile

/-!
# One ordinary hash XOR per compiled hash gate

A probe is allowed to have a response-independent permutation (for example a
validity tag), and a different masked response on each address. We verify the
law needed by a one-query implementation and that the compiler preserves it.
Using a uniform scratch register makes the implementation exact on amplitudes.
-/
noncomputable section
open scoped Classical
namespace FO

variable {M R C W K I : Type}

/-- With scratch label `z`, postprocessing by the inverse of the old response
and the response at zero cancels all dependence on `z`. -/
def ValidAction (k0 : K) (hx : CoinXor K k0) (P : K → Equiv.Perm W) : Prop :=
  ∀ y z w, P (hx.act y z) ((P z).symm (P k0 w)) = P y w

/-- The action law holds for ordinary XOR. Pairwise commutativity of the
translations suffices in addition to the two `CoinXor` fields. -/
theorem CoinXor.valid (k0 : K) (hx : CoinXor K k0)
    (hc : ∀ x y z, hx.act x (hx.act y z) = hx.act y (hx.act x z)) :
    ValidAction k0 hx hx.act := by
  have symm (x y : K) : hx.act x y = hx.act y x := by
    simpa only [hx.init] using hc x y k0
  have assoc (x y z : K) : hx.act (hx.act x y) z = hx.act x (hx.act y z) := by
    rw [symm _ z, hc z x, symm z y]
  intro y z w
  rw [assoc, Equiv.apply_symm_apply, symm k0 w, hx.init]

/-- Fixed reversible encodings before and after the response cost no queries. -/
lemma ValidAction.wrap {k0 : K} {hx : CoinXor K k0} {P : K → Equiv.Perm W}
    (h : ValidAction k0 hx P) (b c : Equiv.Perm W) :
    ValidAction k0 hx (fun k => (b.trans (P k)).trans c) := by
  intro y z w
  simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, h y z]

/-- Untouched registers may be carried alongside the XOR target. -/
lemma ValidAction.pair {k0 : K} {hx : CoinXor K k0} {P : K → Equiv.Perm W}
    (h : ValidAction k0 hx P) (I : Type) :
    ValidAction k0 hx (fun k => (P k).prodCongr (Equiv.refl I)) := by
  rintro y z ⟨w,i⟩
  exact congrArg (fun w => (w,i)) (h y z w)

lemma valid_liftHash (k0 : K) (hx : CoinXor K k0) (a : Probe M K W)
    (h : ValidAction k0 hx a.act) : ValidAction k0 hx (liftHash (R:=R) a).act := by
  rintro y z ⟨r,d,w⟩
  exact congrArg (fun w => (r,d,w)) (h y z w)

private lemma hashD_apply (m0 : M) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W)
    (y : K) (r : R) (d : DB M R) (w : W) :
    (hashD m0 E c0 a).act y (r,d,w) =
      (r,d,if routeD E c0 d (a.addr w) = none then w else a.act (some y) w) := by
  change (r,d,(enabledD a).act (hitD E c0 y d (a.addr w)) w) = _
  unfold hitD
  split <;> rfl

private lemma hashD_symm (m0 : M) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W)
    (y : K) (r : R) (d : DB M R) (w : W) :
    ((hashD m0 E c0 a).act y).symm (r,d,w) =
      (r,d,if routeD E c0 d (a.addr w) = none then w else (a.act (some y)).symm w) := by
  change (r,d,((enabledD a).act (hitD E c0 y d (a.addr w))).symm w) = _
  unfold hitD
  split <;> rfl

lemma valid_hashD (k0 : K) (hx : CoinXor K k0) (m0 : M) (E : M → R → C) (c0 : C)
    (a : Probe C (Option K) W) (h : ValidAction k0 hx (fun k => a.act (some k))) :
    ValidAction k0 hx (hashD m0 E c0 a).act := by
  rintro y z ⟨r,d,w⟩
  by_cases he : routeD E c0 d (a.addr w) = none
  · simp only [hashD_apply, hashD_symm, ite_eq_left he]
  · simp only [hashD_apply, hashD_symm, ite_eq_right he, a.fixed, a.fixed_symm, h y z w]

section Compilation
variable [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [Fintype W]

theorem compile_valid (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (s : Program M R C K W)
    (hh : ∀ a, Gate.hash a ∈ s → ValidAction k0 hx a.act)
    (hd : ∀ a, Gate.decap a ∈ s → ValidAction k0 hx (fun k => a.act (some k))) :
    ∀ a, Passive.hash a ∈ compile r0 gx m0 E c0 s → ValidAction k0 hx a.act := by
  intro a ha
  obtain ⟨t,ht,ha⟩ := List.mem_flatMap.mp ha
  cases t with
  | localOp A h =>
    change Passive.hash a ∈ [Passive.localOp _ (onI_iso (row_iso h))] at ha
    simp at ha
  | coins b =>
    change Passive.hash a ∈ compileG r0 gx (fun x r => E x r = c0) b at ha
    simp [compileG] at ha
  | hash b =>
    change Passive.hash a ∈ compileH b at ha
    simp [compileH] at ha
    subst a
    exact valid_liftHash k0 hx b (hh b ht)
  | decap b =>
    change Passive.hash a ∈ compileD m0 E c0 b at ha
    simp [compileD] at ha
    subst a
    exact valid_hashD k0 hx m0 E c0 b (hd b ht)
end Compilation

/-- The only oracle-dependent action in the implementation XORs the response
into the first register while leaving the whole original workspace unchanged. -/
def ordinaryHash (k0 : K) (hx : CoinXor K k0) (addr : W → M) : Probe M K (K × W) where
  addr z := addr z.2
  act y := (hx.act y).prodCongr (Equiv.refl W)
  fixed _ _ := rfl

def hashBefore (a : Probe M K W) : Equiv.Perm (K × W) :=
  Equiv.prodCongrRight a.act

def hashAfter (k0 : K) (a : Probe M K W) : Equiv.Perm (K × W) :=
  Equiv.prodCongrRight fun z => (a.act k0).trans (a.act z).symm

def permute (e : Equiv.Perm I) (u : Vec I) : Vec I := fun i => u (e i)

lemma permute_iso [Fintype I] (e : Equiv.Perm I) : Iso (permute e) :=
  ⟨fun _ _ => rfl, fun u => Equiv.sum_comp e (fun i => (u i)^2)⟩

variable [Fintype K]

def uniformScratch (u : Vec W) : Vec (K × W) :=
  fun z => (Real.sqrt (Fintype.card K))⁻¹ * u z.2

lemma uniformScratch_mass [Nonempty K] [Fintype W] (u : Vec W) :
    mass (uniformScratch (K:=K) u) = mass u := by
  unfold mass
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniformScratch, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- A single ordinary XOR call in a fixed pair of basis permutations. No
measurement or reset is required, and the auxiliary register can be reused. -/
theorem readW_xor (k0 : K) (hx : CoinXor K k0) (a : Probe M K W)
    (h : ValidAction k0 hx a.act) (H : M → K) (u : Vec W) :
    permute (hashAfter k0 a) (readW (ordinaryHash k0 hx a.addr) H
      (permute (hashBefore a) (uniformScratch u))) = uniformScratch (readW a H u) := by
  funext ⟨z,w⟩
  change (Real.sqrt (Fintype.card K))⁻¹ *
      u (a.act (hx.act (H (a.addr ((a.act z).symm (a.act k0 w)))) z)
        ((a.act z).symm (a.act k0 w))) =
    (Real.sqrt (Fintype.card K))⁻¹ * u (a.act (H (a.addr w)) w)
  rw [a.fixed_symm, a.fixed, h]
end FO
