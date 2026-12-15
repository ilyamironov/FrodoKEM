import Selector.ForkCache
import SecurityProofs.Quantum.RewindRotation

/-!
An implementation from logical monitor instructions, in the reference
frame with the public transcript fixed. The logical instructions do not
mention the additional cache register. The compiler produces a physical
circuit on the enlarged workspace and preserves the original readout.
-/
namespace GHS25.Selector.Cache
open GHS25.Selector.Multiplex GHS25.Selector.Budget
open Frodo.Security Frodo.Security.RewindAmplify
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

variable {K X R V Z J : Type} [LinearOrder X] [Fintype X] [Fintype R]
  [Fintype V] [Fintype J] [Fintype Z]

/-- Output amplitudes with database d use only input amplitudes at d. -/
def Preserves (U : Unitary (Z × DB X R)) : Prop :=
  ∀ (v w : State (Z × DB X R)) d, (∀ z, v (z,d) = w (z,d)) →
    ∀ z, U v (z,d) = U w (z,d)

theorem Preserves.lift {U : Unitary (Z × DB X R)} (h : Preserves U)
    (T : R → V) (v : State (Z × DB X R)) :
    publicG V U (encoded T v) = encoded T (U v) := by
  ext ⟨c,z,d⟩
  rw [publicG_apply, encoded_apply]
  by_cases eq : c = expansion T d
  · rw [h _ v d]
    · simp [embed, eq]
    · intro a
      change encoded T v (c,a,d) = _
      simp [encoded_apply, embed, eq]
  · rw [h _ 0 d]
    · simp [embed, eq]
    · intro a
      change encoded T v (c,a,d) = _
      simp [encoded_apply, embed, eq]

def liftedOracle {U : Table K R V → Unitary (Z × DB X R)} (o : Oracle U) :
    Oracle (fun T => publicG V (U T)) where
  addr p := o.addr p.2
  back p := o.back p.2
  fwd := block_local (fun _ : DB X V => U) (fun _ => o.addr) (fun _ => o.fwd)
  rev := by
    unfold publicG
    simp_rw [block_symm]
    exact block_local (fun _ : DB X V => fun T => (U T).symm)
      (fun _ => o.back) (fun _ => o.rev)

def splitLogical : ((J × Z) × DB X R) ≃ (J × (Z × DB X R)) :=
  Equiv.prodAssoc _ _ _

def splitCache : Basis X R V (J × Z) ≃ (J × Basis X R V Z) where
  toFun := fun ⟨c,⟨j,z⟩,d⟩ => (j,c,z,d)
  invFun := fun ⟨j,c,z,d⟩ => (c,(j,z),d)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem compiled_block (T : R → V) (F : J → Unitary (Z × DB X R))
    (C : J → Unitary (Basis X R V Z))
    (ok : ∀ j v, C j (encoded T v) = encoded T (F j v))
    (v : State ((J × Z) × DB X R)) :
    relabel splitCache (block C) (encoded T v) =
      encoded T (relabel splitLogical (block F) v) := by
  let w := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ splitLogical v
  let t := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ splitCache (encoded T v)
  ext ⟨c,⟨j,z⟩,d⟩
  have slices : row t j = encoded T (row w j) := by ext ⟨a,y,b⟩; rfl
  have ll : row (block C t) j = encoded T (F j (row w j)) := by
    rw [row_block, slices, ok]
  have rr : row (block F w) j = F j (row w j) := row_block _ _ _
  rw [← rr] at ll
  exact congrArg (fun u : State (Basis X R V Z) => u (c,z,d)) ll

/-- The source instructions concern a logical circuit before adjoining the
cache. Each public gate and each source oracle instruction keeps the
compressed database. A G port is specified by its two-sum action, as
verified for the fork's concrete gate in ForkG. -/
inductive Logical (K X R V : Type) [LinearOrder X] [Fintype X] [Fintype R]
    [Nonempty R] [Fintype V] :
    {Z : Type} → [Fintype Z] → (Table K R V → Unitary (Z × DB X R)) → ℕ → ℕ → Prop
  | fixed {Z : Type} [Fintype Z] (U : Unitary (Z × DB X R)) (h : Preserves U) :
      Logical K X R V (fun _ => U) 0 0
  | source {Z : Type} [Fintype Z] {U : Table K R V → Unitary (Z × DB X R)}
      (o : Oracle U) (h : ∀ T, Preserves (U T)) : Logical K X R V U 1 0
  | read {Z : Type} [Fintype Z] (P : Port X R Z) (M : Option R → Option R → ℂ)
      (U : Unitary (Z × DB X R))
      (formula : ∀ v : State (Z × DB X R), ∀ z d,
          U v (z,d) = readG P M (fun w b => v (w,b)) z d) :
      Logical K X R V (fun _ => U) 0 1
  | extract {J O Y : Type} [Fintype J] [Fintype O]
      (tag : J → X → R → V → Y) (target : J → Y)
      (out : J → Option X → Equiv.Perm O) :
      Logical K X R V (fun T => logicalGate (T ∘ Sum.inr) tag target out) 0 0
  | seq {Z : Type} [Fintype Z] {U W : Table K R V → Unitary (Z × DB X R)}
      {x y g h : ℕ} (l : Logical K X R V U x g) (r : Logical K X R V W y h) :
      Logical K X R V (fun T => (U T).trans (W T)) (x+y) (g+h)
  | branches {J Z : Type} [Fintype J] [Fintype Z]
      (F : J → Table K R V → Unitary (Z × DB X R))
      {xs gs : J → ℕ} {x g : ℕ} (a : ∀ j, Logical K X R V (F j) (xs j) (gs j))
      (hx : ∀ j, xs j ≤ x) (hg : ∀ j, gs j ≤ g) :
      Logical K X R V (fun T => relabel splitLogical (block (fun j => F j T))) x g

variable [Nonempty R] {U : Table K R V → Unitary (Z × DB X R)} {x g : ℕ}

/-- Structural compilation including superposed branches with distinct
XOF schedules. The initial amplitudes are arbitrary. -/
theorem Logical.compile (h : Logical K X R V U x g) :
    ∃ C : Table K R V → Unitary (Basis X R V Z),
      Monitor K R V C x g ∧ ∀ T v,
        C T (encoded (T ∘ Sum.inr) v) = encoded (T ∘ Sum.inr) (U T v) := by
  induction h with
  | fixed W ok => exact ⟨_, .publicGate (publicG V W), fun T v => ok.lift _ _⟩
  | @source _ _ W o ok =>
    exact ⟨_, .adversary (liftedOracle o), fun T v => (ok T).lift _ _⟩
  | read P M W law =>
    exact ⟨_, cachedGate_monitor P K W, cachedGate_correct Sum.inr P M W law⟩
  | extract tag target out =>
    exact ⟨_, record_budget K tag target out,
      fun T v => record_correct (T ∘ Sum.inr) tag target out v⟩
  | seq _ _ il ir =>
    obtain ⟨A,ha,ea⟩ := il
    obtain ⟨B,hb,eb⟩ := ir
    refine ⟨_, .seq ha hb, ?_⟩
    intro T v
    simp only [LinearIsometryEquiv.trans_apply, ea, eb]
  | @branches J Z _ _ F xs gs x g _ hx hg ih =>
    choose C hc ec using ih
    refine ⟨_, .reindex splitCache (.branches C hc hx hg), ?_⟩
    intro T v
    exact compiled_block (T ∘ Sum.inr) _ _ (fun j => ec j T) v

omit [Nonempty R] in
theorem encoded_single (T : R → V) (z : Z) :
    encoded T (prepared (LinearIsometryEquiv.refl ℂ _) (z,fun _ : X => (none : Option R))) =
    prepared (LinearIsometryEquiv.refl ℂ _) ((fun _ : X => (none : Option V)),z,
      fun _ : X => (none : Option R)) := by
  simp only [prepared, LinearIsometryEquiv.coe_refl, id_eq]
  ext ⟨c,a,d⟩
  have nil : expansion T (fun _ : X => none) = (fun _ => none) := rfl
  by_cases hd : d = fun _ => none
  · subst d
    by_cases hc : c = fun _ => none <;> simp [encoded_apply, embed, nil, hc]
  · simp [encoded_apply, embed, hd]

/-- Compilation from a zero database preserves readout on any logical event. -/
theorem Logical.readout (h : Logical K X R V U x g) (z : Z) (B : Finset (Z × DB X R)) :
    ∃ (C : Table K R V → Unitary (Basis X R V Z)) (i : Basis X R V Z)
      (E : Finset (Basis X R V Z)), Monitor K R V C x g ∧
      ∀ T, QROM.acceptMass B (prepared (U T) (z,fun _ => none)) =
        QROM.acceptMass E (prepared (C T) i) := by
  obtain ⟨C, cost, eq⟩ := h.compile
  refine ⟨C, (fun _ => none,z,fun _ => none), Finset.univ ×ˢ B, cost, ?_⟩
  intro T
  unfold prepared
  have e := encoded_single (X:=X) (T ∘ Sum.inr) z
  simp only [prepared, LinearIsometryEquiv.coe_refl, id_eq] at e
  rw [← e, eq, fork_mass]

end
end GHS25.Selector.Cache
