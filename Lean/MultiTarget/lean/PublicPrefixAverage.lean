import CoherentAccess
import PublicPick
import PublicSlot
import PublicPrefixTrace
import SecurityProofs.GHSFrodo.Amplification
import SecurityProofs.Quantum.RewindIND

/-! From a single slot of the public prefix to the measured Figure 5 selector.
The slot, the challenge bit and all simulation tapes are independent of the
hidden key table. Mixing over them keeps a single prefix query budget. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5MeasuredMulti Figure5Expansion
open Figure5Matching Figure5MixtureSecurity QuantumPuncture
open SHAKEMatrix (flat)
open Frodo.KEM (Profile)
open GHSFrodo.Reprogram
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 800000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 5000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

section Averaging
variable {X V I Y : Type}

/-- A zero slot cap always abstains. -/
private theorem empty_mixture [Nonempty X] (q : ℕ) :
    Mixed (fun _ : X → V => 0) ((q : ℝ)^2) := by
  let A : GHSFrodo.Reprogram.Circuit X V Unit := {
    start := EuclideanSpace.single () 1
    unit := by simp
    address := fun _ _ => Classical.arbitrary X
    step := fun _ _ => LinearIsometryEquiv.refl ℂ _
    local_step := fun _ _ _ _ _ => rfl
    accept := ∅ }
  apply Realized.mixed
  exact ⟨Unit, inferInstance, A, fun _ => by simp [GHSFrodo.Reprogram.Circuit.prob, A, QROM.acceptMass]⟩

/-- Preserve the actual enumeration of each tape, including the one
used by avgTrial for function-valued tapes. -/
private theorem mixed_average [Nonempty X] (inst : Fintype Y) (F : (X → V) → Y → ℝ) {q : ℕ}
    (each : ∀ y, Mixed (fun T => F T y) ((q : ℝ)^2)) :
    Mixed (fun T => @DeferredSampling.mean Y inst (F T)) ((q : ℝ)^2) := by
  let _ := inst
  cases isEmpty_or_nonempty Y with
  | inl h =>
    have hz : (fun T => DeferredSampling.mean (F T)) = fun _ => 0 := by
      funext T
      simp [DeferredSampling.mean]
    rw [hz]
    exact empty_mixture _
  | inr h =>
    have mass : (∑ _ : Y, (Fintype.card Y : ℝ)⁻¹) = 1 := by
      simp [(Nat.cast_ne_zero (R := ℝ)).2 Fintype.card_ne_zero]
    refine Mixed.combine (fun _ : Y => (Fintype.card Y : ℝ)⁻¹) (fun _ => (q : ℝ)^2)
      (fun y T => F T y) (fun _ => by positivity) mass ?_ each ?_
    · rw [← Finset.sum_mul, mass, one_mul]
    · intro T
      rw [DeferredSampling.mean, ← Finset.mul_sum, div_eq_inv_mul]

variable [Fintype Y]

private theorem sum_average (S : Finset I) (f : I → Y → ℝ) :
    (∑ i ∈ S, DeferredSampling.mean (f i)) =
      DeferredSampling.mean (fun y => ∑ i ∈ S, f i y) := by
  unfold DeferredSampling.mean
  rw [← Finset.sum_div, Finset.sum_comm]

private theorem flat_average [Nonempty Y] (f : Y → ℝ) :
    mean (flat Y) f = DeferredSampling.mean f := Rewind.Public.uniform_mean f

private theorem fair_average (f : Bool → ℝ) :
    (1/2:ℝ) * (f true + f false) = DeferredSampling.mean f := by
  simp only [DeferredSampling.mean, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
  ring

end Averaging

open GHS25.Selector.Search in
private theorem slots_average {X I : Type} [Fintype X] [DecidableEq I] (t : Trace X)
    (Q : ℕ) (owner : X → Option I) (i : I) :
    userMass t Q owner i = DeferredSampling.mean (fun j : Fin Q =>
      ∑ x, if owner x = some i then address t j.val x else 0) := by
  unfold userMass DeferredSampling.mean
  rw [Finset.sum_comm (γ := Fin Q), Fintype.card_fin, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases h : owner x = some i
  · simp only [h, ↓reduceIte, selected]
    rw [Fin.sum_univ_eq_sum_range (fun j => address t j x)]
  · simp [h]

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W]
    [NeZero u] [LinearOrder (Derive p)]
    (base : Ietf.Primitives) (A : Table p → Parallel.Strategy p W n u)
    (c Q : ℕ)
local notation "J" => GHS5.Slot u c

private theorem trialWeight_slots (a : Parallel.Strategy p W n u) (b : Bool)
    (T : Table p) (pk : Fin u → Pub p) (g : G₁ p) (fb : Fin u → Field p)
    (k : Derive p → Field p) (f : F p) (v m : J → Field p) (s : J → Salt p) (i : Fin u) :
    trialWeight base a c Q b T pk g fb k f v m s i =
      DeferredSampling.mean (fun j : Fin Q => trialSlot base a c b T pk g fb k f v m s j.val i) := by
  unfold trialWeight trialSlot queryWeight querySlot
  exact slots_average (X := Derive p) _ Q _ i

private theorem pick_average (a : Parallel.Strategy p W n u) (T : Table p)
    (pk : Fin u → Pub p) (g : G₁ p) (fb : Fin u → Field p) (i : Fin u) :
    pick base a c Q T pk g fb i =
      DeferredSampling.mean (fun b => selWeight base a c Q b T pk g fb i) :=
  fair_average (fun b => selWeight base a c Q b T pk g fb i)

/-- A mixture of single-slot measurements reads the key-generation tag
at most as often as one forward prefix, even with a fair choice of bit. -/
theorem publicPick_coherentAccess {q : ℕ} (h : Counted A c q) :
    CoherentAccess (publicPick base A c Q) q := by
  intro pk D S
  simp only [selPublic, publicPick, pick_average, selWeight, avgTrial, flat_average,
    trialWeight_slots, sum_average]
  apply mixed_average
  intro fb
  apply mixed_average
  intro g
  apply mixed_average
  intro b
  apply mixed_average
  intro k
  apply mixed_average
  intro f
  apply mixed_average
  intro v
  apply mixed_average
  intro m
  apply mixed_average
  intro s
  apply mixed_average
  intro j
  exact (trialSlot_realized base A c b D pk g fb k f v m s j.val S h).mixed

end
end Frodo.Security.SeedOnly.Wire
