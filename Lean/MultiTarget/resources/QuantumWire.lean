import Clock
import Height
import WireLocal

/-!
Expose the plan of the concrete Figure 5 test. Replay the very same
public input, choices and ciphertexts with time and space counters.
-/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games Rewind Rewind.Meter
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 300000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 5600
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub Figure5QuantumCPA.inputFinite

/- The controller and the storage calculation enumerate their finite
basis in different ways. Transport the controller along uniqueness of
Fintype and check that this changes no test probabilities. -/
section
variable {J M S C I W H : Type} [Fintype J] {msg : H → J → M} {t : ℕ} {e : Fintype I}
  (f : Fintype I) (a : ∀ s : J → S, W → (J → C) →
      @Control.Compiled I J M H e msg t (2 * occupancy (fun _ : J => ()) s))

def reindex : ∀ s : J → S, W → (J → C) →
      @Control.Compiled I J M H f msg t (2 * occupancy (fun _ : J => ()) s) :=
  (Subsingleton.elim e f) ▸ a

theorem test_reindex :
    @Signed.testOf _ _ _ _ _ _ _ f _ _ _ (reindex f a) = @Signed.testOf _ _ _ _ _ _ _ e _ _ _ a := by
  have he : e = f := Subsingleton.elim _ _
  subst e
  rfl

abbrev denseEnum (D M S R Z : Type) [Fintype D] [Fintype M] [Fintype S] [Fintype R]
    [Fintype Z] (h : ℕ) : Fintype (Storage.Dense D M S R Z h) := inferInstance
end

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)] (base : Ietf.Primitives)
    (A : Table p → Parallel.Strategy p W n u) (c D Q d : ℕ) [NeZero c]
    (fit : ∀ T pk, Parallel.Fits ((A T).play pk) D Q d)
local notation "J" => GHS5.Slot u c
local notation "Msg" => Field p
local notation "Z" => Parallel.Work p W n
local notation "Coins" => Exchange.Coins (GHS5.Slot u c) (Field p) (Field p) (Salt p) (Body p)
local notation "Hidden" => (J → Field p) × (J → Seed p) × Bool

/-- Maximum over the source strategies for every public input, fixed
before the setup draw. A smaller certified upper bound can be used. -/
def observationBudget {X : Type} [Fintype X] (A : X → Table p → Parallel.Strategy p W n u) :=
  Finset.univ.sup fun z : X × Table p × (Fin u → Pub p) =>
    observationDepth ((A z.1 z.2.1).play z.2.2)

theorem observationBudget_bound {X : Type} [Fintype X]
    (A : X → Table p → Parallel.Strategy p W n u) (x : X) (T : Table p) (pk : Fin u → Pub p) :
    observes ((A x T).play pk) (observationBudget A) :=
  observes_of_depth _ (Finset.le_sup
    (f := fun z : X × Table p × (Fin u → Pub p) =>
      observationDepth ((A z.1 z.2.1).play z.2.2)) (Finset.mem_univ (x,T,pk)))

def planHeight (v : J → Rich p) :=
  let pubs : Fin u → Pub p := fun i => (v (i,0)).1
  let T := (v (0,0)).2.1
  Transport.height (emit (v (0,0)).2.2.1 (Parallel.compile ((A T).play pubs))
    (Hist.empty : History p u c))

def nativePlan (v : J → Rich p) :=
  let pubs : Fin u → Pub p := fun i => (v (i,0)).1
  let T := (v (0,0)).2.1
  let g := (v (0,0)).2.2.1
  let fb := fun i => (v (i,0)).2.2.2
  let dig := g ∘ pubs
  let enc := fun x => (pke p (primitives p base T)).encrypt (pubs (Function.invFun dig x))
  let t := (A T).play pubs
  let start : History p u c := Hist.empty
  let witness := cfg (u:=u) base c (Classical.arbitrary _,T,g)
  Transport.controller dig fb enc TwoMarks.pad (emit g (Parallel.compile t) start)
    ((A T).initial pubs) ((A T).unit pubs) (parallel_paired g t start)
    (parallel_bound witness t D Q d (fit T pubs))

def planAt (v : J → Rich p) :
    Meter.Controller J Msg Msg (Salt p) (Seed p) (Body p) Z Hidden Prod.fst
      (Q+d) (planHeight A c v) :=
  reindex (denseEnum Msg Msg (Salt p) (Seed p) Z (planHeight A c v))
    (nativePlan base A c D Q d fit v)

theorem test_planAt (v : J → Rich p) :
    @Signed.testOf _ _ _ _ _ _ _ (denseEnum Msg Msg (Salt p) (Seed p) Z (planHeight A c v)) _ _ _ (planAt base A c D Q d fit v) =
      tester base (A (v (0,0)).2.1) c D Q d (fit (v (0,0)).2.1) v :=
  test_reindex (denseEnum Msg Msg (Salt p) (Seed p) Z (planHeight A c v)) (nativePlan base A c D Q d fit v)

variable (X : Type) [Fintype X] (f : Front) (r : Rates) (aux b : ℕ)
  (obs : ∀ T pk, observes ((A T).play pk) b)

theorem plan_accounted (v : J → Rich p) :
    Accounted (planAt base A c D Q d fit v) X (Table p) (Fin u) (Pub p) f r aux
      (tester base (A (v (0,0)).2.1) c D Q d (fit (v (0,0)).2.1) v) := by
  rw [← test_planAt]
  exact signed_accounted (planAt base A c D Q d fit v) X (Table p) (Fin u) (Pub p) f r aux

include fit obs in
theorem plan_height_le (v : J → Rich p) : planHeight A c v ≤ b + 2*d :=
  records _ _ _ D Q d b (fit _ _) (obs _ _)

/-- Both bounds are independent of the public setup draw, the hidden
bit and all internal random choices. The source alphabet is Z. -/
abbrev RunCost (p : Profile) (W : Type) [Fintype W] (n u c t d b : ℕ)
    (X : Type) [Fintype X] (f : Front) (r : Rates) (aux : ℕ) (mode : Public.Mode) :=
  letI := denseEnum (Field p) (Field p) (Salt p) (Seed p) (Parallel.Work p W n) (b+2*d)
  Receipt (duration (Fin u) (GHS5.Slot u c) (Pub p) (Field p) (Field p) (Salt p) (Body p) t mode f r)
    (peak X (Table p) (Fin u) (GHS5.Slot u c) (Pub p) (Field p) (Field p) (Salt p) (Body p)
      (Storage.Dense (Field p) (Field p) (Salt p) (Seed p) (Parallel.Work p W n) (b+2*d)) t mode aux)

local notation "StateCPA" => (J → Rich p) × (J → Msg)

private def sampled {Idx S C B : Type} [Fintype Idx] [Fintype S] [Nonempty S]
    [Fintype C] [Nonempty C] (g : (Idx → S) → C → PMF B) : PMF B :=
  (flat (Idx → S)).bind fun s => (flat C).bind fun w => g s w

/-- The charged response to the one vector of challenge ciphertexts.
Work includes the earlier sampler, messages and oracle call interface. -/
def measuredGuess (obs : ∀ T pk, observes ((A T).play pk) b)
    (mode : Public.Mode) (st : StateCPA) (body : J → Body p) :
    PMF (RunCost p W n u c (Q+d) d b X f r aux mode) :=
  sampled fun (s : J → Salt p) (w : Coins) =>
    clock (planAt base A c D Q d fit st.1) X (Table p) (Fin u) (Pub p)
      f r aux s w body st.2 mode (plan_height_le A c D Q d fit b obs st.1)

def priced (obs : ∀ T pk, observes ((A T).play pk) b) (mode : Public.Mode) :
    Public.Adversary J (Plain p) Msg (Body p) StateCPA where
  choose := (resample (Signed.adversary (fun v : J → Rich p =>
    tester base (A (v (0,0)).2.1) c D Q d (fit (v (0,0)).2.1) v) mode)).choose
  guess st body :=
    (measuredGuess base A c D Q d fit X f r aux b obs mode st body).map Receipt.answer

theorem priced_eq (mode : Public.Mode) :
    priced base A c D Q d fit X f r aux b obs mode =
    resample (Signed.adversary (fun v : J → Rich p =>
      tester base (A (v (0,0)).2.1) c D Q d (fit (v (0,0)).2.1) v) mode) := by
  unfold priced measuredGuess sampled
  simp_rw [← test_planAt]
  simp only [PMF.map_bind, erase_clock, resample, Signed.adversary, Signed.testOf]

end
end Frodo.Security.SeedOnly.Wire
