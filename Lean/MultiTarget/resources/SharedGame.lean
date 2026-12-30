import SharedReadout
import QuantumJoint

/-!
# The same public Figure 5 test with oracle access

A simulator sees public keys, its own random tapes and challenge bodies.
The expansion table does not occur in its input type.
-/
namespace Frodo.Security.Shared
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion Figure5MeasuredMulti
open QuantumPuncture Rewind SeedOnly.Wire SHAKEMatrix
open Frodo.KEM (Profile)
open GHS25.Selector.Shift (Law)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxHeartbeats 120000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 5000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

abbrev Coins (p : Profile) (u c : ℕ) :=
  Exchange.Coins (GHS5.Slot u c) (Field p) (Field p) (Salt p) (Body p)

structure Input (p : Profile) (u c : ℕ) where
  keys : Fin u → Pub p
  digest : G₁ p
  fallback : Fin u → Field p
  salt : GHS5.Slot u c → Salt p
  aux : Coins p u c
  body : GHS5.Slot u c → Body p
  candidate : GHS5.Slot u c → Field p

variable {p : Profile} {u c n : ℕ} [NeZero u] [NeZero c]
  {I W : Type} [Fintype I] [Fintype W] [LinearOrder (Derive p)]
local notation "J" => GHS5.Slot u c
local notation "Test" => Signed.Test J (Field p) (Salt p) (Coins p u c) (Body p)

def select (v : J → Rich p) (s : J → Salt p) (w : Coins p u c)
    (body : J → Body p) (m : J → Field p) : Input p u c :=
  ⟨fun i => (v (i,0)).1, (v (0,0)).2.2.1, fun i => (v (i,0)).2.2.2, s,w,body,m⟩

variable (B : Input p u c → Monitor p I)

/-- The legacy game repeats T on the slots. Exactly one copy is used by
the interpreter. Only the projected input is used to construct the circuit. -/
def test (v : J → Rich p) : Test :=
  fun s w body m => (B (select v s w body m)).output (v (0,0)).2.1

variable (base : Ietf.Primitives) (A : Table p → Parallel.Strategy p W n u)
    (D Q d : ℕ) (fit : ∀ T pk, Parallel.Fits ((A T).play pk) D Q d)

/-- Verification condition only for the unamplified, conditional experiment.
In particular no hidden challenge bit is available to B. -/
def Implements : Prop :=
  ∀ (v : J → Rich p) s w body m,
    Hybrid.win (test B v s w body m .once) =
      Hybrid.win (publicTest base A c D Q d fit v s w body m .once)

omit [LinearOrder (Derive p)] in
private theorem from_plan {Y Idx M H S R C : Type} [Fintype Y] [Fintype Idx]
    {msg : H → Idx → M} {t : ℕ}
    (F : ∀ s : Idx → S, R → (Idx → C) →
      Control.Compiled Y Idx M H msg t (2 * occupancy (fun _ : Idx => ()) s))
    (b : Monitor p I) (T : Table p) (s : Idx → S) (w : R)
    (body : Idx → C) (m : Idx → M) (mode : Public.Mode)
    (target : Signed.Test Idx M S R C) (same : Signed.testOf F = target)
    (ok : Hybrid.win (b.output T .once) = Hybrid.win (target s w body m .once)) :
    b.output T mode = target s w body m mode := by
  subst target
  exact b.readout T (F s w body).plan m ok mode

theorem test_eq (ok : Implements B base A D Q d fit) :
    test B = publicTest base A c D Q d fit := by
  funext v s w body m mode
  exact @from_plan p I _ _ J (Field p)
    ((J → Field p) × (J → Seed p) × Bool) (Salt p) (Coins p u c) (Body p)
    (denseEnum (Field p) (Field p) (Salt p) (Seed p) (Parallel.Work p W n) (planHeight A c v))
    _ Prod.fst (Q+d) (planAt base A c D Q d fit v)
    (B (select v s w body m)) (v (0,0)).2.1 s w body m mode
    (publicTest base A c D Q d fit v) (test_planAt base A c D Q d fit v)
    (ok v s w body m)

def branch (mode : Public.Mode) (b : Bool) : ℝ :=
  Hybrid.win (Public.branch (plainKeys p base u c) (plainEnc p base)
    (resample (Signed.adversary (test B) mode)) b)

theorem branch_eq (ok : Implements B base A D Q d fit) (mode : Public.Mode) (b : Bool) :
    branch B base mode b = publicCPABranch base A c D Q d fit mode b := by
  unfold branch
  rw [test_eq B base A D Q d fit ok]
  rfl

/-- The uniform caps are fixed before sampling any input. -/
structure Bounds (q l width : ℕ) : Prop where
  queries : ∀ z, (B z).code.queries ≤ q
  locals : ∀ z, (B z).code.locals ≤ l
  size : Storage.bits I ≤ width

omit [NeZero u] [NeZero c] [LinearOrder (Derive p)] in
theorem account {q l width : ℕ} (h : Bounds B q l width)
    (z : Input p u c) (mode : Public.Mode) (j : Fin (Meter.draws mode))
    (xp lp scratch : ℕ) :
    ((B z).execute j).queries ≤ (2 * Meter.draws mode - 1) * q ∧
    ((B z).execute j).charge xp lp ≤ work (Meter.draws mode) q l xp lp ∧
    Nonempty (I ↪ (Fin (space width scratch - scratch) → Bool)) :=
  Monitor.resources _ (h.queries z) (h.locals z) h.size mode j xp lp scratch

section Joint
variable {X : Type} [Fintype X] (μ : Law X) (setup : X → Ietf.Primitives)
    (source : X → Table p → Parallel.Strategy p W n u)
    (fits : ∀ x T pk, Parallel.Fits ((source x T).play pk) D Q d)
    (build : X → Input p u c → Monitor p I)

def joint (mode : Public.Mode) :=
  |μ.avg fun x => branch (build x) (setup x) mode true - branch (build x) (setup x) mode false|

theorem joint_eq (ok : ∀ x, Implements (build x) (setup x) (source x) D Q d (fits x)) :
    joint μ setup build = publicJointCPA μ setup source c D Q d fits := by
  funext mode
  simp only [joint, publicJointCPA, publicDifference,
    fun x => branch_eq (build x) (setup x) (source x) D Q d (fits x) (ok x)]

end Joint
end
end Frodo.Security.Shared
