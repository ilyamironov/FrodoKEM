import SecurityProofs.Quantum.RewindWork
import ControlAPI

/-!
The meter runs the existing readout, including the randomly chosen number of
iterations. Costs are in units supplied by the caller. No cost for an entire
monitor, CPA test, or success probability is an input to this interface.
-/
namespace Frodo.Security.QuantumPuncture.Rewind.Meter
open Public Public.Work RewindAmplify Frodo.Security.SHAKEMatrix
open private measure from SecurityProofs.Quantum.RewindIND
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

/-- Charges outside the coherent readout. The public setup is input to
the test. Its access costs include establishing the representation of T.
The costs of the challenge oracle's internal encryptions are external. -/
structure Front where
  publicInput : ℕ
  fallback : ℕ
  digestEntry : ℕ
  derivationEntry : ℕ
  finalEntry : ℕ
  message : ℕ
  salt : ℕ
  pad : ℕ
  key : ℕ
  leftRight : ℕ
  build : ℕ
  sampleIndex : ℕ
  finish : ℕ

def Front.slots (p : Front) (N : ℕ) :=
  N * (2 * p.message + p.leftRight + p.salt + p.pad + p.key)

def Front.total (p : Front) (u N pk X Y : ℕ) (mode : Mode) : ℕ :=
  p.publicInput + u * p.fallback + pk * p.digestEntry +
  X * p.derivationEntry + Y * p.finalEntry + p.slots N + p.build +
  (match mode with | .once => 0 | .amplified _ _ => p.sampleIndex) + p.finish

/-- A rate covers a gate and its adjoint. The two probe gates must
include local computation and all controlled arms. The candidate generator
and comparison scratch are cleaned after each flag write. -/
structure Rates where
  prepare : ℕ
  probePrepare : ℕ
  reference : ℕ
  generate : ℕ
  compare : ℕ
  flag : ℕ
  decision : ℕ
  hit : ℕ
  initial : ℕ

def Rates.probe (r : Rates) (k : ℕ) : ℕ :=
  r.probePrepare + r.reference + 2 * (r.generate + k * r.compare) + r.flag

def draws : Mode → ℕ
  | .once => 1
  | .amplified L _ => L

theorem draws_pos (mode : Mode) : 0 < draws mode := by
  cases mode with
  | once => exact Nat.zero_lt_one
  | amplified L pos => exact pos

/-- Price of a path with probe bound k. N slots are issued only once. -/
def limit (front : ℕ) (r : Rates) (t k : ℕ) (mode : Mode) : ℕ :=
  front + (2 * draws mode - 1) * (r.prepare + 2 * (t * r.probe k) + r.decision) +
    (draws mode - 1) * (r.hit + r.initial)

variable {I J M H : Type} [Fintype I] {msg : H → J → M} {t k : ℕ}

def pathTime (front : ℕ) (r : Rates) (P : Plan I J M) (j : ℕ) : ℕ :=
  front + charge (trace j)
    (price P r.prepare r.decision (fun p => r.probe p.cost) r.hit r.initial)

private theorem sum_le (xs : List (Probe I J M)) (f : ℕ → ℕ) (K : ℕ)
    (h : ∀ p ∈ xs, f p.cost ≤ K) : (xs.map (fun p => f p.cost)).sum ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ K]
    exact Nat.add_le_add (h p List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem time_le (front : ℕ) (r : Rates) (c : Control.Compiled I J M H msg t k)
    (mode : Mode) (j : Fin (draws mode)) :
    pathTime front r c.plan j.val ≤ limit front r t k mode := by
  have h : (c.plan.probes.map (fun p => r.probe p.cost)).sum ≤ t * r.probe k := by
    conv => rhs; lhs; rw [← c.length]
    refine sum_le _ r.probe _ ?_
    intro p hp
    have e := Nat.mul_le_mul_right r.compare (c.cost p hp)
    unfold Rates.probe
    omega
  unfold pathTime limit
  rw [Nat.add_assoc front]
  apply Nat.add_le_add_left
  refine (worst_case c.plan j r.prepare r.decision (fun p => r.probe p.cost)
    r.hit r.initial).trans ?_
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

theorem comparisons_le (c : Control.Compiled I J M H msg t k)
    (mode : Mode) (j : Fin (draws mode)) (inputs : List I) :
    (List.zipWith (fun v i => (v.probe.candidates i).card)
      ((trace j.val).flatMap (positions c.plan)) inputs).sum ≤
        (2 * draws mode - 1) * 2 * (t * k) := by
  refine (comparisons c.plan j.val inputs).trans ?_
  apply Nat.mul_le_mul (Nat.mul_le_mul_right 2 (by omega))
  have b := sum_le c.plan.probes id k c.cost
  rw [c.length] at b
  exact b

section
set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq

/-- A complete run conditional on the iteration draw. Its second projection
is the time charged to exactly the operations in the first projection. -/
def run (front : ℕ) (r : Rates) (P : Plan I J M) (m : J → M) (j : ℕ) : PMF Bool × ℕ :=
  let v := execute P m (trace j) (EuclideanSpace.single (none,P.initial) 1)
  (measure (Flag.hits (Fin (P.steps m).length) I) v (by simp [v]),
    pathTime front r P j)

def output (front : ℕ) (r : Rates) (P : Plan I J M) (m : J → M) : Mode → PMF Bool
  | .once => (run front r P m 0).1
  | .amplified L pos =>
    letI : NeZero L := ⟨pos.ne'⟩
    (flat (Fin L)).bind fun j => (run front r P m j.val).1

theorem erase (front : ℕ) (r : Rates) (P : Plan I J M) (m : J → M) (mode : Mode) :
    output front r P m mode = Public.readout P m mode := by
  cases mode with
  | once => rfl
  | amplified L pos =>
    let _ : NeZero L := ⟨pos.ne'⟩
    simp only [output, Public.readout]
    apply congrArg (flat (Fin L)).bind
    funext j
    simp only [run, execute_trace]

/-- Any implementation preparing the same initial vector suffices, even
for the amplified test, which runs the preparation in reverse as well. -/
theorem replace_preparation [Fintype J] [Fintype M] [Nonempty M] (P : Plan I J M) (V : Unitary I)
    (h : prepared V P.initial = P.input) (m : J → M) (mode : Mode) :
    Hybrid.win (Public.readout {P with U := V} m mode) =
      Hybrid.win (Public.readout P m mode) := by
  rw [readout_probability, readout_probability]
  change mode.score (find (P.steps m) (prepared V P.initial)) = _
  rw [h]

end

/-- Unconditional path bound. This is deliberately different from
the mean salt occupancy used in an advantage estimate. -/
theorem width_le {S : Type} [Fintype J] (s : J → S) :
    2 * occupancy (fun _ : J => ()) s ≤ 2 * Fintype.card J := by
  refine Nat.mul_le_mul_left _ (Finset.sup_le fun j _ => ?_)
  exact Finset.card_le_univ _

theorem limit_mono {k K : ℕ} (h : k ≤ K) (front t : ℕ) (r : Rates) (mode : Mode) :
    limit front r t k mode ≤ limit front r t K mode := by
  have e := Nat.mul_le_mul_right r.compare h
  have pr : r.probe k ≤ r.probe K := by unfold Rates.probe; omega
  unfold limit
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ pr)) _) _)) _) _

end
end Frodo.Security.QuantumPuncture.Rewind.Meter
