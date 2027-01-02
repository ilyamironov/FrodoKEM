import DirectEventRead
import DirectEventPoly
import DirectEventTape

/-! The parsed gate tape is a clean XOR detector. Its inputs are the packed
history and the port bits, with no condition on any spectator registers.
The one output bit may also start in an arbitrary state. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open QuantumChallengeCell
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (V : View p u c) (m : Slot u c → Field p) (b : Field p)
open Hardware NormalForm.BitCircuit QuantumSparseStorage.Reversible
open PrivateCoins Assembly StructPort.Route
variable [NeZero u] (e : Physical.Entry p w) (i : Option ℕ) (ops : List (Opcode p))

def compileRead (u c n : ℕ) [NeZero u] (e : Physical.Entry p w) (i : Option ℕ)
    (ops : List (Opcode p)) : Device (network u c n e i ops).eval :=
  (single (prepare (u:=u) (c:=c) (n:=n) (k:=ops.length) e i)).prepend (lowerGates w u c ops)

def detect (u c n : ℕ) [NeZero u] (e : Physical.Entry p w) (i : Option ℕ)
    (ops : List (Opcode p)) := (compileRead u c n e i ops).tape p

theorem parsed (h : Tape p) (T : Table p) (g : G₁ p) (x : Physical.Label p w n) :
    let d := compileRead u c n e i ops
    let test := reference V m b (source u c T g ops w) [] i x
    ∀ (y : Register p d.space), (∀ j, y.2 (d.place.tmp j) = false) →
      y.2 ∘ d.place.src = packed (original V m b x) e x →
      ∀ s, gate h T (bootPos (detect u c n e i ops) d.positive) s
        (Hardware.add d.place.dst y (fun _ => decide test)) = s y := by
  intro d test y clean ready s
  have eq : (network u c n e i ops).eval (y.2 ∘ d.place.src) = fun _ => decide test := by
    rw [ready]
    funext j
    cases j
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact read_ok V m b T g _ _ _ _
  have z := d.run h T y clean s
  rw [eq] at z
  exact z

def inputCost (p : Profile) (w u c t : ℕ) :=
  widthBound p w u c t * (2*Record.checkCost p + 1)

def timeBudget (p : Profile) (w u c t : ℕ) :=
  78*inputCost p w u c t + gateBudget p w u c t + 78*inputCost p w u c t

def spaceBudget (p : Profile) (w u c n t : ℕ) :=
  (widthBound p w u c t + n * Physical.entryWidth p w) +
    (1 + ((3*inputCost p w u c t + 2) + (widthBound p w u c t + extraBudget p w u c t)))

omit [LinearOrder (Derive p)] in
theorem packed_bound {t : ℕ} (le : ops.length ≤ t) :
    layerCost (prepare (n:=n) (u:=u) (c:=c) (k:=ops.length) e i) ≤ inputCost p w u c t := by
  unfold layerCost
  refine le_trans (Finset.sum_le_sum (fun j _ =>
    show (clean (prepare (n:=n) (u:=u) (c:=c) (k:=ops.length) e i j)).gates ≤
      2*Record.checkCost p + 1 from ?_)) ?_
  · rw [clean_cost]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (prepare_size e i j)) _
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((small ..).trans (width_mono _ _ _ _ le))

omit [LinearOrder (Derive p)] in
theorem device_bounds {t : ℕ} (le : ops.length ≤ t) :
    (compileRead u c n e i ops).gates ≤ timeBudget p w u c t ∧
    (compileRead u c n e i ops).space ≤ spaceBudget p w u c n t := by
  have h := packed_bound (u:=u) (c:=c) (n:=n) e i ops le
  have r := bounds (w:=w) (u:=u) (c:=c) ops le
  have s := (small p w u c ops.length).trans (width_mono _ _ _ _ le)
  have p0 : Fintype.card (PortBit p w u c) ≤ widthBound p w u c t := by
    unfold widthBound CellSum
    conv_rhs => rw [Fintype.card_sum]
    exact Nat.le_add_right _ _
  have x0 : Fintype.card (Input p w u c n) ≤ widthBound p w u c t + n * Physical.entryWidth p w := by
    unfold Input
    rw [Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_le_add_right p0 _
  let F := prepare (n:=n) (u:=u) (c:=c) (k:=ops.length) e i
  have fb : (compileRead u c n e i ops).bits =
      3 * layerCost F + 2 + (Fintype.card (Cell p w u c ops.length) +
        (lowerGates w u c ops).bits) :=
    (Device.prepend_bits (single F) (lowerGates w u c ops)).trans
      (congrArg (· + (Fintype.card (Cell p w u c ops.length) +
        (lowerGates w u c ops).bits)) (single_bits F))
  rw [Device.space,fb]
  simp only [compileRead,Device.prepend_gates,single_gates,timeBudget,spaceBudget]
  exact ⟨Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h) r.1)
      (Nat.mul_le_mul_left _ h),
    Nat.add_le_add x0 (Nat.add_le_add_left (Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) (Nat.add_le_add s r.2)) _)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
