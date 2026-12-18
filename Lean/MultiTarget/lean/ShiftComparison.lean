import ShiftPublic
import ShiftClassical
import ShiftTransfer
import ShiftWorst
import EqualJoint

/-! One-shift specializations for the paper's budgets. The finite certificate
and scalar checks are separated from the hardness assumption for the named
one-column test. The seed embedding is constructive, not selected as advice.
The old frequency certificate and its gap never occur as hypotheses. -/
open Frodo GHS25.Selector.OneShift
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives Bytes)
open GHS25.Selector.Shift (Law)
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 10000
set_option warn.classDefReducibility false

namespace GHS25.Selector.OneShift
open Frodo.Security.SeedOnly.Wire

/-- For 640, the finite unshifted second moment improves on a union over
all users. The other profiles do not require this extra calculation. -/
def SecondCheck (p : Profile) : Prop :=
  p.level = .l640 → rareBound p (2^32) + second p (2^32) ≤ 31/32/2^113

theorem fresh_checked (p : Profile) {rows : Rows p} (num : Inputs p rows) (aux : SecondCheck p) :
    FreshMax p (2^32) (freshCeil p) := by
  apply freshMax_of_640
  intro lev
  have h := worst_of_second p (2^32) num.checked
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  obtain ⟨m, pos, major, bound⟩ := h
  exact ⟨m, pos, major, bound.trans (aux lev)⟩
end GHS25.Selector.OneShift

namespace Frodo.Security.Figure5Matching
open Figure5Profile Figure5Expansion
open Figure5CrossReject (decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open private Comparison.selected_cell from ClassicalComparison
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

/-- The computational column of the ROM comparison at 2^32 users. -/
theorem classicalCCA_oneShift_bits (p : Profile) (std : p.variant = .standard)
    {rows : Rows p} (num : Inputs p rows) {b : ℕ} (hb : b ≤ 2^96 + 3*2^64)
    (bg : Primitives) (A : MatrixOracle p × Setup p → Attacker p (2^32))
    (budget : ∀ w, Counted p (2^32) (2^64) b (fun z => A (w,z)))
    (hf : ∀ z pp, Within publicF (A z pp) (2^64)) (hd : ∀ z pp, Within decapsCost (A z pp) (2^64))
    (ok : gaussGame p (2^32) (2^64) (generatorPrimitives p bg) A none = 0)
    (hard : classicalOneShiftGap bg A budget (room p std)
      (gaussRows p (2^32) (2^64) (generatorPrimitives p bg) A) (2^64) (shiftLaw p) ≤ 1/2^33) :
    classicalResult p (2^32) (2^64) (generatorPrimitives p bg) A ok (Comparison.selected p).2 := by
  let base := generatorPrimitives p bg
  let tape := gaussRows p (2^32) (2^64) base A
  apply cca_joint_compact_cell p std _ _ base A (fun z => (budget z.1).within z.2) hf hd ok
    (Comparison.selected_cell p)
  have cost := weighted_oneShift bg A budget (room p std) tape (2^64) (by positivity) (GHS25.Selector.OneShift.profile p)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at cost
  have eq : (Comparison.selected p).1 = targetBits p := by
    cases lev : p.level <;> simp [Comparison.selected, targetBits, lev]
  rw [eq]
  exact cost.trans (mul_le_mul_of_nonneg_left
    (table_bound p num (classical_transfer_le p std b hb) (abs_nonneg _) hard) (by positivity))
end Frodo.Security.Figure5Matching

namespace Frodo.Security.SeedOnly.Wire
open Frodo.Algebraic Figure5Profile Figure5Expansion Figure5QuantumCPA Figure5MeasuredMulti
open QuantumPuncture Rewind
open GHS25.Selector.Shift.Frodo (matrixSetup)
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {H S : Type} [Fintype H] [Fintype S] [DecidableEq S]
    (μ : Law H) (h : H → Bytes 16 → S)
    (base : MatrixWorld p H S → Primitives)
    (gen : ∀ x z, Figure5Matching.design p (base x) z = x.2 (h x.1 z))
    [Fintype (Setup p (2^32))] (std : p.variant = .standard)
    {rows : Rows p} (num : Inputs p rows) (aux : SecondCheck p)
    {b : ℕ} (hb : b ≤ 2^96 + 3*2^64)
local notation "Ω" => matrixSetup μ S (Mat p.d p.n p.n)

include gen std num aux hb in
/-- Table 3 computational bound for an arbitrary public COR-CPA selector. -/
theorem publicMessage_oneShift_bits (s : MatrixWorld p H S → PublicMessageSelection p (2^32))
    (budget : ∀ x, CoherentAccess (s x).user.weights b)
    (hard : oneShiftGap μ h base (fun x => (s x).user.weights)
      (fun x => (s x).user.weight_valid) (shiftLaw p) ≤ 1/2^33) :
    (Ω).avg (fun x => publicSelFailMessage (base x) (s x)) ≤ (2:ℝ)^(-targetBits p) := by
  have bound := publicMessage_oneShift μ h base gen (GHS25.Selector.OneShift.profile p) s (room p std) budget
    (fresh_checked p num aux)
  rw [Nat.cast_pow, Nat.cast_ofNat] at bound
  exact (bound.trans (min_le_right _ _)).trans
    (table_bound p num (quantum_transfer_le p std b hb) (abs_nonneg _) hard)

variable {n : ℕ} {W : Type} [Fintype W] [LinearOrder (Derive p)]
    (A : MatrixWorld p H S → Table p → Parallel.Strategy p W n (2^32))
    (D : ℕ) (fit : ∀ x T pk, Parallel.Fits ((A x T).play pk) D (3*2^64) (2^64))
    (reads : ∀ x, SourceCounted (A x) b)
    (hard : oneShiftChooserGap μ h base A (2^64) D (3*2^64) (2^64) fit (shiftLaw p) ≤ 1/2^33)
local notation "tests" => publicJointCPA (Ω) base A (2^64) D (3*2^64) (2^64) fit

include gen std num aux hb reads hard in
theorem publicChooser_oneShift_bits :
    publicJointFail (Ω) base A (2^64) D (3*2^64) (2^64) fit ≤ (2:ℝ)^(-targetBits p) := by
  have bound := publicChooser_oneShift μ h base gen (GHS25.Selector.OneShift.profile p) A (2^64) D (3*2^64) (2^64) fit
    reads (room p std) (fresh_checked p num aux)
  rw [Nat.cast_pow, Nat.cast_ofNat] at bound
  exact (bound.trans (min_le_right _ _)).trans
    (table_bound p num (quantum_transfer_le p std b hb) (abs_nonneg _) hard)

include gen std num aux hb reads hard in
/-- Both nonvacuous QROM rows. At these larger query caps 640 still has
no nontrivial CCA comparison, irrespective of its selector bound. -/
theorem publicCCA_oneShift_bits :
    (p.level = .l976 → publicJointAdv (Ω) base A (2^64) ≤ EqualLimits.row tests 54.99 52.58) ∧
    (p.level = .l1344 → publicJointAdv (Ω) base A (2^64) ≤ EqualLimits.row tests 114.88 114.56) := by
  have rate := publicChooser_oneShift_bits μ h base gen std num aux hb A D fit reads hard
  constructor
  · intro lev
    apply (EqualLimits.joint976 (Ω) base A (2^64) D fit std le_rfl le_rfl lev).2
    simpa only [targetBits, lev] using rate
  · intro lev
    apply (EqualLimits.joint1344 (Ω) base A (2^64) D fit std le_rfl le_rfl lev).2
    simpa only [targetBits, lev] using rate
end Frodo.Security.SeedOnly.Wire
end
