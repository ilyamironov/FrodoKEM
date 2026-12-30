import PhysSetup

/-! A first read has nonzero amplitude on each singly occupied database
when its answer distinguishes seeds. The off-diagonal coefficient of
the cell reflection suffices, using any second seed. -/
namespace Frodo.Security.SeedOnly.Assembly.Decision
open GHS5 QuantumDecapInstrument QuantumDecapInstrument.Sequence QuantumPuncture
open Rewind Rewind.ReplyLayer Transport
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000
set_option pp.maxSteps 600

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]
local notation "X" => D × M × S
local notation "I" => Z × QuantumChallengeCell.DB (D × M × S) R
local notation "A" => Code u c D M S R C M Z

open Figure5MeasuredCompiler (compressedRead_sum)
open private QuantumDecapInstrument.Sequence.update from SecurityProofs.Quantum.DecapCircuit
open QuantumExtract
section
variable {L : Type} [Fintype L] [LinearOrder L]

def singleRow (x : L) (r : R) := Function.update (fun _ : L => none) x (some r)

theorem singleRow_self (x : L) (r : R) : singleRow x r x = some r := Function.update_self ..

theorem off_diag_entry (r t : R) (ne : t ≠ r) :
    matrixEntry (decompress R) (some r) (some t) ≠ 0 := by
  have h : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [matrixEntry,decompress_apply,EuclideanSpace.inner_single_right,axis,empty,flat,
    Ne.symm ne,h]

theorem entry_stored (r : R) :
    matrixEntry (decompress R) (some r) none ≠ 0 := by
  have h : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [matrixEntry,decompress_apply,EuclideanSpace.inner_single_right,axis,empty,flat,h]

theorem entry_vacant : matrixEntry (decompress R) none none = 0 := by
  simp [matrixEntry,decompress_apply,EuclideanSpace.inner_single_right,axis,empty,flat]

theorem gRead_first [Nontrivial R] (P : Port L R Z) (ψ : State Z) (z : Z)
    (hz : ψ z ≠ 0) (off : ∀ z', z' ≠ z → ψ z' = 0)
    (inj : Function.Injective fun r => P.write r z) (r : R) :
    ∃ w, Frame.gRead P (QuantumChallengeCell.emptyInit ψ) (w,singleRow (P.address z) r) ≠ 0 := by
  obtain ⟨t,ne⟩ := exists_ne r
  refine ⟨P.write t z,?_⟩
  rw [Frame.gRead_apply,compressedRead_sum]
  dsimp only
  rw [P.fixed,singleRow_self]
  let d := singleRow (P.address z) r
  have read (o : Option R) :
      (∑ j : Option R, matrixEntry (decompress R) o j *
        QuantumChallengeCell.emptyInit ψ (((QuantumDecapInstrument.Sequence.update P o).symm (P.write t z)),Function.update d (P.address z) j)) =
        matrixEntry (decompress R) o none * ψ ((QuantumDecapInstrument.Sequence.update P o).symm (P.write t z)) := by
    rw [Finset.sum_eq_single none]
    · have h : Function.update d (P.address z) none = (fun _ => none) := by
        funext i
        by_cases hi : i=P.address z
        · subst i; exact Function.update_self ..
        · simp [Function.update_of_ne hi,d,singleRow]
      simp [QuantumChallengeCell.emptyInit,h]
    · intro j _ hj
      have h : Function.update d (P.address z) j ≠ (fun _ => none) := by
        intro h
        apply hj; simpa using congrFun h (P.address z)
      simp [QuantumChallengeCell.emptyInit,h]
    · simp
  dsimp [d] at read; simp only [read]
  rw [Finset.sum_eq_single (some t)]
  · change matrixEntry (decompress R) (some r) (some t) *
      (matrixEntry (decompress R) (some t) none * ψ ((P.write t).symm (P.write t z))) ≠ 0
    rw [Equiv.symm_apply_apply]
    exact mul_ne_zero (off_diag_entry r t ne) (mul_ne_zero (entry_stored t) hz)
  · rintro (_|r') _ h
    · simp [entry_vacant]
    · have e : (QuantumDecapInstrument.Sequence.update P (some r')).symm (P.write t z) ≠ z := by
        intro e
        exact h (congrArg some (inj ((P.write r').symm_apply_eq.mp e).symm))
      simp [off _ e]
  · simp


theorem gRead_off (P : Port L R Z) (ψ : State Z) (read : Z → Bool)
    (pr : ∀ y w, read (P.write y w) = read w)
    (off : ∀ w, read w = true → ψ w = 0)
    (w : Z) (d : QuantumChallengeCell.DB L R) (h : read w = true) :
    Frame.gRead P (QuantumChallengeCell.emptyInit ψ) (w,d) = 0 := by
  rw [Frame.gRead_apply, compressedRead_sum]
  have gone (o : Option R) : ψ ((QuantumDecapInstrument.Sequence.update P o).symm w) = 0 := by
    apply off
    cases o with
    | none => exact h
    | some y => simpa [QuantumDecapInstrument.Sequence.update,h] using
        (pr y ((P.write y).symm w)).symm
  simp [QuantumChallengeCell.emptyInit,gone]

theorem singleRow_off (x y : L) (r : R) (hx : x ≠ y) : singleRow y r x = none := by
  simp [singleRow,hx]

attribute [local instance 2000] Classical.typeDecidableEq
theorem work_hit {B Y : Type} (f : Port B Y Z) (key : B → Y)
    (φ : State (Z × QuantumChallengeCell.DB L R)) (w : Z) (d : QuantumChallengeCell.DB L R)
    (h : φ (w,d) ≠ 0) :
    ∃ w', Ports.work (fixedQuery f key) φ (w',d) ≠ 0 := by
  refine ⟨f.write (key (f.address w)) w,?_⟩
  rw [Ports.work_apply]
  change φ ((f.write (key (f.address (f.write (key (f.address w)) w)))).symm (f.write (key (f.address w)) w),d) ≠ 0
  rwa [f.fixed,Equiv.symm_apply_apply]

theorem work_off {B Y : Type} (f : Port B Y Z) (key : B → Y)
    (φ : State (Z × QuantumChallengeCell.DB L R)) (read : Z → Bool)
    (fr : ∀ y w, read (f.write y w) = read w)
    (off : ∀ w d, read w = true → φ (w,d) = 0)
    (w : Z) (d : QuantumChallengeCell.DB L R) (h : read w = true) :
    Ports.work (fixedQuery f key) φ (w,d) = 0 := by
  rw [Ports.work_apply]
  change φ ((f.write (key (f.address w))).symm w,d) = 0
  apply off
  simpa [h] using (fr (key (f.address w)) ((f.write (key (f.address w))).symm w)).symm
end
end
end Frodo.Security.SeedOnly.Assembly.Decision
