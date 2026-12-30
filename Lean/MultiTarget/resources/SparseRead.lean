import Fused
import SecurityProofs.Quantum.SparsePort

/-!
# The compressed seed register of the public CPA tester

The visible state Z can include other registers. The compressed cell holds
only the seed. The prekey is supplied to seedPort by a separate function.
-/
namespace Frodo.Security.SeedOnly.SparseDB
open QuantumSparseStorage QuantumPuncture QuantumDecapInstrument.Sequence
open Figure5MeasuredCompiler Rewind
open private QuantumDecapInstrument.Sequence.update from SecurityProofs.Quantum.DecapCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000

variable {X R Z : Type} [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R] [Fintype Z]

/-- The dense and sorted-list representations are related by a change of
basis labels. The implementation starts empty and never enumerates X. -/
theorem table_norm (v : SparseKet X R Z) : ‖asTable v‖ = ‖v‖ := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((Equiv.refl Z).prodCongr (tableEquiv (X := X) (Y := R)).symm)
  exact e.norm_map v

def init (ψ : State Z) : SparseKet X R Z :=
  WithLp.toLp 2 fun ⟨z,r⟩ => if r = empty then ψ z else 0

theorem init_eq (ψ : State Z) :
    asTable (init (X := X) (R := R) ψ) = QuantumChallengeCell.emptyInit ψ := by
  ext ⟨z,d⟩
  have hh : encode d = empty ↔ d = fun _ => none := by
    constructor
    · intro h
      rw [← decode_encode d, h]
      rfl
    · rintro rfl
      exact encode_empty
  simp [init, asTable, QuantumChallengeCell.emptyInit, hh]

theorem init_supported (ψ : State Z) : supported 0 (init (X := X) (R := R) ψ) := by
  intro z r big
  have ne : r ≠ empty := by rintro rfl; exact Nat.lt_irrefl 0 big
  simp [init, ne]

/-- Reverse a port by reversing the addressed response permutation. -/
def reversePort (P : Port X R Z) : Port X R Z where
  address := P.address
  write y := (P.write y).symm
  fixed y z := by simpa using (P.fixed y ((P.write y).symm z)).symm

private theorem reverse_query (P : Port X R Z) :
    query (reversePort P) = (query P).symm := by
  have e : queryPerm (reversePort P) = (queryPerm P).symm := by
    ext ⟨z,d⟩ : 1
    change (QuantumDecapInstrument.Sequence.update (reversePort P) (d (P.address z)) z,d) =
      ((QuantumDecapInstrument.Sequence.update P (d (P.address z))).symm z,d)
    cases d (P.address z) <;> rfl
  rw [query, query, e, LinearIsometryEquiv.piLpCongrLeft_symm]

private theorem compressed_cancel (P : Port X R Z) (v : Ket X R Z) :
    compressedRead P (compressedRead (reversePort P) v) = v := by
  unfold compressedRead QuantumDecapInstrument.MeasNoRecord.applyPort
  rw [change_twice_ket, reverse_query, LinearIsometryEquiv.apply_symm_apply, change_twice_ket]

set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq

theorem read_eq (P : Port X R Z) (v : SparseKet X R Z) :
    asTable (sparseRead P v) = Frame.gRead P (asTable v) :=
  sparseRead_refines P v

theorem adjoint_eq (P : Port X R Z) (v : SparseKet X R Z) :
    asTable (sparseRead (reversePort P) v) = (Frame.gRead P).symm (asTable v) := by
  apply (Frame.gRead P).injective
  rw [LinearIsometryEquiv.apply_symm_apply, read_eq, Frame.gRead_apply, Frame.gRead_apply]
  exact compressed_cancel P _

theorem adjoint (P : Port X R Z) : sparseRead (reversePort P) = (sparseRead P).symm := by
  ext v ⟨z,r⟩
  have ht := read_eq P ((sparseRead P).symm v)
  rw [LinearIsometryEquiv.apply_symm_apply] at ht
  have same := (adjoint_eq P v).trans (congrArg (Frame.gRead P).symm ht)
  rw [LinearIsometryEquiv.symm_apply_apply] at same
  have h := congrArg (fun w : Ket X R Z => w (z,decode r)) same
  have hr : encode (decode r) = r := decode_injective (decode_encode _)
  simpa only [asTable, WithLp.equiv_symm_apply, PiLp.toLp_apply, hr] using h

theorem adjoint_supported (P : Port X R Z) (v : SparseKet X R Z) (q : ℕ)
    (hv : supported q v) : supported (q+1) ((sparseRead P).symm v) := by
  rw [← adjoint]
  exact sparseRead_supported _ _ _ hv
