import Selector.ForkSequence
import SecurityProofs.Quantum.RewindUnitary

/-!
Instantiate the two-query cache lemma at the G gate actually used by the
reversible GHS25 challenge monitor. The identity is pointwise for arbitrary
input amplitudes, with no distribution assumption on the compressed cells.
-/
namespace GHS25.Selector.Cache
open Frodo.Security
open Frodo.Security.QuantumPuncture.Rewind
open Frodo.Security.QuantumDecapInstrument
open GHS25.Selector.Multiplex
open private Sequence.update Sequence.fixed_inv from SecurityProofs.Quantum.DecapCircuit
open scoped Classical
noncomputable section
set_option maxHeartbeats 90000
open Figure5MeasuredCompiler (compressedRead compressedRead_sum)

variable {K X R V Z : Type} [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R]
  [Fintype Z] [Fintype V]

def forkPort (P : Sequence.Port X R Z) : Port X R Z where
  addr := P.address
  back i := (Sequence.update P i).symm
  retained := Sequence.fixed_inv P

/-- The fork fixes a classical equality instance on database addresses.
Use its norm theorem with the enumeration used by this compiler. -/
private def forkIso (P : Sequence.Port X R Z) :
    State (Z × DB X R) →ₗᵢ[ℂ] State (Z × DB X R) where
  toFun := compressedRead P
  map_add' v w := by
    ext ⟨h,d⟩
    simp only [PiLp.add_apply, compressedRead_sum, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext ⟨h,d⟩
    simp only [PiLp.smul_apply, compressedRead_sum, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm c]
  norm_map' v := by
    change ‖compressedRead P v‖ = ‖v‖
    unfold compressedRead Figure5MeasuredCompiler.changeDB MeasNoRecord.applyPort
    rw [Sparse.compressed_norm, LinearIsometryEquiv.norm_map, Sparse.compressed_norm]

def forkG (P : Sequence.Port X R Z) : Unitary (Z × DB X R) :=
  (forkIso P).toLinearIsometryEquiv rfl

theorem forkG_apply (P : Sequence.Port X R Z) (v : State (Z × DB X R)) :
    forkG P v = Frame.gRead P v := rfl

theorem fork_formula (P : Sequence.Port X R Z)
    (v : State (Z × DB X R)) (z : Z) (d : DB X R) :
    forkG P v (z,d) = readG (forkPort P)
      (QuantumExtract.matrixEntry (QuantumExtract.decompress R)) (fun a b => v (a,b)) z d := by
  rw [forkG_apply, Frame.gRead_apply, Figure5MeasuredCompiler.compressedRead_sum]
  rfl

/-- The actual fork gate occupies one G instruction of the logical circuit. -/
theorem fork_logical (K V : Type) [Fintype V] (P : Sequence.Port X R Z) :
    Logical K X R V (fun _ => forkG P) 0 1 :=
  Logical.read (forkPort P) (QuantumExtract.matrixEntry (QuantumExtract.decompress R))
    (forkG P) (fork_formula P)

/-- A single read costs no source-adversary query and exactly one simulated
G slot in the budget syntax. The embedding retains the cache for future
extractions. -/
theorem fork_read (P : Sequence.Port X R Z) :
    ∃ C : Budget.Table K R V → Unitary (Basis X R V Z),
      Budget.Monitor K R V C 0 1 ∧
      ∀ (T : Budget.Table K R V) (v : State (Z × DB X R)),
        C T (encoded (T ∘ Sum.inr) v) = encoded (T ∘ Sum.inr) (Frame.gRead P v) := by
  simp_rw [← forkG_apply]
  exact (fork_logical K V P).compile

private theorem first_generic (P : Port X R Z) (M : Option R → Option R → ℂ)
    (U : Unitary (Z × DB X R)) (law : ∀ v : State (Z × DB X R), ∀ z d,
        U v (z,d) = readG P M (fun a b => v (a,b)) z d) :
    ∃ C : Budget.Table K R V → Unitary (Basis X R V Z),
      Reversible C 1 ∧
      ∀ (T : Budget.Table K R V) (v : State (Z × DB X R)),
        (∀ z d, v (z,d) ≠ 0 → d (P.addr z) = none) →
        C T (encoded (T ∘ Sum.inr) v) = encoded (T ∘ Sum.inr) (U v) := by
  refine ⟨_, initialGate_cost (A:=K ⊕ R) (V:=V) Sum.inr P U, ?_⟩
  exact initialGate_correct Sum.inr P M U law

/-- On the first active G read, one can omit the erase. -/
theorem fork_first (P : Sequence.Port X R Z) :
    ∃ C : Budget.Table K R V → Unitary (Basis X R V Z),
      Reversible C 1 ∧
      ∀ (T : Budget.Table K R V) (v : State (Z × DB X R)),
        (∀ z d, v (z,d) ≠ 0 → d (P.address z) = none) →
        C T (encoded (T ∘ Sum.inr) v) = encoded (T ∘ Sum.inr) (Frame.gRead P v) := by
  simp_rw [← forkG_apply]
  exact first_generic (forkPort P) (QuantumExtract.matrixEntry (QuantumExtract.decompress R))
    (forkG P) (fork_formula P)

end
end GHS25.Selector.Cache
