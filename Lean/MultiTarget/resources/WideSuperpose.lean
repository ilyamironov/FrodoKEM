import WideReadAll
import UniformBasis

/-! A coherent detector for every supported superposition. Applying the
inverse after filtering by the answer bit realizes the logical filter. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

namespace Coherent
open QuantumChallengeCell SparseDB QuantumSparseStorage.SlotGates
open WideRead.Board
variable {I J : Type} [Fintype I] [Fintype J] {wt : I → ℕ} {b : ℕ}

theorem support (E : Layout wt b J) (U : Unitary J) (test : I → Prop) (bit : J → Bool)
    (ok : ∀ x y, prepared U (E.label x) y ≠ 0 → (bit y = true ↔ test x)) :
    Detects E (Finset.univ.filter test) U (Finset.univ.filter fun y => bit y) := by
  apply BasisTest.correct
  intro x _ y hy
  have eq : prepared U (E.label x) = U (EuclideanSpace.single (E.label x) 1) := by
    unfold prepared
    apply congrArg U
    ext i
    simp
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ok x y (by rw [eq]; exact hy)

section
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {users widths : ℕ → ℕ} (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap]
    (v : Packet p (users j) cap) (T : Table p) (k : ℕ)
    (idx : Option ℕ) {t : ℕ} (c : Coins p t)

local notation "R" => Routed.Joint.programs a j cap v (PrivateCoins.eval c) T
local notation "W" => (widths j)
local notation "Q" => (a.uniform.time j)
local notation "U" => (users j)

theorem filter (base : Ietf.Primitives) :
    let E := WideRead.Board.frame W U cap Q k cx (R).fits
    let V := WideRead.Board.physical W U cap Q k v idx
      (Source.Adaptive.Readout.output a j v.1.keys) T (Source.Adaptive.Readout.output_le a j v.1.keys) c
    let hit := Finset.univ.filter (Control.Structural.test v.1.candidate (R).tree (R).height idx)
    let mark := Finset.univ.filter (fun y : Register p (WideRead.Board.width p W U cap Q k+1) =>
      y.2 (Fin.last _) = true)
    ∀ ψ, Within (Physical.cost p W (R).height) (2*(Q+Q)) ψ →
      V.symm (keep mark (V (E.pack ψ))) = E.pack (keep hit ψ) := by
  intro E V hit mark ψ hψ
  have detect : Detects E hit V mark :=
    support E V (Control.Structural.test v.1.candidate (R).tree (R).height idx)
      (fun y => y.2 (Fin.last _))
      (physical_column k idx (PrivateCoins.eval c) T cx a j cap v base c rfl)
  rw [detect ψ hψ,LinearIsometryEquiv.symm_apply_apply]

end
end Coherent

end
end Frodo.Security.SeedOnly.UniformGate.Wide
