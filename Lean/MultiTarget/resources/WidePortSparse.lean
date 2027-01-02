import WidePortCost
import RoutePackedStep
import MatEmbed

namespace Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}

open Physical.RoutedGate Control.Structural Simulation RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Figure5LimitedEncoding (bits)
open MatrixOracle BitSparse BitSparse.Packed
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (w q k : ℕ) (le : d ≤ 2*q) (c : Coins p b) (T : Table p)

def layout := Extend.lift Wide.injective (frame cx w q (reserveSize p w q k) le)

def program (s : Step p w d) := Full.compile c (make cx w q k le s)

theorem scalar (s : Step p w d) (x : Label p w d) (hx : Physical.cost p w d x ≤ cap q + 1)
    (y : Label p w d) (hy : Physical.cost p w d y ≤ cap q + 1) :
    let E := layout cx w q k le
    ((program cx w q k le c s).run T) (E.pack (EuclideanSpace.single x 1)) (E.label y) =
      meaning w (PrivateCoins.eval c) T s (EuclideanSpace.single x 1) y := by
  intro E
  let L := frame cx w q (reserveSize p w q k) le
  exact (Full.along c T (make cx w q k le s) (L.pack (EuclideanSpace.single x 1))
    (E.pack (EuclideanSpace.single x 1)) (Extend.lift_at Wide.injective L _) (L.label y)).trans
      (BitSparse.Packed.scalar cx w q k le (PrivateCoins.eval c) T s x hx y hy)

theorem inverse_entry {I : Type} [Fintype I] (U : Unitary I) (x y : I) :
    U.symm (EuclideanSpace.single x 1) y = star (U (EuclideanSpace.single y 1) x) := by
  have eq := U.inner_map_map (EuclideanSpace.single y 1) (U.symm (EuclideanSpace.single x 1))
  rw [U.apply_symm_apply] at eq
  simpa [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] using eq.symm

theorem adjoint (s : Step p w d) (x : Label p w d) (hx : Physical.cost p w d x ≤ cap q + 1)
    (y : Label p w d) (hy : Physical.cost p w d y ≤ cap q + 1) :
    let E := layout cx w q k le
    ((program cx w q k le c s).inverse.run T) (E.pack (EuclideanSpace.single x 1)) (E.label y) =
      (meaning w (PrivateCoins.eval c) T s).symm (EuclideanSpace.single x 1) y := by
  intro E
  have eq := scalar cx w q k le c T s y hy x hx
  change (program cx w q k le c s).run T (E.pack (EuclideanSpace.single y 1)) (E.label x) = _ at eq
  rw [E.single] at eq
  change ((program cx w q k le c s).run T).symm _ _ = _
  rw [E.single,inverse_entry,inverse_entry,eq]

end
end Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse
