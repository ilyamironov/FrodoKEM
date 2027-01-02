import WideCommon
import WidePortTurnStep

/-! Address-preserving execution with the detector's workspace left
untouched. Both directions cover the extra occupied database entry. -/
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
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

namespace Common
open QuantumChallengeCell QuantumSparseStorage.SlotGates Physical
open WidePort.Sparse.Turn (plan)
open BitSparse.Packed (Step reserveSize meaning)
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (w q k l : ℕ) (le : d ≤ 2*q) {t : ℕ} (c : Coins p t) (T : Table p)

namespace Direct
def execute (s : Step p w d) := (plan w q k le c s).reserve (Bits (l+1))

theorem passive (s : Step p w d) :
    (execute w q k l le c s).queries = (plan w q k le c s).queries ∧
    (execute w q k l le c s).locals = (plan w q k le c s).locals :=
  ⟨Shared.Circuit.reserve_queries _ _,Shared.Circuit.reserve_locals _ _⟩

theorem scalar (ok : BitRecord.Select.Aligned cx) (s : Step p w d)
    (x : Label p w d) (hx : Physical.cost p w d x ≤ 2*(q+q)+1)
    (y : Label p w d) (hy : Physical.cost p w d y ≤ 2*(q+q)+1) :
    let E := layout cx w q (reserveSize p w q k) l le
    ((execute w q k l le c s).run T) (E.pack (EuclideanSpace.single x 1)) (E.label y) =
      meaning w (PrivateCoins.eval c) T s (EuclideanSpace.single x 1) y :=
  reserve_scalar cx w q k l le c T s _ x y
    (WidePort.Sparse.Turn.scalar cx w q k le c T ok s x hx y hy)

theorem adjoint (ok : BitRecord.Select.Aligned cx) (s : Step p w d) (x : Label p w d) (hx : Physical.cost p w d x ≤ 2*(q+q)+1)
    (y : Label p w d) (hy : Physical.cost p w d y ≤ 2*(q+q)+1) :
    let E := layout cx w q (reserveSize p w q k) l le
    ((execute w q k l le c s).run T).symm (E.pack (EuclideanSpace.single x 1)) (E.label y) =
      (meaning w (PrivateCoins.eval c) T s).symm (EuclideanSpace.single x 1) y := by
  intro E
  have eq := scalar cx w q k l le c T ok s y hy x hx
  change ((execute w q k l le c s).run T) (E.pack (EuclideanSpace.single y 1)) (E.label x) = _ at eq
  rw [E.single] at eq
  rw [E.single,WidePort.Sparse.inverse_entry,WidePort.Sparse.inverse_entry,eq]

end Direct
end Common

end
end Frodo.Security.SeedOnly.UniformGate.Wide
