import CoherentGuard
import WideTurn

/-! One borrowed row per whole step. No guard is applied to the table
itself. The same word is reused for any number of lookups. -/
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

theorem fits_gate {r : ℕ} (g : Op p r) :
    (WidePort.Full.lower c g).width ≤ rowBits p := by
  cases g with
  | localGate g =>
    have h := (WidePort.Full.per_gate c (.localGate g)).1
    rw [Shared.Circuit.width_free _ h]
    exact Nat.zero_le _
  | shared => exact le_rfl
  | _ => exact Nat.zero_le _

theorem fits_list {r : ℕ} (xs : List (Op p r)) :
    (WidePort.Full.compile c xs).width ≤ rowBits p := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons g gs ih => exact max_le (fits_gate c g) ih

theorem fits_plan (s : Step p w d) :
    (plan w q k le c s).width ≤ rowBits p := by
  unfold plan
  cases s.query
  · exact fits_list c _
  · exact max_le (fits_list c _) (max_le (Nat.zero_le _) (max_le (fits_list c _) (Nat.zero_le _)))

theorem width_fit (s : Step p w d) :
    (execute w q k l le c s).width ≤ rowBits p := by
  rw [execute,Shared.Circuit.width_reserve]
  exact fits_plan w q k le c s

def guarded (s : Step p w d) :=
  (execute w q k l le c s).control (rowBits p) (width_fit w q k l le c s)

theorem guarded_run (s : Step p w d) :
    (guarded w q k l le c s).run T =
      act (fun x : Bool × QROM.Word (rowBits p) =>
        if x.1 then (execute w q k l le c s).run T else LinearIsometryEquiv.refl ℂ _) :=
  Shared.Circuit.control_run _ _ _ _

theorem guarded_queries (s : Step p w d) :
    (guarded w q k l le c s).queries = 2*(plan w q k le c s).queries :=
  (Shared.Circuit.control_queries _ _ _).trans (congrArg (2 * ·) (passive w q k l le c s).1)

end Direct
end Common
end
end Frodo.Security.SeedOnly.UniformGate.Wide
