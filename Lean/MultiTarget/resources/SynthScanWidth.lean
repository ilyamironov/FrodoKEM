import SynthScan
import CoherentGuard

/-! The guarded instruction reuses the same dirty expansion word for
every forward and reverse lookup. The required word size is independent
of the number of slots and the spectator type. -/

namespace Frodo.Security.SeedOnly.UniformGate.SynthScan
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {m a u c : ℕ} {I : Type} [Fintype I]

theorem gather_width (s : I → Fin m → Seed p)
    (e : I → Fin m → Bits (rowBits p) → Bool) (is : List (Fin m)) :
    (gather (a:=a) s e is).width ≤ rowBits p := by
  induction is with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    rw [gather,Shared.Circuit.width]
    apply max_le ih
    simp [check,ask,Shared.Circuit.width]

variable [LinearOrder (Derive p)] [NeZero u] (cx : Address (Derive p) a)
  (keys : Fin u → Pub p) (A : Fin u → MatrixOracle.Matrix p)
  (dg : I → Fin u → Field p) (who : I → Fin u) (ct : I → Body p) (salt : I → Salt p)
  (rows : I → Rows p m)

theorem plan_width : (plan cx keys A dg who ct salt rows).width ≤ rowBits p := by
  have h := gather_width (a:=a) (seeds rows) (flags keys A dg who ct salt rows) (List.finRange m)
  exact max_le h (max_le (Nat.zero_le _) h)

end
end Frodo.Security.SeedOnly.UniformGate.SynthScan
