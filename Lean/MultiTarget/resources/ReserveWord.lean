import ReserveTrace

/-! Normal forms for traces of programs using only one kind of lookup. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]

theorem trace_shared (a : Shared.Circuit p I) :
    traceC a = List.replicate a.queries false := by
  unfold Shared.Circuit.queries
  induction a with
  | fixed | lookup => rfl
  | seq a b ha hb =>
    rw [traceC,Shared.Circuit.charge,ha,hb,List.replicate_add]
  | inverse a ha =>
    rw [traceC,Shared.Circuit.charge,ha,List.reverse_replicate]

theorem trace_private (a : Program p I) (h : a.weighted 0 1 0 = 0) :
    traceP a = List.replicate (a.weighted 1 0 0) true := by
  induction a with
  | block a =>
    change a.queries = 0 at h
    rw [traceP,trace_shared,h,Program.weighted,Shared.Circuit.price]
    simp [Shared.classicalWork]
  | lookup => rfl
  | seq a b ha hb =>
    rw [Program.weighted] at h
    rw [traceP,Program.weighted,ha (by omega),hb (by omega),List.replicate_add]
  | inverse a ha =>
    rw [traceP,Program.weighted,ha h,List.reverse_replicate]

theorem trace_move (e : I ≃ K) (a : Program p I) :
    traceP (Free.move e a) = traceP a := by
  induction a with
  | block a =>
    rw [Free.move,traceP,traceP,trace_shared,trace_shared,
      Shared.Circuit.queries,Free.moveShared_cost]
    rfl
  | lookup => rfl
  | seq a b ha hb => rw [Free.move,traceP,traceP,ha,hb]
  | inverse a ha => rw [Free.move,traceP,traceP,ha]

theorem trace_reserve (Y : Type) [Fintype Y] (a : Program p I) :
    traceP (a.reserve Y) = traceP a := by
  induction a with
  | block a =>
    rw [Program.reserve,traceP,traceP,trace_shared,trace_shared,Shared.Circuit.reserve_queries]
  | lookup => rfl
  | seq a b ha hb => rw [Program.reserve,traceP,traceP,ha,hb]
  | inverse a ha => rw [Program.reserve,traceP,traceP,ha]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
