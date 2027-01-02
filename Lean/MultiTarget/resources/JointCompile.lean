import JointRaw
import ReserveTrace
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Store
variable {p : Profile} {w : ℕ} {I : Type} [Fintype I] (d : Store p w I)

def sharedTape : Shared.Circuit p I → List (Item (Reg p w))
  | .fixed U => [.fixed (Join.extend d.put d.inj U)]
  | @Shared.Circuit.lookup _ _ _ _ _ _ v enc => d.sharedCall v enc
  | .seq a b => sharedTape a ++ sharedTape b
  | .inverse a => Item.rev (sharedTape a)

def lower : Program p I → List (Item (Reg p w))
  | .block a => d.sharedTape a
  | @Program.lookup _ _ _ _ _ _ v enc => d.privateCall v enc
  | .seq a b => lower a ++ lower b
  | .inverse a => Item.rev (lower a)

variable {h : Tape p} {T : Table p} {q : Bool → Unitary (Reg p w)} (ok : Buses h T q)

include ok in
theorem shared_along (a : Shared.Circuit p I) :
    Along d.put (a.run T) (Item.eval q (d.sharedTape a)) := by
  induction a with
  | fixed U => exact extend_along d.put d.inj U
  | lookup v enc => exact shared_ok d ok v enc
  | seq a b ha hb =>
    rw [sharedTape,Item.eval_append]
    exact ha.then_gate hb
  | inverse a ih =>
    rw [sharedTape,Item.eval_rev _ ok.self]
    exact SynthTransport.adjoint ih

include ok in
theorem along (a : Program p I) :
    Along d.put (gate h T a) (Item.eval q (d.lower a)) := by
  induction a with
  | block a => exact d.shared_along ok a
  | lookup v enc => exact private_ok d ok v enc
  | seq a b ha hb =>
    rw [lower,Item.eval_append]
    exact ha.then_gate hb
  | inverse a ih =>
    rw [lower,Item.eval_rev _ ok.self]
    exact SynthTransport.adjoint ih

def twice (xs : List Bool) := xs.flatMap fun b => [b,b]

theorem twice_append (xs ys : List Bool) : twice (xs ++ ys) = twice xs ++ twice ys :=
  List.flatMap_append

theorem twice_reverse (xs : List Bool) : twice xs.reverse = (twice xs).reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, twice_append, ih, show x::xs = [x] ++ xs from rfl,twice_append,
      List.reverse_append]
    rfl

theorem trace_sharedTape (a : Shared.Circuit p I) :
    Item.calls (d.sharedTape a) = twice (traceC a) := by
  induction a with
  | fixed | lookup => rfl
  | seq a b ha hb => rw [sharedTape,Item.calls_append,ha,hb,traceC,twice_append]
  | inverse a ih => rw [sharedTape,Item.calls_rev,ih,traceC,twice_reverse]

theorem trace_lower (a : Program p I) : Item.calls (d.lower a) = twice (traceP a) := by
  induction a with
  | block a => exact d.trace_sharedTape a
  | lookup => rfl
  | seq a b ha hb => rw [lower,Item.calls_append,ha,hb,traceP,twice_append]
  | inverse a ih => rw [lower,Item.calls_rev,ih,traceP,twice_reverse]

theorem size_sharedTape (a : Shared.Circuit p I) :
    (d.sharedTape a).length = a.charge 5 1 := by
  induction a with
  | fixed | lookup => rfl
  | seq a b ha hb => rw [sharedTape,List.length_append,ha,hb,Shared.Circuit.charge]
  | inverse a ih => simp only [sharedTape,Item.rev,List.length_map,List.length_reverse,ih,
      Shared.Circuit.charge]

theorem size_lower (a : Program p I) : (d.lower a).length = a.weighted 5 5 1 := by
  induction a with
  | block a => exact d.size_sharedTape a
  | lookup => rfl
  | seq a b ha hb => rw [lower,List.length_append,ha,hb,Program.weighted]
  | inverse a ih => simp only [lower,Item.rev,List.length_map,List.length_reverse,ih,
      Program.weighted]
end Store


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
