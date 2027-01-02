import JoinFrame
import JoinPrint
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

namespace Frame
open UniformCircuit.Routine.Streaming
open AddressWire.Binary.Framing (Symbol)
variable {X : ℕ → Type} {input : ∀ n, X n → List Bool}
    {xs : ∀ n, X n → List Symbol} {ys : ∀ n, X n → List Bool}
    (top : Script input 0 (fun i x _ => xs i x)) (bot : Script input 0 (fun i x _ => ys i x))

/-- Frame the outer schedule. Leave the final body stream unchanged. -/
def combine : Uniform input (fun i x =>
    (xs i x).flatMap AddressWire.Binary.Framing.bits ++ ys i x) :=
  let s := top.append (bot.recode (Sum.inr (α:=Bool)))
  let f := s.uniform.transduce AddressWire.Binary.Framing.split
  ⟨f.machine,f.time,f.polynomial,fun i x => by
    have h := f.generates i x
    change f.machine.emits i _ _ (AddressWire.Binary.Framing.split.stream ()
      (xs i x ++ (ys i x).map Sum.inr)) at h
    rw [AddressWire.Binary.Framing.split_ok,List.flatMap_append,
      AddressWire.Binary.Framing.literals] at h
    exact h⟩

theorem combine_time (i : ℕ) :
    (combine top bot).time i = (top.time i 0 + bot.time i 0)*4 := rfl

variable {out : ∀ n, X n → List Bool} (m : Uniform input out) (i : ℕ) (x : X i)
def elapsed := m.machine.states + m.time i
def reserve := MarkPrint.memory i (input i x).length (elapsed m i) + m.time i

theorem measured :
    let sim := m.machine.run i (input i x)
    let cfg := sim (m.time i)
    cfg.state = none ∧ cfg.output = out i x ∧ cfg.output.length ≤ m.time i ∧
    ∀ k ≤ m.time i, (sim k).space + cfg.output.length ≤ reserve m i x := by
  intro sim cfg
  obtain ⟨stop,emit⟩ := m.generates i x
  have len := (m.length i x)
  have cap : cfg.output.length ≤ m.time i := by rw [show cfg.output = out i x from emit]; exact len
  refine ⟨stop,emit,cap,fun k hk => Nat.add_le_add ?_ cap⟩
  refine (m.space_bound i x le_rfl hk).trans ?_
  unfold Uniform.space UniformCircuit.Machine.space MarkPrint.memory elapsed
  gcongr <;> omega

end Frame


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
