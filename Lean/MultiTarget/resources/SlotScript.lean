import SlotCore
import JoinParse

/-! Twenty-five slot printers suffice to generate the entire elementary
listing, including the raw bus calls and the leading selection circuit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Slot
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
set_option maxHeartbeats 65000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open UniformCircuit.Routine.Streaming
open AddressWire.Factory (Block)
open AddressWire.Binary (encode_append)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool Join.tags Flat.code

structure Blocks where
  gates : Fin 25 → ∀ i, Packet p (users i) (caps i) → Block p (width a sz i)
  emit : ∀ k, Script In 0 (fun i z _ => AddressWire.Binary.encode (gates k i z))

variable (b : Blocks a sz)

def pieces (j : ℕ) (z : Packet p (users j) (caps j)) (n : ℕ) : Block p (width a sz j) :=
  if hk : n < 25 then b.gates ⟨n,hk⟩ j z else []

def pieceScript (n : ℕ) : Script In 0 (fun i z _ => AddressWire.Binary.encode (pieces a sz b i z n)) :=
  if hn : n < 25 then
    (b.emit ⟨n,hn⟩).congr (by intro i z r _; rw [pieces,dite_eq_left hn])
  else
    (Script.fixed (input:=In) (d:=0) ([] : List Bool)).congr
      (by intro i z r _; rw [pieces,dite_eq_right hn]; rfl)

def tailScript (n : ℕ) (bs : List Bool) : Script In 0
    (fun i z _ => AddressWire.Binary.encode (splice (pieces a sz b i z) n bs)) := by
  induction bs generalizing n with
  | nil => exact pieceScript a sz b n
  | cons tag bs ih =>
    exact ((pieceScript a sz b n).append
      ((Script.fixed (input:=In) (d:=0) [false,tag]).append (ih (n+1)))).congr (by
        intro i z r _
        rw [splice,encode_append,encode_append]
        cases tag <;> rfl)

attribute [local irreducible] tailScript pieces pieceScript

def code (j : ℕ) (z : Packet p (users j) (caps j)) : Block p (width a sz j) :=
  Flat.code a sz j z ++ splice (pieces a sz b j z) 0 tags

def script : Script In 0 (fun i z _ => AddressWire.Binary.encode (code a sz b i z)) :=
  ((Flat.script a sz).append (tailScript a sz b 0 tags)).congr (by
    intro i z r _
    rw [code,encode_append])

attribute [local irreducible] script code

def printer := (script a sz b).uniform

attribute [local irreducible] printer

local notation "m₀" => printer a sz b

private theorem machine_correct {X : ℕ → Type} {input out : ∀ i, X i → List Bool} {d : ℕ}
    (m : Uniform input out) (j : ℕ) (z : X j) (c : Block p d)
    (gen : out j z = AddressWire.Binary.encode c) :
    let sim := m.machine.run j (input j z) (m.time j)
    sim.state = none ∧ sim.output = AddressWire.Binary.encode c ∧
    AddressWire.Binary.parse p d sim.output = some c := by
  intro sim
  have eq : sim.output = AddressWire.Binary.encode c := (m.generates j z).2.trans gen
  exact ⟨(m.generates j z).1,eq,(congrArg (AddressWire.Binary.parse p d) eq).trans
    (AddressWire.Binary.parse_encode _)⟩

theorem printed (j : ℕ) (z : Packet p (users j) (caps j)) :
    let sim := (m₀).machine.run j (In j z) ((m₀).time j)
    sim.state = none ∧ sim.output = AddressWire.Binary.encode (code a sz b j z) ∧
    AddressWire.Binary.parse p (width a sz j) sim.output = some (code a sz b j z) :=
  machine_correct m₀ j z (code a sz b j z) rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Slot
