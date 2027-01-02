import JoinFrameOutput
import JoinFrameParse
import JoinFrameRun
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
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Frame
open UniformCircuit.Routine.Streaming
open AddressWire.Binary.Framing (Symbol)
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool
variable (j : ℕ) (z : Packet p (users j) (caps j))
local notation "D" => placeWidth a sz j
local notation "d₀" => Route.width a sz j
local notation "reg" => AddressWire.Space p (d₀+1)
local notation "flat" => Flat.code a sz j z
local notation "Q" => a.uniform.time j
local notation "U" => users j

attribute [local irreducible] printer
local notation "m₀" => printer a sz
def output := ((m₀).machine.run j (In j z) ((m₀).time j)).output

/-- The outer panel and binary body come from one stream. The table-free
local operations are explicit inputs to the second decoder. -/
def decode (layers : List (Unitary reg)) (f : AddressWire.Mode p d₀) (bs : List Bool) :
    Option (Assembly.Script p reg) :=
  match read p D bs with
  | none => none
  | some (x,tail) =>
    match Join.parse p d₀ layers tail with
    | none => none
    | some (xs,ys) => some (run a sz j x f (Item.combine f xs ys))

theorem parsed (f : AddressWire.Mode p (Route.width a sz j)) :
    decode a sz j (slots a sz j z) f (output a sz j z) =
      some (Reserve.schedule a sz j z f (middle a sz j z f)) := by
  have stream : output a sz j z = bitsOut a sz j z := (printed a sz j z).2.1
  rw [stream,decode,bitsOut,read_ok]
  have e : Join.parse p d₀ (slots a sz j z) (suffixBits a sz j z) =
      some (flat,Item.weave (slots a sz j z) tags) :=
    parse_emit _ (count a sz j z) flat
  simp only [e,run_panel]
  rfl

def program (f : AddressWire.Mode p (Route.width a sz j)) : Assembly.Script p reg :=
  (decode a sz j (slots a sz j z) f (output a sz j z)).getD
    (run a sz j ⟨[],[],[],[],⟨0,Nat.succ_pos _⟩⟩ f (f []))

theorem program_eq (f : AddressWire.Mode p (Route.width a sz j)) : program a sz j z f = Reserve.schedule a sz j z f (middle a sz j z f) := by
  rw [program,parsed]
  rfl

end Frame


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
