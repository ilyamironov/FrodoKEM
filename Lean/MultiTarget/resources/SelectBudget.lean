import SelectPriceBound
import SelectDecode

/-! The printer and the seeded execution have simultaneous polynomial
bounds. The work space includes the whole schedule and two loop indices,
with the individual operations interpreted in the model of SelectPriceBound.
The printer is a machine on the public packet. The macro program is the
denotation of its stream, not a materialized vector of matrix entries. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 185000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact.Machine.SelectScan
open Compact.Placement
open AddressWire.Install (Moves)
open AddressWire (Plan Fragment)
attribute [local irreducible] AddressWire.Bridge.exchange placeWidth
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2


local notation "F" => Coherent.Pins.Code p W U Q → Bool
local notation "D" => Val (addressWidth p) → Bool
local notation "d" => placeWidth a sz j
local notation "reg" => AddressWire.Space p (d+1)
local notation "board" => Port p × Bank p U × P
local notation "anc" => (fun r : board => (initial p N,(Prod.fst (Prod.snd r),clear p,clear p),Prod.fst r,Prod.snd (Prod.snd r)))
local notation "E" => addressRegister a sz j z
local notation "e₀" => packed a sz j z
local notation "op₀" => lift e₀ (packed_inj a sz j z)
variable (h : Tape p) (T : Table p) (mode : AddressWire.Mode p (placeWidth a sz j))
variable (hp : Ports a sz j z h T mode)
open Coherent.Synth (operand bankRows)
open Physical
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "rs" => bankRows p W U Q k₀ ℓ
local notation "src" => SynthScan.seeds rs
local notation "padded" => Label p W (2*Q)
local notation "tab" => Wide.Common.layout cx W Q S ℓ («d»:=2*Q) le_rfl
local notation "blankRow" => (fun _ : Fin (rowBits p) => false)
local notation "cleanAt" => clean (u:=U) (p:=p) W cx Q k₀ ℓ («d»:=2*Q) le_rfl
variable {t : ℕ} (coin : Coins p t)
local notation "ht" => PrivateCoins.eval coin
local notation "bank₀" => digest z ht
local notation "hits" => Coherent.Synth.liveFlags cx W Q k₀ ℓ («d»:=2*Q) le_rfl coin T z
local notation "choice" => Coherent.Synth.chosen coin T z
local notation "act₀" => Coherent.Synth.update W coin T z

local notation "m₀" => Free.SelectSchedule.printer a sz
local notation "A₀" => 3*(2*U+8*Q+7)
local notation "budget" => (d+1)^2
local notation "t₀" => 4*U
local notation "rowWork" => Coherent.Synth.probeWork cx W Q k₀ ℓ
local notation "pick" => Val (addressWidth p) → Bool

def totalTime : ℕ := (m₀).time j + Price.concreteTime a sz j
def totalSpace : ℕ :=
  (Free.SelectSchedule.space a sz j + A₀ + (U+M+2)) + Price.concreteSpace a sz j

omit hu hc in
theorem polynomial : Poly (totalTime a sz) ∧ Poly (totalSpace a sz) := by
  obtain ⟨pr,room,len⟩ := Free.SelectSchedule.polynomial a sz
  obtain ⟨tm,sp⟩ := Price.concrete_poly a sz
  have q := a.uniform.polynomial
  have count := (sz.polynomial.1.add (((Poly.const 2).mul (q.add q)).add (Poly.const 2))).add
    (Poly.const 2)
  exact ⟨pr.add tm,((room.add len).add count).add sp⟩

/-- Printing plus charged execution. The two traversals can have
different inputs. No subtraction of shared work is needed. -/
theorem invoice (c : Coins p t₀) (before after : Y) (dst dst' : pick) :
    (m₀).time j + (Price.setup p U t₀ + Price.execution a sz j z t₀ 1 budget +
        (rowWork c T z before dst + rowWork c T z after dst')) ≤ totalTime a sz j ∧
    ∀ s ≤ (m₀).time j, ((m₀).machine.run j (serial true z) s).space +
      ((m₀).machine.run j (serial true z) ((m₀).time j)).output.length + (U+M+2) + Price.concreteSpace a sz j ≤ totalSpace a sz j := by
  obtain ⟨_,length,room⟩ := Free.SelectSchedule.printed a sz j z
  refine ⟨Nat.add_le_add_left (Price.concrete_charged a sz j z T c before after dst dst') _,?_⟩
  intro s hs
  rw [length]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (room s hs) _) _) _

end Compact.Machine.SelectScan
end
end Frodo.Security.SeedOnly.UniformGate.Free
