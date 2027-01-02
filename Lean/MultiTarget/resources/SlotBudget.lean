import SlotScript

/-! The printer's own time bounds output length. Each instruction uses
at least two output bits. The execution tariff charges a physical gate
or a primitive evaluation for every instruction in every slot. -/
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
set_option maxHeartbeats 100000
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
variable (b : Blocks a sz) (j : ℕ) (z : Packet p (users j) (caps j))
attribute [local irreducible] printer script tailScript pieces

local notation "m₀" => printer a sz b
local notation "d₀" => width a sz j
local notation "xs" => code a sz b j z
local notation "reg" => AddressWire.Space p (d₀+1)

open Figure5LimitedEncoding (bits)
open private MarkPrint.checked_of from MarkPrintBound

def clock := (m₀).machine.states + (m₀).time j
def totalTime (t : ℕ) := clock a sz b j + Shadow.setup p t +
    (((m₀).time j / 2) * AddressWire.rate p t + 1)
def totalSpace (t : ℕ) := MarkPrint.memory j (packetLength p sz j) (clock a sz b j) +
    (m₀).time j + registerCap a sz j + Collect.reserve p t

theorem uniform {f : ℕ → ℕ} (hf : Poly f) :
    Poly (m₀).time ∧ Poly (clock a sz b) ∧
    Poly (fun n => totalTime a sz b n (f n)) ∧ Poly (fun n => totalSpace a sz b n (f n)) := by
  have hp := (m₀).polynomial
  have clk : Poly (clock a sz b) := (Poly.const (m₀).machine.states).add hp
  have len : Poly (fun n => (m₀).time n / 2) := hp.of_le (fun _ => Nat.div_le_self _ _)
  obtain ⟨_,regCap,_,_⟩ := Spread.dimensions a sz
  obtain ⟨room,setup⟩ := Collect.reserve_poly p hf
  have rate : Poly (fun n => AddressWire.rate p (f n)) :=
    (Poly.const (localRate (portWidth p) + (6*(8*p.seedSEBytes)+1))).add
      (((Poly.const 2).mul (((Poly.const 2).mul hf).mul
        (Poly.const (6*(bits p)^3+2*(bits p)^2+3*bits p)))).add (Poly.const (bits p)))
  exact ⟨hp,clk,(clk.add setup).add ((len.mul rate).add (Poly.const 1)),
    (((memory_poly sz p clk).add hp).add regCap).add room⟩

theorem budget (t : ℕ) :
    let machine := m₀
    let sim := machine.machine.run j (In j z)
    let raw := (sim (machine.time j)).output
    (xs).length ≤ machine.time j / 2 ∧ raw.length ≤ machine.time j ∧
    machine.machine.states + machine.time j + Shadow.setup p t +
      AddressWire.bill t xs ≤ totalTime a sz b j t ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length + Storage.bits reg +
      (Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t)) ≤ totalSpace a sz b j t := by
  have out : (AddressWire.Binary.encode xs).length ≤ (m₀).time j := (m₀).length j z
  have cap : (xs).length ≤ (m₀).time j / 2 := by
    have lb := (AddressWire.Binary.encode_lb xs).trans out
    omega
  obtain ⟨_,_,_,regCap⟩ := Flat.physical a sz j z t
  obtain ⟨_,_,_,len,mem⟩ := MarkPrint.checked_of p m₀ j z (clock a sz b j) _ xs rfl le_rfl out
  have l := (le_min_iff.mp len).1
  refine ⟨cap,l,Nat.add_le_add_left ((AddressWire.bill_bound xs t).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) _)) _,?_⟩
  intro k hk
  have bound := mem k hk
  change _ ≤ MarkPrint.memory j (serial true z).length _ at bound
  rw [MatrixOracle.serial_exact] at bound
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bound l) regCap) (Collect.reserve_le p t)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Slot
