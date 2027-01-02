import LanePrint
import LaneTariff
import LowWrapper
import LowBudget

/-! Cost of a complete lane operation. The enable and disable instructions
use the existing common register. Private queries share a coefficient
array, multiplication tensor and Horner workspace. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open UniformCircuit.Routine.Streaming
open AddressWire.Binary (lineCap encode_le)
open AddressWire.Print (meter meter_append meter_congr)
open Figure5LimitedEncoding (bits)
open private MarkPrint.checked_of from MarkPrintBound
open private MarkPrint.measure from MarkPrint
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 730000
set_option pp.maxSteps 500
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] placeWidth Panel.prepare Panel.finish Bank.code limit
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (L : ∀ j, Layout p (count p (a.uniform.time j)) (placeWidth a sz j+1))
    (ok : ∀ j i, position a sz j i = ((L j).pin i).val)
    (j : ℕ) (z : Packet p (users j) (caps j))
local notation "Q" => a.uniform.time j
local notation "D" => placeWidth a sz j

def wrapped : Engine a sz := Low.wrap a sz .lanePost (engineFrom a sz L ok)
local notation "xs" => Engine.code (wrapped a sz L ok) j z

def gateCap := lengthBound p (count p Q) + 2
def runTime (t : ℕ) := lengthBound p (count p Q) * localRate (portWidth p) + 4*queryWork t (bits p) + 2
def binaryCap := gateCap a j * lineCap p D

theorem physical (t : ℕ) :
    (xs).length ≤ gateCap a j ∧ AddressWire.charge t xs ≤ runTime a j t := by
  constructor
  · rw [wrapped,wrap_code,List.length_append,List.length_append,guard_length]
    change 1 + (L j).code.length + 1 ≤ lengthBound p (count p Q) + 2
    rw [Nat.add_comm 1, Nat.add_assoc]
    exact Nat.add_le_add_right (L j).length_le 2
  · rw [wrapped,wrap_charge]
    exact Nat.add_le_add_right ((L j).tariff t) 2

theorem weighted (v x : ℕ) : (AddressWire.run xs).weighted v x 0 = 4*v := by
  rw [wrapped,wrap_code,AddressWire.weighted_append,AddressWire.weighted_append,
    Route.elementary_weighted _ (guard_elementary a sz j .lanePost),zero_add,add_zero]
  exact (L j).weighted v x

theorem queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run xs).calls = 4 ∧ (AddressWire.compile coin xs).queries = 0 := by
  rw [Program.weighted_calls,AddressWire.queries,weighted,weighted]
  exact ⟨rfl,rfl⟩

theorem coefficients {t : ℕ} (ht : 4 ≤ t) :
    (AddressWire.run xs).calls ≤ t ∧ Storage.bits (Coins p t) ≤ seedBits t (bits p) := by
  rw [Program.weighted_calls,weighted]
  exact ⟨ht,(Storage.encoding _ _).mp ⟨(SelectCost.seed p t).symm.toEmbedding⟩⟩

theorem dimensions {f : ℕ → ℕ} (hf : Poly f) :
    Poly (gateCap a) ∧ Poly (fun i => runTime a i (f i)) ∧
    Poly (binaryCap a sz) ∧ Poly (Low.registerCap a sz) := by
  have q := a.uniform.polynomial
  have len := (length_poly p q).add (Poly.const 2)
  have work := (finite_coins hf (Poly.const (bits p))).1
  have time := (((length_poly p q).mul (Poly.const (localRate (portWidth p)))).add
    ((Poly.const 4).mul work)).add (Poly.const 2)
  have line := (Poly.const 3).add ((Poly.const 2).mul
    ((((Poly.const 3).mul (placeWidth_poly a sz)).add (Poly.const 3)).mul
      (Poly.const (23+2*portWidth p))))
  exact ⟨len,time,len.mul line,Mark.retained_poly a sz⟩

def printer := (wrapped a sz L ok).print.uniform
local notation "m₀" => printer a sz L ok
local notation "tag₀" => Engine.print (enableEngine a sz Kind.lanePost)
def clock := meter tag₀ j 0 + meter (printFrom a sz L ok (d:=0)) j 0 + meter tag₀ j 0

theorem clock_exact : (m₀).machine.states + (m₀).time j = clock a sz L ok j := by
  rw [printer,MarkPrint.measure,wrapped,Low.wrap]
  simp only [Route.Completion.assemble,meter_congr,meter_append]
  rfl

def totalTime (t : ℕ) :=
  clock a sz L ok j + Shadow.setup p t + (runTime a j t + 1)

def totalSpace (t : ℕ) :=
  MarkPrint.memory j (Route.packetLength p sz j) (clock a sz L ok j) +
    binaryCap a sz j + Low.registerCap a sz j + Route.Collect.reserve p t

attribute [local irreducible] printer clock wrapped

theorem uniform {f : ℕ → ℕ} (hf : Poly f) :
    Poly (m₀).time ∧ Poly (clock a sz L ok) ∧ Poly (gateCap a) ∧
    Poly (binaryCap a sz) ∧ Poly (Low.registerCap a sz) ∧
    Poly (fun i => totalTime a sz L ok i (f i)) ∧ Poly (fun i => totalSpace a sz L ok i (f i)) := by
  have clk : Poly (clock a sz L ok) := by
    exact ((Poly.const (m₀).machine.states).add (m₀).polynomial).of_le
      (fun i => (clock_exact a sz L ok i).ge)
  obtain ⟨len,time,bin,reg⟩ := dimensions a sz hf
  obtain ⟨room,setup⟩ := Route.Collect.reserve_poly p hf
  exact ⟨(m₀).polynomial,clk,len,bin,reg,(clk.add setup).add (time.add (Poly.const 1)),
    (((Route.memory_poly sz p clk).add bin).add reg).add room⟩

theorem standalone :
    Poly (fun i => totalTime a sz L ok i 4) ∧
    Poly (fun i => totalSpace a sz L ok i 4) :=
  (uniform a sz L ok (Poly.const 4)).2.2.2.2.2

private theorem account (t : ℕ) (machine : Uniform (packetInput p users caps true)
    (fun i packet => AddressWire.Binary.encode ((wrapped a sz L ok).code i packet)))
    (met : machine.machine.states + machine.time j ≤ clock a sz L ok j) :
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p D raw = some xs ∧
    machine.machine.states + machine.time j + Shadow.setup p t +
      AddressWire.bill t xs ≤ totalTime a sz L ok j t ∧
    raw.length ≤ binaryCap a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (D+1)) +
      (Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t)) ≤ totalSpace a sz L ok j t := by
  obtain ⟨length,cost⟩ := physical a sz L ok j z t
  have bin : (AddressWire.Binary.encode xs).length ≤ binaryCap a sz j :=
    (encode_le _).trans (Nat.mul_le_mul_right _ length)
  have reg : Storage.bits (AddressWire.Space p (D+1)) ≤ Low.registerCap a sz j := lane_qubits p D 0
  obtain ⟨_,done,parsed,len,mem⟩ := MarkPrint.checked_of p machine j z _ _ xs rfl met bin
  have l := (le_min_iff.mp len).2
  refine ⟨done,(machine.generates j z).2,parsed,Nat.add_le_add (Nat.add_le_add_right met _)
      (Nat.add_le_add_right cost 1),l,?_⟩
  intro k hk
  have bound : (machine.machine.run j (serial true z) k).space ≤
      MarkPrint.memory j (serial true z).length (clock a sz L ok j) := mem k hk
  rw [MatrixOracle.serial_exact] at bound
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bound l) reg) (Route.Collect.reserve_le p t)

theorem budget (t : ℕ) :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p D raw = some xs ∧
    machine.machine.states + machine.time j + Shadow.setup p t +
      AddressWire.bill t xs ≤ totalTime a sz L ok j t ∧
    raw.length ≤ binaryCap a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (D+1)) +
      (Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t)) ≤ totalSpace a sz L ok j t :=
  account a sz L ok j z t m₀ (clock_exact a sz L ok j).le

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
