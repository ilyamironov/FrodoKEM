import SpreadPrepare
import SpreadBudget
import CollectPassBudget
import FeedScanBudget

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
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

open private MarkPrint.checked_of from MarkPrintBound
open private MarkPrint.measure from MarkPrint
open AddressWire.Print (meter)
open Figure5LimitedEncoding (bits)
open AddressWire.Binary (encode_append)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
    (j : ℕ) (z : Packet p (users j) (caps j))
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool
local notation "S₀" => prepareScript a sz (d:=0)
local notation "S₁" => unprepareScript a sz (d:=0)

def preparePrinter := (S₀).uniform
def unpreparePrinter := (S₁).uniform

/-- One bound covers either ordering of the three stages. -/
def prepareClock := meter S₀ j 0 + meter S₁ j 0
def prepareBits := Collect.passBits a sz j + Feed.scanBits a sz j + binaryCap a sz j

/-- One coefficient setup and one terminal identity for the entire listing. -/
def prepareTime (t : ℕ) := prepareClock a sz j + Shadow.setup p t +
    (Collect.passTime a j t + Feed.scanTime a j + gates p (a.uniform.time j) + 1)

def prepareSpace (t : ℕ) := MarkPrint.memory j (packetLength p sz j) (prepareClock a sz j) +
    prepareBits a sz j + registerCap a sz j + Collect.reserve p t

theorem prepare_uniform {f : ℕ → ℕ} (hf : Poly f) :
    Poly (preparePrinter a sz).time ∧ Poly (unpreparePrinter a sz).time ∧
    Poly (prepareClock a sz) ∧ Poly (prepareBits a sz) ∧
    Poly (fun j => prepareTime a sz j (f j)) ∧ Poly (fun j => prepareSpace a sz j (f j)) ∧
    Poly (fun j => 2*prepareTime a sz j (f j)) := by
  have t₀ : Poly (fun j => meter S₀ j 0) := (Poly.const (S₀).states).add ((S₀).poly (Poly.const 0))
  have t₁ : Poly (fun j => meter S₁ j 0) := (Poly.const (S₁).states).add ((S₁).poly (Poly.const 0))
  have clk : Poly (prepareClock a sz) := t₀.add t₁
  obtain ⟨_,pc,pb⟩ := Collect.pass_poly a sz hf
  obtain ⟨_,_,_,_,gc,gb⟩ := Feed.scan_poly a sz
  obtain ⟨_,reg,sc,sb⟩ := dimensions a sz
  obtain ⟨room,setup⟩ := Collect.reserve_poly p hf
  have bin := (pb.add gb).add sb
  have time := (clk.add setup).add (((pc.add gc).add sc).add (Poly.const 1))
  exact ⟨(preparePrinter a sz).polynomial,(unpreparePrinter a sz).polynomial,clk,bin,time,
    (((memory_poly sz p clk).add bin).add reg).add room,(Poly.const 2).mul time⟩

section
local notation "m₀" => preparePrinter a sz
local notation "xs" => prepare a sz j z

theorem prepare_budget (t : ℕ) :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p (width a sz j) raw = some xs ∧
    machine.machine.states + machine.time j + Shadow.setup p t +
      AddressWire.bill t xs ≤ prepareTime a sz j t ∧
    raw.length ≤ prepareBits a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (width a sz j+1)) +
      (Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t)) ≤ prepareSpace a sz j t := by
  obtain ⟨_,pc,pb⟩ := Collect.pass_cost a sz j z t
  obtain ⟨_,gc,gb⟩ := Feed.gather_cost a sz j z t
  obtain ⟨_,sc,sb,reg⟩ := physical a sz j t
  have cost : AddressWire.charge t xs ≤ Collect.passTime a j t + Feed.scanTime a j + gates p (a.uniform.time j) := by
    rw [prepare,AddressWire.charge_append,AddressWire.charge_append]
    exact Nat.add_le_add (Nat.add_le_add pc gc) sc.le
  have bin : (AddressWire.Binary.encode xs).length ≤ prepareBits a sz j := by
    rw [prepare,encode_append,encode_append,List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add pb gb) sb
  have met : (m₀).machine.states + (m₀).time j ≤ prepareClock a sz j :=
    (MarkPrint.measure S₀ j).le.trans (Nat.le_add_right _ _)
  obtain ⟨_,done,parsed,len,mem⟩ := MarkPrint.checked_of p m₀ j z _ _ xs rfl met bin
  have l := (le_min_iff.mp len).2
  refine ⟨done,((m₀).generates j z).2,parsed,Nat.add_le_add (Nat.add_le_add_right met _)
      (Nat.add_le_add_right cost 1),l,?_⟩
  intro k hk
  have bound := mem k hk
  change _ ≤ MarkPrint.memory j (serial true z).length _ at bound
  rw [MatrixOracle.serial_exact] at bound
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bound l) reg) (Collect.reserve_le p t)
end

section
local notation "m₀" => unpreparePrinter a sz
local notation "xs" => unprepare a sz j z

theorem unprepare_budget (t : ℕ) :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p (width a sz j) raw = some xs ∧
    machine.machine.states + machine.time j + Shadow.setup p t +
      AddressWire.bill t xs ≤ prepareTime a sz j t ∧
    raw.length ≤ prepareBits a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (width a sz j+1)) +
      (Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t)) ≤ prepareSpace a sz j t := by
  obtain ⟨_,pc,pb⟩ := Collect.pass_cost a sz j z t
  obtain ⟨_,gc,gb⟩ := Feed.gather_cost a sz j z t
  obtain ⟨_,sc,sb,reg⟩ := physical a sz j t
  have flip (u v w : ℕ) : u+v+w = w+v+u := by omega
  have cost : AddressWire.charge t xs ≤ Collect.passTime a j t + Feed.scanTime a j + gates p (a.uniform.time j) := by
    rw [unprepare,AddressWire.charge_append,AddressWire.charge_append,flip]
    exact Nat.add_le_add (Nat.add_le_add pc gc) sc.le
  have bin : (AddressWire.Binary.encode xs).length ≤ prepareBits a sz j := by
    rw [unprepare,encode_append,encode_append,List.length_append,List.length_append,flip]
    exact Nat.add_le_add (Nat.add_le_add pb gb) sb
  have met : (m₀).machine.states + (m₀).time j ≤ prepareClock a sz j :=
    (MarkPrint.measure S₁ j).le.trans (Nat.le_add_left _ _)
  obtain ⟨_,done,parsed,len,mem⟩ := MarkPrint.checked_of p m₀ j z _ _ xs rfl met bin
  have l := (le_min_iff.mp len).2
  refine ⟨done,((m₀).generates j z).2,parsed,Nat.add_le_add (Nat.add_le_add_right met _)
      (Nat.add_le_add_right cost 1),l,?_⟩
  intro k hk
  have bound := mem k hk
  change _ ≤ MarkPrint.memory j (serial true z).length _ at bound
  rw [MatrixOracle.serial_exact] at bound
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bound l) reg) (Collect.reserve_le p t)
end

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
