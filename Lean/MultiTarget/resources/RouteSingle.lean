import RouteMarkCost
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open UniformCircuit.Routine.Streaming
open private MarkPrint.checked_of from MarkPrintBound
open private MarkPrint.measure from MarkPrint
open AddressWire.Print (meter)

/-! A depth-zero realization for any uniform public choice of one slot.
The surrounding scan uses the more general positive-depth script. -/
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
    {s : ∀ j, Fin (2*(a.uniform.time j+a.uniform.time j)+2)}
    (c : Counter (packetInput p users caps true) 0 (fun j _ _ => (s j).val))

def packetLength (p : Profile) (_sz : Sizes users caps) (j : ℕ) :=
  inputSize p (users j) (caps j) + users j*(p.n*(p.n*p.d))

theorem memory_poly {r : ℕ → ℕ} (p : Profile) (hr : Poly r) :
    Poly (fun j => MarkPrint.memory j (packetLength p sz j) (r j)) := by
  have h := (inputSize_poly p sz.polynomial.1 sz.polynomial.2).add
    (sz.polynomial.1.mul (Poly.const (p.n*(p.n*p.d))))
  have two := Poly.const 2
  have three := Poly.const 3
  exact ((hr.add (Poly.const 1)).add (three.mul (((Poly.size.add h).add three).add
    (two.mul hr)))).add ((Poly.const (symbolWidth Bool+1)).mul hr)

local notation "S₁" => script a sz (i:=fun j _ _ => s j) c
def single := (S₁).uniform

def singleClock (j : ℕ) := meter S₁ j 0
local notation "m" => single a sz (s:=s) c
local notation "r" => singleClock a sz (s:=s) c
def singleTime (j : ℕ) := r j + (gateCap p (users j)+1)
def singleSpace (j : ℕ) :=
  MarkPrint.memory j (packetLength p sz j) (r j) + binaryCap a sz j + registerCap a sz j

theorem single_poly :
    Poly (singleTime a sz (s:=s) c) ∧ Poly (singleSpace a sz (s:=s) c) := by
  have hr : Poly r := (Poly.const (S₁).states).add ((S₁).poly (Poly.const 0))
  obtain ⟨_,reg,gt,bin⟩ := dimensions a sz
  exact ⟨hr.add (gt.add (Poly.const 1)),((memory_poly sz p hr).add bin).add reg⟩

theorem single_budget (j : ℕ) (z : Packet p (users j) (caps j)) (fee : ℕ) :
    let xs := code a sz j z (s j)
    let machine := m
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p (width a sz j) raw = some xs ∧
    machine.machine.states + machine.time j + AddressWire.bill fee xs ≤
      singleTime a sz (s:=s) c j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (width a sz j+1)) ≤ singleSpace a sz (s:=s) c j := by
  obtain ⟨len,price,bits,reg⟩ := physical a sz j z (s j) fee
  have met : (m).machine.states + (m).time j ≤ r j := (MarkPrint.measure S₁ j).le
  obtain ⟨_,done,parse,bound,room⟩ := MarkPrint.checked_of p m j z _ _
    (code a sz j z (s j)) rfl met bits
  refine ⟨done,((m).generates j z).2,parse,Nat.add_le_add met (Nat.add_le_add_right
    (price.le.trans len) 1),?_⟩
  intro k hk
  have mem := room k hk
  change _ ≤ MarkPrint.memory j (serial true z).length _ at mem
  rw [MatrixOracle.serial_exact] at mem
  exact Nat.add_le_add (Nat.add_le_add mem ((le_min_iff.mp bound).2)) reg

/-- An explicit instance for each public natural index. Out of range,
the printer uses slot zero. -/
def atSlot (k : ℕ) :=
  single a sz (s:=fun j => slotIndex a j k) (slotReader a sz (Counter.const k))

theorem atSlot_printed (j : ℕ) (z : Packet p (users j) (caps j))
    (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2)) :
    let machine := atSlot a sz i.val
    let raw := (machine.machine.run j (serial true z) (machine.time j)).output
    AddressWire.Binary.parse p (width a sz j) raw = some (code a sz j z i) := by
  have h := (single_budget a sz (s:=fun j => slotIndex a j i.val)
    (slotReader a sz (Counter.const i.val)) j z 0).2.2.1
  rw [show slotIndex a j i.val = i from Routed.Joint.Switch.Focus.index0_val _ i] at h
  exact h

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
