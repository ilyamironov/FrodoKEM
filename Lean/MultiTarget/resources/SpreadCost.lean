import SpreadCircuit
import RouteMarkCost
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

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "M" => 2*(Q+Q)+2
local notation "N" => Packed.Tick.Sweep.wires p (widths j) U (caps j) Q (2*Q)
attribute [local irreducible] placeWidth

open AddressWire.Binary (encode_le lineCap)
local notation "xs" => code a sz j

def binaryCap := gates p Q * lineCap p (width a sz j)

/- The M+1 prefix wires and the enable wire fit simultaneously. -/
include sz in
theorem scratch_fits : M+2 ≤ N + pool p U := by
  have h := fits a sz j
  have e := Feed.room p U
  omega

theorem physical (fee : ℕ) :
    (xs).length = gates p Q ∧ AddressWire.charge fee xs = gates p Q ∧
    (AddressWire.Binary.encode xs).length ≤ binaryCap a sz j ∧
    Storage.bits (AddressWire.Space p (width a sz j+1)) ≤ registerCap a sz j := by
  have len := length a sz j
  exact ⟨len,(elementary_charge _ (elementary a sz j) fee).trans len,
    (encode_le xs).trans (Nat.mul_le_mul_right _ len.le), lane_qubits p (width a sz j) 0⟩

theorem dimensions :
    Poly (width a sz) ∧ Poly (registerCap a sz) ∧
    Poly (fun j => gates p (a.uniform.time j)) ∧ Poly (binaryCap a sz) := by
  obtain ⟨wd,reg,_,_⟩ := Route.dimensions a sz
  have l := (Poly.const 3).add ((Poly.const 2).mul
    ((((Poly.const 3).mul wd).add (Poly.const 3)).mul (Poly.const (23+2*portWidth p))))
  have q := a.uniform.polynomial
  have count := ((Poly.const 2).mul (q.add q)).add (Poly.const 2)
  have cost := count.mul (Poly.const (addressWidth p + 9))
  exact ⟨wd,reg,cost,cost.mul l⟩

/-- The exact counts apply for either public matrix generator. -/
theorem standard (gen : Frodo.KEM.Generator) (q : ℕ) :
    gates ⟨.l640,.standard,gen⟩ q = (2*(q+q)+2)*521 ∧
    gates ⟨.l976,.standard,gen⟩ q = (2*(q+q)+2)*777 ∧
    gates ⟨.l1344,.standard,gen⟩ q = (2*(q+q)+2)*1033 := ⟨rfl,rfl,rfl⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
