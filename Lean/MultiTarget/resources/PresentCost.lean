import PresentCircuit
import PresentPrint
import RouteMarkCost
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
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
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "U" => users j
variable (i : Fin (users j))
attribute [local irreducible] placeWidth

open AddressWire.Binary (encode_le lineCap)
local notation "xs" => code a sz j z i
local notation "ys" => listing a sz j z

def binaryCap := gates p * lineCap p (width a sz j)

/-- The ladder and its enable bit both fit in the existing clean prefix. -/
theorem scratch (p : Profile) (u : ℕ) [NeZero u] :
    Figure5LimitedEncoding.bits p + 2 ≤ offset p u := by
  have data := room p u
  have flag := Feed.room p u
  unfold offset
  omega

theorem physical (fee : ℕ) :
    (xs).length ≤ gates p ∧ AddressWire.charge fee xs ≤ gates p ∧
    (AddressWire.Binary.encode xs).length ≤ binaryCap a sz j ∧
    Storage.bits (AddressWire.Space p (width a sz j+1)) ≤ registerCap a sz j := by
  have len := bound a sz j z i
  exact ⟨len,(elementary_charge _ (elementary a sz j z i) fee).le.trans len,
    (encode_le xs).trans (Nat.mul_le_mul_right _ len), lane_qubits p (width a sz j) 0⟩

theorem listing_bound (fee : ℕ) :
    (ys).length ≤ U * gates p ∧ AddressWire.charge fee ys ≤ U * gates p ∧
    (AddressWire.Binary.encode ys).length ≤ U * binaryCap a sz j := by
  have len := flat_bound (List.finRange U) _ (bound a sz j z)
  rw [List.length_finRange] at len
  refine ⟨len,(elementary_charge _ ?_ fee).le.trans len,(encode_le ys).trans ?_⟩
  · intro g hg
    obtain ⟨r,_,mem⟩ := List.mem_flatMap.mp hg
    exact elementary a sz j z r g mem
  · rw [binaryCap,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ len

omit hu hc in
theorem dimensions :
    Poly (width a sz) ∧ Poly (registerCap a sz) ∧
    Poly (fun _ => gates p) ∧ Poly (binaryCap a sz) := by
  obtain ⟨wd,reg,_,_⟩ := Route.dimensions a sz
  have l := (Poly.const 3).add ((Poly.const 2).mul
    ((((Poly.const 3).mul wd).add (Poly.const 3)).mul (Poly.const (23+2*portWidth p))))
  exact ⟨wd,reg,Poly.const _,(Poly.const _).mul l⟩

omit hu hc in
theorem listing_dimensions :
    Poly (fun j => users j * gates p) ∧ Poly (fun j => users j * binaryCap a sz j) := by
  obtain ⟨_,_,cost,binary⟩ := dimensions a sz
  exact ⟨sz.polynomial.1.mul cost,sz.polynomial.1.mul binary⟩

/-- Gate upper bounds for a single instruction with either public matrix generator. -/
theorem standard (gen : Frodo.KEM.Generator) :
    gates ⟨.l640,.standard,gen⟩ = 2113383 ∧ gates ⟨.l976,.standard,gen⟩ = 3421479 ∧
    gates ⟨.l1344,.standard,gen⟩ = 4700199 := by
  cases gen <;> exact ⟨rfl,rfl,rfl⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
