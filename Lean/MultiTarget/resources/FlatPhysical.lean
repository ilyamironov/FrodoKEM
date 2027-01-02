import FlatCost

/-! Execution and encoding bounds for a single elementary selection
    instruction, including both traversals and all primitive costs. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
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


open AddressWire.Binary (encode_le lineCap)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)

local notation "Q" => a.uniform.time j
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool

def gates := 2*(Collect.passLength a j + Feed.scanLength a j + Spread.gates p Q) + writeGates a j

def runTime (t : ℕ) :=
  2*(Collect.passTime a j t + Feed.scanTime a j + Spread.gates p Q) + writeGates a j

def binaryCap := gates a j * lineCap p (width a sz j)

theorem dimensions {f : ℕ → ℕ} (hf : Poly f) :
    Poly (gates a) ∧ Poly (fun j => runTime a j (f j)) ∧ Poly (binaryCap a sz) := by
  obtain ⟨pl,pt,_⟩ := Collect.pass_poly a sz hf
  obtain ⟨_,_,_,gl,gt,_⟩ := Feed.scan_poly a sz
  obtain ⟨wd,_,s,_⟩ := Spread.dimensions a sz
  have w := write_poly a
  have l := ((Poly.const 2).mul ((pl.add gl).add s)).add w
  have t := ((Poly.const 2).mul ((pt.add gt).add s)).add w
  have line := (Poly.const 3).add ((Poly.const 2).mul
    ((((Poly.const 3).mul wd).add (Poly.const 3)).mul (Poly.const (23+2*portWidth p))))
  exact ⟨l,t,l.mul line⟩

private theorem join_cost {a b c d u v w z : ℕ}
    (ha : a ≤ u) (hb : b ≤ v) (hc : c = w) (hd : d ≤ z) :
    a+b+c+d+(c+b+a) ≤ 2*(u+v+w)+z := by omega

variable [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (z : Packet p (users j) (caps j))
local notation "xs" => code a sz j z

theorem physical (t : ℕ) :
    (xs).length ≤ gates a j ∧
    AddressWire.charge t xs ≤ runTime a j t ∧
    (AddressWire.Binary.encode xs).length ≤ binaryCap a sz j ∧
    Storage.bits (AddressWire.Space p (width a sz j+1)) ≤ registerCap a sz j := by
  obtain ⟨pl,pt,_⟩ := Collect.pass_cost a sz j z t
  obtain ⟨gl,gt,_⟩ := Feed.gather_cost a sz j z t
  obtain ⟨sl,st,_,reg⟩ := Spread.physical a sz j t
  obtain ⟨wl,wt⟩ := write_cost a sz j t
  have l : (xs).length ≤ gates a j := by
    simp only [code,Spread.prepare,Spread.unprepare,List.length_append]
    exact join_cost pl gl sl wl
  have e : AddressWire.charge t xs ≤ runTime a j t := by
    simp only [code,Spread.prepare,Spread.unprepare,AddressWire.charge_append]
    exact join_cost pt gt st wt
  exact ⟨l,e,(encode_le xs).trans (Nat.mul_le_mul_right _ l),reg⟩


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
