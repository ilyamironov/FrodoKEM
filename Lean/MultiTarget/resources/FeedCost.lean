import FeedPrint
import RouteMarkCost
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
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
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board" => Port p × Bank p U × P
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "packed₀" => SelectScan.packed a sz j z
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "B" => 8*p.seedSEBytes
local notation "E" => label a sz j z
local notation "A" => boardAt N₀ K₀ (w:=D)
attribute [local irreducible] placeWidth

open AddressWire.Binary (encode_le lineCap)
local notation "xs" => code a sz j i
local notation "ys" => listing a sz j

def binaryCap := gates p * lineCap p (width a sz j)

omit hu hc in
theorem physical (fee : ℕ) :
    (xs).length = gates p ∧ AddressWire.charge fee xs = gates p ∧
    (AddressWire.Binary.encode xs).length ≤ binaryCap a sz j ∧
    Storage.bits (AddressWire.Space p (width a sz j+1)) ≤ registerCap a sz j := by
  have len := length a sz j i
  exact ⟨len,(elementary_charge _ (elementary a sz j i) fee).trans len,
    (encode_le xs).trans (Nat.mul_le_mul_right _ len.le), lane_qubits p (width a sz j) 0⟩

omit hu hc in
theorem listing_bound (fee : ℕ) :
    (ys).length = M * gates p ∧ AddressWire.charge fee ys = M * gates p ∧
    (AddressWire.Binary.encode ys).length ≤ M * binaryCap a sz j := by
  have size (is : List (Fin M)) :
      (is.flatMap (code a sz j)).length = is.length * gates p := by
    induction is with
    | nil => simp
    | cons r is ih =>
      rw [List.flatMap_cons,List.length_append,length,ih,List.length_cons,Nat.add_mul,
        Nat.one_mul,Nat.add_comm]
  have len := size (List.finRange M)
  rw [List.length_finRange] at len
  refine ⟨len,(elementary_charge _ ?_ fee).trans len,(encode_le ys).trans ?_⟩
  · intro g hg
    obtain ⟨r,_,mem⟩ := List.mem_flatMap.mp hg
    exact elementary a sz j r g mem
  · rw [binaryCap,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ len.le

omit hu hc in
theorem dimensions :
    Poly (width a sz) ∧ Poly (registerCap a sz) ∧
    Poly (fun _ => gates p) ∧ Poly (binaryCap a sz) := by
  obtain ⟨wd,reg,_,_⟩ := Route.dimensions a sz
  have l := (Poly.const 3).add ((Poly.const 2).mul
    ((((Poly.const 3).mul wd).add (Poly.const 3)).mul (Poly.const (23+2*portWidth p))))
  exact ⟨wd,reg,Poly.const _,(Poly.const _).mul l⟩

/-- The exact counts apply for either public matrix generator. -/
theorem standard (gen : Frodo.KEM.Generator) :
    gates ⟨.l640,.standard,gen⟩ = 262 ∧ gates ⟨.l976,.standard,gen⟩ = 390 ∧
    gates ⟨.l1344,.standard,gen⟩ = 518 := ⟨rfl,rfl,rfl⟩


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
