import RouteCircuit
import RoutePrint
import MarkConcrete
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

open AddressWire.Binary (lineCap encode_le)

/-- One routing pass visits each physical input pin once, reusing the
scratch pool for successive expressions. Both passes are charged. -/
def routeGates (p : Profile) (u : ℕ) := (u*pinCount p) * (78*(2*routeBound u+1))
def gateCap (p : Profile) (u : ℕ) := routeGates p u + gates p u + routeGates p u

theorem gate_formula (p : Profile) (u : ℕ) :
    gateCap p u = (156*(sameBound p+2)+3744*pinCount p)*u^2 +
      (156*(askBound p+sameBound p+bodyBound p+5)+89076*pinCount p)*u + 234 := by
  rw [gateCap,quadratic]
  unfold routeGates routeBound
  ring

theorem offset_formula (p : Profile) (u : ℕ) :
    offset p u = u*pinCount p + (3*(nodes p u + (12*u + 285)) + 2) := by
  unfold offset dataBits pool routeBound
  rw [pin_count]
  ring

theorem flat_bound {A B : Type} (l : List A) (f : A → List B)
    {k : ℕ} (h : ∀ x, (f x).length ≤ k) :
    (l.flatMap f).length ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h a)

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
local notation "data₀" => laneData a j z i
local notation "sig" => flag a sz j i
local notation "taps" => wire a sz j i
attribute [local irreducible] placeWidth

local notation "g₀" => code a sz j z i
local notation "d₁" => width a sz j
local notation "xs" => listing a sz j z

theorem load_bound : (load a sz j z i).length ≤ routeGates p U := by
  have h (b : Fin U × Pin p) : (pinCode a sz j z i b).length ≤ 78*(2*routeBound U+1) := by
    unfold pinCode
    refine (place_length ..).trans ?_
    exact Nat.mul_le_mul_left 78 (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (operand_size z b)) _)
  have bound := flat_bound (order p U) _ h
  rw [order_length,dataBits,pin_count] at bound
  exact bound

omit hu hc in
theorem core_bound : (core a sz j i).length ≤ gates p U := by
  unfold core
  refine (place_length ..).trans ?_
  exact Nat.mul_le_mul_left 78 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (size_bound p U)) _)

theorem length_bound : (g₀).length ≤ gateCap p U := by
  rw [code,List.length_append,List.length_append]
  have h := load_bound a sz j z i
  exact Nat.add_le_add (Nat.add_le_add h (core_bound a sz j i)) h

def binaryCap := gateCap p U * lineCap p d₁
def registerCap := laneQubits p d₁ 0

theorem physical (fee : ℕ) :
    (g₀).length ≤ gateCap p U ∧ AddressWire.charge fee g₀ = (g₀).length ∧
    (AddressWire.Binary.encode g₀).length ≤ binaryCap a sz j ∧
    Storage.bits (AddressWire.Space p (d₁+1)) ≤ registerCap a sz j :=
  ⟨length_bound a sz j z i,elementary_charge _ (elementary a sz j z i) fee,
    (encode_le _).trans (Nat.mul_le_mul_right _ (length_bound a sz j z i)), lane_qubits p d₁ 0⟩

theorem listing_bound (fee : ℕ) :
    (xs).length ≤ M * gateCap p U ∧ AddressWire.charge fee xs = (xs).length ∧
    (AddressWire.Binary.encode xs).length ≤ M * binaryCap a sz j := by
  have len := flat_bound (List.finRange M) _ (length_bound a sz j z)
  rw [List.length_finRange] at len
  refine ⟨len,elementary_charge _ ?_ fee,(encode_le xs).trans ?_⟩
  · intro g hg
    obtain ⟨r,_,mem⟩ := List.mem_flatMap.mp hg
    exact elementary a sz j z r g mem
  · rw [binaryCap,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ len

omit hu hc in
theorem dimensions :
    Poly (width a sz) ∧ Poly (registerCap a sz) ∧
    Poly (fun j => gateCap p (users j)) ∧ Poly (binaryCap a sz) := by
  have u := sz.polynomial.1
  have d := u.mul (Poly.const (Fintype.card (Pin p)))
  obtain ⟨s,g,_,_⟩ := Mark.poly p u
  have b : Poly (fun j => routeBound (users j)) :=
    ((Poly.const 4).mul (((Poly.const 3).mul u).add (Poly.const 71))).add (Poly.const 1)
  have k := ((Poly.const 3).mul (s.add b)).add (Poly.const 2)
  have wd : Poly (width a sz) := (d.add k).add (placeWidth_poly a sz)
  have pass := (u.mul (Poly.const (pinCount p))).mul
    ((Poly.const 78).mul (((Poly.const 2).mul b).add (Poly.const 1)))
  have cost := (pass.add g).add pass
  have line := (Poly.const 3).add ((Poly.const 2).mul
    ((((Poly.const 3).mul wd).add (Poly.const 3)).mul (Poly.const (23+2*portWidth p))))
  exact ⟨wd,(Poly.const (portWidth p)).add ((Poly.const (AddressWire.extra p)).add
    ((wd.add (Poly.const 0)).add (Poly.const 1))),cost,cost.mul line⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
