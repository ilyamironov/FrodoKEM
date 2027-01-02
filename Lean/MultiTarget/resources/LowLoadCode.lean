import LowLayout
import RouteAction
import RouteMarkCost

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low

/-! The pin sweep writes directly into the selector bank. Its inputs are live board wires. -/
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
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
local notation "C" => caps j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q (2*Q)
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "D" => placeWidth a sz j
local notation "board₀" => Port p × Bank p U × P
attribute [local irreducible] placeWidth
open Mark.Route
local notation "B" => dataBits p U

open AddressWire.Install (Moves)
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))

theorem operand_fits {p : Profile} {u c : ℕ} [NeZero u] [NeZero c]
    (z : Packet p u c) (r : Fin u × Pin p) :
    3*(operandExpr z r).size+2 ≤ work u := by
  have h := operand_size z r
  unfold routeBound at h
  unfold work
  ring_nf
  omega

def pinCode (r : Fin U × Pin p) : List (AddressWire.Instr p (D+1)) :=
  Route.place p (operandExpr z r) (Route.wire a sz j i) (src a sz j r)
    (fun t => tmp a sz j (Fin.castLE (operand_fits z r) t))

def load := (Route.order p U).flatMap (pinCode a sz j z i)

theorem cast_inj {n : ℕ} (le : n ≤ work U) :
    Function.Injective (fun t => tmp a sz j (Fin.castLE le t)) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val (work U)) (tmp_inj a sz j h))

theorem pin_elementary (r : Fin U × Pin p) :
    ∀ g ∈ pinCode a sz j z i r, MarkGate.Elementary g := by
  unfold pinCode
  exact Route.place_elementary _ _ _ _ _
    (fun t => (src_ne_wire a sz j r i t).symm)
    (fun t _ => (tmp_ne_wire a sz j _ i t).symm)
    (fun _ => src_ne_tmp a sz j r _) (cast_inj a sz j _)

theorem load_elementary : ∀ g ∈ load a sz j z i, MarkGate.Elementary g := by
  intro g hg
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hg
  exact pin_elementary a sz j z i r g hr

theorem load_length : (load a sz j z i).length ≤ B * (78*(2*routeBound U+1)) := by
  have h (b : Fin U × Pin p) : (pinCode a sz j z i b).length ≤ 78*(2*routeBound U+1) := by
    unfold pinCode
    refine (place_length ..).trans ?_
    exact Nat.mul_le_mul_left 78 (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (operand_size z b)) _)
  have bound := flat_bound (Route.order p U) _ h
  rw [order_length] at bound
  exact bound

theorem load_bound : (load a sz j z i).length ≤ routeGates p U := by
  have h := load_length a sz j z i
  rw [dataBits,pin_count] at h
  exact h

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
