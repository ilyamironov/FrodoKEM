import SlimFetchStates
import SlimReplay
import PackedPrintCost
import Mathlib.Tactic.GCongr
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 420000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Slim
open UniformCircuit.Routine.Streaming
open Layers
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
local notation "In" => PacketBits p U C
local notation "L" => a.uniform.machine.Letter
variable {d : ℕ} {v : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
open Box (copyCost prefixCost countCost prepCost execCost stepCost decodeCost)
local notation "S" => a.uniform.machine.states

/-- The workspace and clock are expressed in terms of the real source
table and input, not the cardinality of the ambient opcode type. -/
def room (pk n k u t R j s : ℕ) :=
  n+R+2*k+2*pk*k+pk+7+pk*u+2*t + 2*(j+9*s)+1

def allowance (pk n k u t R j s : ℕ) :=
  readCost n k t (room pk n k u t R j s) j

theorem read_mono {n k t j b c : ℕ} (h : b ≤ c) :
    readCost n k t b j ≤ readCost n k t c j := by
  unfold UniformCircuit.Routine.Streaming.readCost copyCost prefixCost countCost prepCost execCost stepCost decodeCost
  gcongr

theorem fetch_states (idx : Counter In d v) :
    ((fetch a sz idx).program (α:=Bool)).states ≤
      Read.fetchStates sz.users.machine.states (8*p.pkBytes) S (9*S)
        (idx.program (α:=Bool)).states := by
  unfold fetch
  exact Read.slimPrefix_states_le _ _ (gen a) _ _ _ idx a.uniform.machine.card_letter

theorem price (idx : Counter In d v) (n R : ℕ) :
    (fetch a sz idx).time n R ≤
      allowance (8*p.pkBytes) n (sz.users.time n) (U n) (a.uniform.time n) R (idx.time n R) S := by
  apply read_mono
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left a.uniform.machine.card_letter _)) _) _

theorem cubic {n k t j b M : ℕ} (pos : 1 ≤ M) (hn : n ≤ M) (hk : k ≤ M)
    (ht : t ≤ M) (hj : j ≤ M) (hb : b ≤ M) :
    readCost n k t b j ≤ 2000000 * M^3 := by
  calc
    _ ≤ readCost M M M M M := by
      unfold UniformCircuit.Routine.Streaming.readCost copyCost prefixCost countCost prepCost execCost stepCost decodeCost
      gcongr
    _ ≤ _ := by
      unfold UniformCircuit.Routine.Streaming.readCost copyCost prefixCost countCost prepCost execCost stepCost decodeCost
      have e : M ≤ M^3 := by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 3 by decide)
      have f : M^2 ≤ M^3 := Nat.pow_le_pow_right pos (by decide)
      ring_nf
      omega

theorem price_power (idx : Counter In d v) (n R : ℕ) :
    let M := room (8*p.pkBytes) n (sz.users.time n) (U n) (a.uniform.time n) R (idx.time n R) S
    (fetch a sz idx).time n R ≤ 2000000 * M^3 := by
  intro M
  refine (price a sz idx n R).trans (cubic ?_ ?_ ?_ ?_ ?_ le_rfl)
  all_goals unfold M room; omega

/-- The size of a dispatch includes each arm once, even the end-of-list arm. -/
theorem branch_states {v' : ∀ n, Packet p (U n) (C n) → List ℕ → Option L}
    (test : Read In d v') {δ : Type} (arm : Option L → Box Bool δ) (b : ℕ)
    (h : ∀ y, (arm y).states ≤ b) :
    ((test.program (α:=Bool)).bind arm).states ≤
      (test.program (α:=Bool)).states + (9*S+1)*b := by
  rw [Box.states_bind]
  exact Nat.add_le_add_left ((Box.sum_le _ b h).trans (Nat.mul_le_mul_right _ (alternatives a))) _

theorem row_states {v' : ∀ n, Packet p (U n) (C n) → List ℕ → Option L}
    (test : Read In d v') {γ : Type} {zero : γ} {arms : Option L → Layers.Final γ (fun n => Packet p (U n) (C n))}
    (branch : ∀ y, Row In d zero (arms y)) (b : ℕ)
    (h : ∀ y, ((branch y).gates.program (α:=Bool)).states ≤ b) :
    ((Row.select test (arms:=arms) branch).gates.program (α:=Bool)).states ≤
      (test.program (α:=Bool)).states + (9*S+1)*b :=
  branch_states a test (fun y => (branch y).gates.program) b h

end Slim
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
