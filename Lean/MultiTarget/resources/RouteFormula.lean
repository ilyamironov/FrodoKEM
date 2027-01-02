import RouteFirst
import RoutePins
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

/-- Wire substitution for a single operand. Public packet bits become
literals. Every dynamic leaf references the original compact board. -/
def plug {A B : Type} (f : A → Expr B) : Expr A → Expr B
  | .var a => f a
  | .bit b => .bit b
  | .lut g a b c => .lut g (plug f a) (plug f b) (plug f c)

theorem eval_plug {A B : Type} (f : A → Expr B) (e : Expr A) (x : B → Bool) :
    (plug f e).eval x = e.eval (fun t => (f t).eval x) := by
  induction e with
  | var | bit => rfl
  | lut g a b c ha hb hc => rw [plug,Expr.eval,ha,hb,hc,Expr.eval]

theorem size_plug {A B : Type} (f : A → Expr B) (e : Expr A)
    {t : ℕ} (h : ∀ b, (f b).size ≤ t) :
    (plug f e).size ≤ (3*e.size+1)*t + e.size := by
  induction e with
  | var a => simpa only [Expr.size,plug,Nat.mul_zero,Nat.zero_add,Nat.one_mul,Nat.add_zero] using h a
  | bit b => exact Nat.zero_le _
  | lut g a b c ha hb hc =>
    simp only [plug,Expr.size,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at *
    omega

variable {p : Profile} {u c : ℕ} [NeZero u] [NeZero c]
def operandExpr (z : Packet p u c) (q : Fin u × Pin p) :=
  plug (fromTap z q.1) (pinExpr p q.2)

def routeBound (u : ℕ) := 4*(3*u+71)+1

theorem operand_size (z : Packet p u c) (q : Fin u × Pin p) :
    (operandExpr z q).size ≤ routeBound u := by
  refine (size_plug _ (pinExpr p q.2) (fromTap_size z q.1)).trans ?_
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 (pinExpr_size p q.2)) 1)) (pinExpr_size p q.2)

def pool (p : Profile) (u : ℕ) := 3*(nodes p u+routeBound u)+2

theorem operand_fits (z : Packet p u c) (q : Fin u × Pin p) :
    3*(operandExpr z q).size+2 ≤ pool p u :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ ((operand_size z q).trans
    (Nat.le_add_left _ _))) _

theorem core_fits (p : Profile) (u : ℕ) :
    3*(formula p u).size+2 ≤ pool p u :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ ((size_bound p u).trans
    (Nat.le_add_right _ _))) _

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
local notation "V₀" => values a j (caps:=caps) i
local notation "data₀" => laneData a j z i

theorem operand_eval (x : board) (t : Fin U × Pin p) :
    (operandExpr z t).eval (V₀ x) =
    data₀ x.2.1 x.2.2.2.2 x.2.2.1.1.2 (source U t) := by
  rw [operandExpr,eval_plug]
  have h : (fun b => (fromTap z t.1 b).eval (V₀ x)) = fields a j z i x t.1 :=
    funext (tap_eval a j z i x t.1)
  rw [h,pinExpr_eval]
  exact (congrFun (read_data (rowInputs a j z x.2.1 x.2.2.2.2 i x.2.2.1.1.2)) t).symm

theorem values_step (x : board) : V₀ (step a j z i x) = V₀ x := by
  funext b
  cases b <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
