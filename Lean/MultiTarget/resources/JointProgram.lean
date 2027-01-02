import JointTape
import JoinNormalize
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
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

variable {p : Profile} {w t : ℕ}
local notation "K" => AddressWire.Space p (w+1)
local notation "Instr" => AddressWire.Instr p (w+1)

namespace Item

def execute (mode : AddressWire.Mode p w) : List (Item K) → Program p K
  | [] => .block (.fixed (LinearIsometryEquiv.refl ℂ _))
  | .ask b::xs => .seq (mode [call p (w+1) b]) (execute mode xs)
  | .fixed U::xs => .seq (.block (.fixed U)) (execute mode xs)

def combine (mode : AddressWire.Mode p w) (xs : List Instr) (ys : List (Item K)) :=
  Program.seq (mode xs) (execute mode ys)

theorem execute_logical (h : Tape p) (T : Table p) (ys : List (Item K)) :
    gate h T (execute AddressWire.run ys) = eval (logicalAt h T (w+1)) ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y <;> change LinearIsometryEquiv.trans _ (gate h T (execute AddressWire.run ys)) = _
    all_goals rw [ih]; rfl

theorem execute_seeded (c : Coins p t) (T : Table p) (ys : List (Item K)) :
    gate (PrivateCoins.eval c) T (execute (AddressWire.seeded c) ys) =
      eval (seededAt c T (w+1)) ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y <;> change LinearIsometryEquiv.trans _
      (gate (PrivateCoins.eval c) T (execute (AddressWire.seeded c) ys)) = _
    all_goals rw [ih]; rfl

def fee (v x : ℕ) (tags : List Bool) := (tags.map (fun b => if b then v else x)).sum

theorem weigh (slots : List (Unitary K)) (bs : List Bool)
    (mode : AddressWire.Mode p w) (v x a b : ℕ)
    (priv : (mode [.queryH]).weighted v x 0 = a)
    (pub : (mode [.queryT]).weighted v x 0 = b) :
    (execute mode (weave slots bs)).weighted v x 0 = fee a b bs := by
  induction bs generalizing slots with
  | nil => rfl
  | cons tag bs ih =>
    change 0 + ((mode [call p (w+1) tag]).weighted v x 0 +
      (execute mode (weave slots.tail bs)).weighted v x 0) = _
    rw [ih,Nat.zero_add]
    cases tag
    · rw [show call p (w+1) false = .queryT from rfl,pub]; rfl
    · rw [show call p (w+1) true = .queryH from rfl,priv]; rfl

end Item


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
