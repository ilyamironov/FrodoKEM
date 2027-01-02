import JointProgram

/-! Replace each fixed unitary by a printed elementary list. The local
agreement is required only on the state arriving at that slot. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Slot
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


variable {p : Profile} {w : ℕ}
open AddressWire.Factory (Block)
local notation "K" => AddressWire.Space p (w+1)
local notation "one" => LinearIsometryEquiv.refl ℂ (State K)

/-- Interleave successive gate lists with the prescribed raw calls. -/
def splice (blocks : ℕ → Block p w) : ℕ → List Bool → Block p w
  | n, [] => blocks n
  | n, b :: bs => blocks n ++ ([call p (w+1) b] ++ splice blocks (n+1) bs)

variable (h : Tape p) (T : Table p) (mode : AddressWire.Mode p w)
local notation "run" => fun xs => Assembly.gate h T (mode xs)

/-- Compare just this slot at the current coherent state. Recurse on the
state following the reference slot and the intervening raw query. -/
def Agrees (blocks : ℕ → Block p w) : ℕ → List (Unitary K) → List Bool → State K → Prop
  | n, us, [], v => run (blocks n) v = us.headD one v
  | n, us, b :: bs, v => run (blocks n) v = us.headD one v ∧
      Agrees blocks (n+1) us.tail bs (run [call p (w+1) b] (us.headD one v))

theorem splice_correct (ev : Executes h T mode)
    (blocks : ℕ → Block p w) (n : ℕ) (us : List (Unitary K)) (bs : List Bool)
    (v : State K) (ok : Agrees h T mode blocks n us bs v) :
    run (splice blocks n bs) v =
      Assembly.gate h T (Item.execute mode (Item.weave us bs)) v := by
  induction bs generalizing n us v with
  | nil => exact ok
  | cons b bs ih =>
    rw [Agrees] at ok
    change Assembly.gate h T (mode (blocks n ++ ([call p (w+1) b] ++ splice blocks (n+1) bs))) v = _
    rw [ev.append,ev.append,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply]
    dsimp only at ok
    rw [ok.1]
    exact ih _ _ _ ok.2

theorem substitute (ev : Executes h T mode)
    (first : Block p w) (blocks : ℕ → Block p w) (us : List (Unitary K)) (bs : List Bool)
    (v : State K) (ok : Agrees h T mode blocks 0 us bs (run first v)) :
    Assembly.gate h T (mode (first ++ splice blocks 0 bs)) v =
      Assembly.gate h T (Item.combine mode first (Item.weave us bs)) v := by
  rw [ev.append,LinearIsometryEquiv.trans_apply]
  exact splice_correct h T mode ev blocks 0 us bs _ ok

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Slot
