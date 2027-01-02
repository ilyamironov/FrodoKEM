import FreePrice

/-! The selection suffix in the public interpreter's own layout.
The program is fixed before the private coefficients or the shared table
are supplied. The column identity includes all scratch registers. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.SelectCost
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout Physical
open Coherent Coherent.Synth
open FreeDetect (Port clear)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c d t : ℕ} [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
variable [NeZero u] [NeZero c]
variable (cx : Address (Derive p) (addressWidth p)) (w q k l n : ℕ) (le : d ≤ 2*q)
    (z : Packet p u c) (hk : SynthField.need p w ≤ k)
local notation "P" => Coherent.Synth.Hardware p w u q k l
local notation "A" => Register p n × Aux p u × Port p × P
local notation "M" => 2*(q+q)+2
local notation "emb" => (fun x : P => (initial p n,zero p u,clear p,x))

def program : Program p A :=
  (suffixGate cx w q k l le z hk).reserve (Register p n)

local notation "prog" => program cx w q k l n le z hk
variable (coin : Coins p t) (T : Table p)

def seeded : Shared.Circuit p A := (prog).lower (PrivateCoins.eval coin)

local notation "code" => seeded cx w q k l n le z hk coin
local notation "spec" => scan cx w q k l le coin z hk

theorem along (h : Tape p) (he : PrivateCoins.eval coin = h) :
    Along emb ((spec).run T) (Assembly.gate h T prog) := by
  have a := chain (chain (freeScan_ok cx w q k l le z hk coin h T he)
    (extra_ok _ (clear p) h T)) (extra_ok _ (clear p) h T)
  have b := chain a (move_ok (scanOrder p u P) _ h T)
  have c := chain b (extra_ok _ (initial p n) h T)
  exact c

theorem realizes : Along emb ((spec).run T) ((code).run T) :=
  along cx w q k l n le z hk coin T _ rfl

def ket {X : Type} [Fintype X] (x : X) (v : ℂ) : State X := EuclideanSpace.single x v

theorem column (x : P) :
    (code).run T (ket (emb x) 1) =
      ∑ y, ket (emb y) ((spec).run T (ket x 1) y) :=
  (realizes cx w q k l n le z hk coin T).column
    (fun _ _ e => congrArg (fun i : A => i.2.2.2) e) x

theorem calls : (prog).calls = 4*u := by
  rw [program,Program.reserve_calls,suffixGate,move_calls]
  erw [Program.reserve_calls,Program.reserve_calls,freeScan_calls]

theorem price (v x y : ℕ) :
    (prog).weighted v x y = 4*u*v + 4*M*x + (6*M+5+2*u+2)*y := by
  rw [program,Program.weighted_reserve,suffixGate,FreeDetect.move_price]
  erw [Program.weighted_reserve,Program.weighted_reserve,freeScan_price]

theorem queries (h : Tape p) : ((prog).lower h).queries = 4*M := by
  rw [Shared.Circuit.queries,Program.weighted_lower,price]
  ring

theorem locals (h : Tape p) : ((prog).lower h).locals = 4*u + (6*M+5+2*u+2) := by
  rw [Shared.Circuit.locals,Program.weighted_lower,price]
  ring

end
end Frodo.Security.SeedOnly.UniformGate.Free.SelectCost
