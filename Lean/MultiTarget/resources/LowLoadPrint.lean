import LowLoadCode
import RoutePrint
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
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
open UniformCircuit.Routine.Streaming
open Routed.Joint.Switch.Focus (missing plan formulaGates index0 safe)
open Formula (Scanned)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
    {d : ℕ}
local notation "In" => packetInput p users caps true
local notation "G" => formulaGates p
local notation "zero₀" => missing p
local notation "D" => placeWidth a sz
attribute [local irreducible] placeWidth

variable {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (2*(a.uniform.time j+a.uniform.time j)+2)}
    (slot : Counter (packetInput p users caps true) d (fun j z r => (i j z r).val))

open Route (Feed pinExpr Tap plug fromTap feedReader usersCount dataCount orderPrint)
variable {f : ∀ j, Packet p (users j) (caps j) → List ℕ → ℕ}
    (idx : Counter (packetInput p users caps true) d f)
local notation "v₀" => fun j z r => index0 (users j) (f j z r)
local notation "start" => fun j => portWidth p + (users j*3 + dataBits p (users j))

def routedReader (e : Expr (Feed p)) : Scanned In d zero₀ (fun j z r =>
    plan p (fun t => (Route.wire a sz j (i j z r) t).val) (plug (fromTap z (v₀ j z r)) e)) := by
  induction e with
  | var b =>
    let sc := feedReader a sz (L:=fun _ => 0) (Counter.const 0) (i:=i) slot idx b
    simp only [Nat.zero_add] at sc
    exact sc
  | bit b => exact Scanned.bit G (Read.const b)
  | lut g _ _ _ l m n => exact Scanned.lut G (Read.const g) l m n

def pinPrint (b : Pin p) : Script In d (fun j z r =>
    AddressWire.Binary.encode (pinCode a sz j z (i j z r) (v₀ j z r,b))) := by
  let k := ((usersCount a sz (d:=d)).mul (Counter.const 3)).add (dataCount a sz)
  let startAt := (Counter.const (portWidth p)).add k
  refine Route.placePrint (p:=p) (w:=D) (I:=fun j => Tap p (users j))
    (e:=fun j z r => Route.operandExpr z (v₀ j z r,b))
    (s:=fun j z r => Route.wire a sz j (i j z r))
    (t:=fun j z r => src a sz j (v₀ j z r,b))
    (tmp:=fun j z r t => tmp a sz j (Fin.castLE (operand_fits z (v₀ j z r,b)) t))
    (base:=start) (routedReader a sz (i:=i) slot idx (pinExpr p b))
    ((Counter.const (portWidth p)).add (((usersCount a sz).mul (Counter.const 3)).add
      ((Counter.const (Rank.position b)).add
        ((Counter.const (Fintype.card (Pin p))).mul (safe idx sz.users))))) startAt ?_
  intro j z r v
  exact (Nat.add_assoc (portWidth p) (users j*3+dataBits p (users j)) v.val).symm

def loadPrint : Script In d (fun j z r => AddressWire.Binary.encode (load a sz j z (i j z r))) :=
  orderPrint (p:=p) (w:=D) (U:=users)
    (xs:=fun j z r => pinCode a sz j z (i j z r)) (usersCount a sz)
    (pinPrint a sz (i:=fun j z r => i j z (r.drop 2)) (slot.weakenBy 2)
      (Counter.reg (d:=d+2) ⟨1,by omega⟩))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
