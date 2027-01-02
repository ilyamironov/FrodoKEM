import RouteFeedPrint
import RoutePlacePrint
import RouteCircuit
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
local notation "size₀" => width a sz
local notation "B" => fun j => dataBits p (users j)
local notation "K" => fun j => pool p (users j)
local notation "O" => fun j => offset p (users j)
attribute [local irreducible] placeWidth

variable {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (2*(a.uniform.time j+a.uniform.time j)+2)}
    (slot : Counter (packetInput p users caps true) d (fun j z r => (i j z r).val))

def dataCount : Counter In d (fun j _ _ => B j) :=
  (usersCount a sz).mul (Counter.const (Fintype.card (Pin p)))

def offsetCount : Counter In d (fun j _ _ => O j) :=
  let c := Counter.const (input:=In) (d:=d)
  let u := usersCount a sz (d:=d)
  let earlier := u.mul (c (sameBound p+2))
  let outer := ((c (sameBound p+bodyBound p)).add earlier).add (c 4)
  let s := ((u.mul (c (askBound p+1))).add (u.mul outer)).add (c 1)
  let route := ((c 4).mul (((c 3).mul u).add (c 71))).add (c 1)
  (dataCount a sz).add (((c 3).mul (s.add route)).add (c 2))

variable {f : ∀ j, Packet p (users j) (caps j) → List ℕ → ℕ}
    (idx : Counter (packetInput p users caps true) d f)

local notation "src" => fun j z r t => O j + Fin.val (wire a sz j (i j z r) t)
local notation "v₀" => fun j z r => index0 (users j) (f j z r)

def routedReader (e : Expr (Feed p)) : Scanned In d zero₀ (fun j z r =>
    plan p (src j z r) (plug (fromTap z (v₀ j z r)) e)) := by
  induction e with
  | var b => exact feedReader a sz (L:=O) (offsetCount a sz) (i:=i) slot idx b
  | bit b => exact Scanned.bit G (Read.const b)
  | lut g _ _ _ l m n => exact Scanned.lut G (Read.const g) l m n

def pinPrint (b : Pin p) : Script In d (fun j z r =>
    AddressWire.Binary.encode (pinCode a sz j z (i j z r) (v₀ j z r,b))) := by
  let user := safe idx sz.users
  let dest := (Counter.const (Rank.position b)).add ((Counter.const (Fintype.card (Pin p))).mul user)
  exact placePrint (p:=p) (w:=size₀) (I:=fun j => Tap p (users j))
    (e:=fun j z r => operandExpr z (v₀ j z r,b))
    (s:=fun j z r t => boardAt (B j) (K j) (wire a sz j (i j z r) t))
    (t:=fun j z r => inputAt (K j) (D j) (source (users j) (v₀ j z r,b)))
    (tmp:=fun j z r => workAt (B j) (D j) (operand_fits z (v₀ j z r,b)))
    (base:=B) (routedReader a sz (i:=i) slot idx (pinExpr p b))
    dest (dataCount a sz) (by intros; rfl)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
