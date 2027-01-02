import LowCircuit
import LowReader
import RoutePrintPin
import RouteOrderPrint

/-! Indexed loops for the marker's three per-user probes and the final decision.
The stack is reused by every probe and then by the decision formula. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Source.Adaptive.Readout (Rank)
open UniformCircuit.Routine.Streaming
open Routed.Joint.Switch.Focus (index0 index0_val safe)
open AddressWire.Binary (encode_append)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] placeWidth

section
variable {p : Profile} {X : ℕ → Type} {input : ∀ j, X j → List Bool} {d : ℕ}
  {w U : ℕ → ℕ} [∀ j, NeZero (U j)]
  {xs : ∀ j, X j → List ℕ → Fin (U j) × Fin 3 → List (AddressWire.Instr p (w j+1))}
  (count : Counter input d (fun j _ _ => U j))
  (pr : ∀ b : Fin 3, Script input (d+2) (fun j x r =>
    AddressWire.Binary.encode (xs j x (r.drop 2) (index0 (U j) (atReg 1 r), b))))

private def probesPrint : (bs : List (Fin 3)) → Script input (d+2) (fun j x r =>
    AddressWire.Binary.encode ((bs.map (Prod.mk (index0 (U j) (atReg 1 r)))).flatMap (xs j x (r.drop 2))))
  | [] => Script.fixed []
  | b :: bs => ((pr b).append (probesPrint bs)).congr (by
      intro j x r _
      rw [List.map_cons,List.flatMap_cons,encode_append])

def visitsPrint : Script input d (fun j x r => AddressWire.Binary.encode ((visits (U j)).flatMap (xs j x r))) :=
  let body := probesPrint (xs:=xs) pr (List.finRange 3)
  (Script.each count (g:=fun j x r k => AddressWire.Binary.encode
      (((List.finRange 3).map (Prod.mk (index0 (U j) k))).flatMap (xs j x r)))
    body (by intros; rfl)).congr (by
      intro j x r _
      simp only [index0_val,visits,AddressWire.Binary.encode,List.flatMap_assoc]
      rw [List.flatMap_def,List.finRange,List.finRange,List.map_ofFn]
      rfl)

end
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
    {d : ℕ}
local notation "In" => packetInput p users caps true
local notation "D" => placeWidth a sz
local notation "B" => fun j => dataBits p (users j)
variable {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (2*(a.uniform.time j+a.uniform.time j)+2)}
    (slot : Counter (packetInput p users caps true) d (fun j z r => (i j z r).val))

local notation "bd" => fun j z r => circuit a sz j (i j z r)
local notation "start" => fun j => portWidth p + (users j*3 + B j)

def decideHitPrint : Script In d (fun j z r => AddressWire.Binary.encode (decideHit (bd j z r))) := by
  let count := Route.usersCount a sz (d:=d)
  let base := (Counter.const (portWidth p)).add
    ((count.mul (Counter.const 3)).add (Route.dataCount a sz))
  refine summaryPrint p users (w:=D) (L:=fun _ => portWidth p) (base:=start)
    (s:=fun j _ _ => memo a sz j) (t:=fun j z r => Route.flag a sz j (i j z r))
    (tmp:=fun j z r => aux (bd j z r)) count (Counter.const (portWidth p))
    (Route.flagNumber a sz slot) base (by intros; rfl) ?_
  intro j z r v
  exact (Nat.add_assoc (portWidth p) (users j*3+B j) v.val).symm

variable {f : ∀ j, Packet p (users j) (caps j) → List ℕ → ℕ}
    (idx : Counter (packetInput p users caps true) d f)
local notation "v₀" => fun j z r => index0 (users j) (f j z r)

def probeIn (b : Pin p) :
    Counter In d (fun j z r => (src a sz j (v₀ j z r,b)).val) :=
  let k := (Counter.const (Rank.position b)).add
    ((Counter.const (Fintype.card (Pin p))).mul (safe idx sz.users))
  (Counter.const (portWidth p)).add
    (((Route.usersCount a sz).mul (Counter.const 3)).add k)

def probeOut (b : Fin 3) :
    Counter In d (fun j z r => (memo a sz j (v₀ j z r,b)).val) :=
  (Counter.const (portWidth p)).add ((Counter.const (Rank.position b)).add
    ((Counter.const (Fintype.card (Fin 3))).mul (safe idx sz.users)))

def probeTmp (b : Fin 3) (v : Fin (4*height (probe p b))) :
    Counter In d (fun j z r => (frames (bd j z r) b v).val) :=
  let k := ((Route.usersCount a sz (d:=d)).mul (Counter.const 3)).add (Route.dataCount a sz)
  (Counter.const (portWidth p)).add (k.add (Counter.const v.val))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
