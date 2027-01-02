import MonitorOracleCost
import MonitorOracleCharge
import MonitorOracleFlip

/-! A metered specialization of the mask printer. The six intervals
are proved to be in range, so each X gate needs only the public
expression counter and two copies of its unary encoding. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n m w : ℕ}
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))

local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
namespace Compact
open Compact.Placement
open AddressWire (Plan Fragment)
attribute [local irreducible] AddressWire.Bridge.exchange
namespace OracleKernel
open PublicGen
open UniformCircuit.Routine.Streaming (Counter)
open MatrixOracle.Packed (PacketBits)
open Figure5LimitedEncoding (bits)
open AddressWire.Binary (encode encode_append)
local notation "In" => PacketBits p users caps
local notation "X" => ofFamily a sz
local notation "size" => placeWidth a sz
local notation "script" => UniformCircuit.Routine.Streaming.Script

namespace Start
open AddressWire.Mask (selected)
open PublicGen.Traces (wire start)
open AddressWire.Print (meter meter_append meter_congr replyFee)
open MatrixOracle.Demand.Binary (stride)
open UniformCircuit.Routine.Streaming

def Fits (e : Expr) (k : ℕ) := ∀ i, e.eval X i + k ≤ size i

theorem offsets :
    Fits a sz 0 (portWidth p) ∧
    Fits a sz firstPort (bits p+p.secBytes*8) ∧
    Fits a sz secondPort (bits p+p.secBytes*8) ∧
    Fits a sz privateStart (bits p+p.secBytes*8) ∧
    Fits a sz publicStart (keyBits p+rowBits p) ∧
    Fits a sz (tailPort p) (portWidth p) := by
  have all (i : ℕ) :
      (0 : Expr).eval X i + portWidth p ≤ size i ∧
      firstPort.eval X i + (bits p+p.secBytes*8) ≤ size i ∧
      secondPort.eval X i + (bits p+p.secBytes*8) ≤ size i ∧
      privateStart.eval X i + (bits p+p.secBytes*8) ≤ size i ∧
      publicStart.eval X i + (keyBits p+rowBits p) ≤ size i ∧
      (tailPort p).eval X i + portWidth p ≤ size i := by
    let sel := (Expr.selector (2*Expr.q)).eval X i
    let y := bits p+p.secBytes*8
    let k := users i*(p.secBytes*8)
    let u := portWidth p + sel
    let t := u+(k+(y+y))
    let work := ((Expr.u*Expr.field + Expr.tail).eval X i+1) +
      (portWidth p + ((Expr.port + Expr.span).eval X i + (portWidth p+3)))
    let l := keyBits p+rowBits p+Expr.slots.eval X i
    let m := 1+addressWidth p
    let payload := Expr.payload.eval X i
    have eq : size i = u + ((k+3*y) + (l+(m+(payload+(rowBits p+work))))) := by
      change u + ((users i*(8*p.secBytes)+3*(bits p+8*p.secBytes)) +
        (l+(m+(payload+(rowBits p+work))))) = _
      rw [Nat.mul_comm 8 p.secBytes]
    change 0 + portWidth p ≤ size i ∧
      u+k+y ≤ size i ∧ u+k+y+y ≤ size i ∧ t+y ≤ size i ∧
      t+y+(keyBits p+rowBits p) ≤ size i ∧
      t+y+l+m+payload+rowBits p+(portWidth p+3)+portWidth p ≤ size i
    omega
  exact ⟨fun i => (all i).1,fun i => (all i).2.1,fun i => (all i).2.2.1,
      fun i => (all i).2.2.2.1,fun i => (all i).2.2.2.2.1,fun i => (all i).2.2.2.2.2⟩

variable (d : ℕ) (e : Expr) (h : Fits a sz e n)

def loc (e : Expr) (j : Fin n) (i : ℕ) := wire (size i) (e.eval X i+j.val)

include h in
theorem loc_val (j : Fin n) (i : ℕ) :
    (loc a sz e j i).val = e.eval X i + j.val :=
  Traces.wire_val (lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (h i))

def step (j : Fin n) :
    script In d (fun i _ _ => AddressWire.Binary.line
      (.legacy (AddressWire.Print.Flip.gate p (loc a sz e j i)))) :=
  AddressWire.Print.Flip.print (W:=size) (pos:=fun i _ _ => loc a sz e j i)
    (pin a sz d e j.val (loc_val a sz e h j)) p

theorem encoded_cons (p : Profile) (w x j : ℕ) (js : List ℕ) :
    encode (start p w x (j::js)) =
      AddressWire.Binary.line (.legacy (AddressWire.Print.Flip.gate p (wire w (x+j)))) ++
      encode (start p w x js) := by
  change AddressWire.Binary.encode (.legacy (AddressWire.Print.Flip.gate p (wire w (x+j))) ::
    start p w x js) = _
  exact List.flatMap_cons

def sweep : (js : List (Fin n)) →
    script In d (fun i _ _ => encode (start p (size i) (e.eval X i) (js.map Fin.val)))
  | [] => .fixed []
  | j::js => ((step a sz d e h j).append (sweep js)).congr (by
    intro i v r _
    rw [List.map_cons,encoded_cons]
    rfl)

def chunkPrice (x : PublicGen.Input) (e : Expr) (n i R : ℕ) :=
  let b := e.price x i + 2*(n+1)
  let cost := replyFee (stride x.p) (tableSize b) (LengthMeter.clock i b b R) R
  n*cost+2

theorem sweep_bound (js : List (Fin n)) (i R : ℕ) :
    let b := e.price X i + 2*(n+1)
    let cost := replyFee (stride p) (tableSize b) (LengthMeter.clock i b b R) R
    meter (sweep a sz d e h js) i R ≤ js.length*cost+2 := by
  intro b cost
  induction js with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact le_rfl
  | cons j js ih =>
    have head : meter (step a sz d e h j) i R ≤ cost := by
      apply AddressWire.Print.Flip.cost
      apply pin_bound
      unfold b
      have := j.isLt
      omega
    rw [sweep,meter_congr,meter_append,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add head ih).trans_eq (by omega)

def fieldPrint (v : Bits n) :
    script In d (fun i _ _ => encode (trace p (size i) (e.eval X i) v)) :=
  sweep a sz d e h (selected v)

theorem field_bound (v : Bits n) (i R : ℕ) :
    meter (fieldPrint a sz d e h v) i R ≤ chunkPrice X e n i R :=
  (sweep_bound a sz d e h (selected v) i R).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (bound v)) _)

def fast : script In d (fun i v _ => encode (startMask a sz i v)) := by
  let t := offsets a sz
  exact ((fieldPrint a sz d 0 t.1 (hdr p)).append
    (((fieldPrint a sz d firstPort t.2.1 (priv p)).append
      (fieldPrint a sz d secondPort t.2.2.1 (priv p))).append
      ((fieldPrint a sz d privateStart t.2.2.2.1 (priv p)).append
        ((fieldPrint a sz d publicStart t.2.2.2.2.1 (pub p)).append
          (fieldPrint a sz d (tailPort p) t.2.2.2.2.2 (hdr p)))))).congr (by
    intro i v r _
    rw [layout,marks]
    simp only [encode_append,show (0 : Expr).eval X i = 0 from rfl])

def maskPrice (x : PublicGen.Input) (i R : ℕ) :=
  let t := portWidth x.p
  let m := bits x.p+x.p.secBytes*8
  let n := keyBits x.p+rowBits x.p
  chunkPrice x 0 t i R +
    ((chunkPrice x firstPort m i R + chunkPrice x secondPort m i R) +
      (chunkPrice x privateStart m i R +
        (chunkPrice x publicStart n i R + chunkPrice x (tailPort x.p) t i R)))

theorem fast_bound (i R : ℕ) :
    meter (fast a sz d) i R ≤ maskPrice X i R := by
  unfold fast
  simp only [meter_congr,meter_append]
  exact Nat.add_le_add (field_bound ..)
      (Nat.add_le_add (Nat.add_le_add (field_bound ..) (field_bound ..))
        (Nat.add_le_add (field_bound ..) (Nat.add_le_add (field_bound ..) (field_bound ..))))

end Start
end OracleKernel
end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
