import ReserveSchedule
import JointBody
import MonitorPoly
import MonitorPrice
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
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Free.Aux p U × Port p × P
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "aligned" => BitRecord.Select.aligned p
local notation "alg" => Free.prefixGate cx W Q k₀ ℓ (d:=2*Q) le_rfl z aligned le_rfl
local notation "emb" => fun x => Route.pad a sz j (Wired.embed a sz j z (initial p N,x))
local notation "d₀" => Route.width a sz j
local notation "reg" => AddressWire.Space p (d₀+1)
local notation "flat" => Flat.code a sz j z
attribute [local irreducible] placeWidth Route.pool

open PublicGen
local notation "X" => ofFamily a sz
local notation "detector" => Detector.size p W U (caps j) Q
local notation "mid" => middle a sz j z AddressWire.run
local notation "schedule₀" => Reserve.schedule a sz j z AddressWire.run mid

/-- One bound on the syntactic leaves of a phase. The 25 fixed layers of
the normalized suffix are still charged at the local-unitary rate. -/
def phaseSize :=
  4*Q*(Flat.gates a j + 75 + overhead.eval X j + 2) + 1

def blockSize := portWidth p + 1 + phaseSize a sz j + (detector + 1)

private theorem woven_size {n : ℕ} (us : List (Unitary (Reg p (n+1)))) (bs : List Bool) :
    (Item.execute AddressWire.run (Item.weave us bs)).leaves = 3*bs.length+2 := by
  induction bs generalizing us with
  | nil => rfl
  | cons b bs ih =>
    change 1 + ((AddressWire.run [call p (n+1) b]).leaves +
      (Item.execute AddressWire.run (Item.weave us.tail bs)).leaves) = _
    rw [AddressWire.run_size,List.length_singleton,ih,List.length_cons]
    omega

theorem middle_length : (mid).leaves ≤ Flat.gates a j + 75 := by
  change (AddressWire.run flat).leaves +
    (Item.execute AddressWire.run (Item.weave (slots a sz j z) tags)).leaves ≤ _
  rw [AddressWire.run_size,woven_size,tags_length]
  have bound := (Flat.physical a sz j z 0).1
  omega

private theorem cascade_size {I : Type} [Fintype I] (f : ℕ → Program p I)
    (n limit : ℕ) (h : ∀ i, (f i).leaves ≤ limit) :
    (Free.cascade f n).leaves ≤ n*limit+1 := by
  induction n generalizing f with
  | zero => rw [Nat.zero_mul]; exact le_rfl
  | succ n ih =>
    change (f 0).leaves + (Free.cascade (fun i => f (i+1)) n).leaves ≤ _
    rw [Nat.succ_mul,Nat.add_comm (n*limit),Nat.add_assoc]
    exact Nat.add_le_add (h 0) (ih _ (fun i => h _))

theorem phase_size (mode pos : ℕ) :
    (Reserve.pass a sz j z AddressWire.run mid mode pos).leaves ≤ phaseSize a sz j := by
  apply cascade_size
  intro i
  let r := [i,pos,mode]
  let around := fun b => Route.lift a sz j (Select.routed a sz j z r b)
  change (AddressWire.run (around false)).leaves + (mid).leaves +
      (AddressWire.run (around true)).leaves ≤ _
  have f := selector_length a sz j z r false
  have g := selector_length a sz j z r true
  obtain ⟨hin,hout⟩ := Routing.lengths a sz j
  have inner := middle_length a sz j z
  have e (b : Bool) : (AddressWire.run (around b)).leaves =
      (Routing.enter a sz j).length + (selector a sz b j z r).length +
      (Routing.leave a sz j).length + 1 := by
    dsimp only [around]
    rw [AddressWire.run_size,Route.lift_length,Select.routed,List.length_append,List.length_append]
  rw [e false,e true]
  change _ ≤ Flat.gates a j + 75 +
    (4*(Routing.records.eval X j+3*Expr.payload.eval X j)+2*Expr.sweep.eval X j) + 2
  omega

theorem bounded_parts : (schedule₀).Small (blockSize a sz j) := by
  have ready (idx : Option ℕ) :
      (AddressWire.run (Route.lift a sz j (Detector.code a sz j z idx))).leaves ≤ detector + 1 := by
    rw [AddressWire.run_size,Route.lift_length]
    exact Nat.add_le_add_right (Detector.length a sz j z idx) 1
  have left : portWidth p + 1 + phaseSize a sz j ≤ blockSize a sz j :=
    Nat.le_add_right _ _
  have right : detector + 1 ≤ blockSize a sz j := Nat.le_add_left _ _
  have ph (m k : ℕ) := (phase_size a sz j z m k).trans
    ((Nat.le_add_left _ (portWidth p+1)).trans left)
  refine ⟨?_,(ready none).trans right,?_⟩
  · change (AddressWire.run (Route.lift a sz j (Routing.init a sz j))).leaves +
      (Reserve.pass a sz j z AddressWire.run mid 0 0).leaves ≤ _
    rw [AddressWire.run_size,Route.lift_length]
    exact (Nat.add_le_add (Nat.add_le_add_right (Routing.init_length a sz j) 1)
      (phase_size a sz j z 0 0)).trans left
  · intro cell hc₀
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc₀
    exact ⟨ph 1 i.val,(ready (some i.val)).trans right,ph 2 i.val⟩

theorem block_poly : Poly (blockSize a sz) := by
  have oh := (overhead.good (fixed_input X)).value
  have det := (Detector.sizeExpr.good (fixed_input X)).value
  have fl := (Flat.dimensions a sz (Poly.const 0)).1
  have one := Poly.const 1
  have ph : Poly (phaseSize a sz) := (((Poly.const 4).mul a.uniform.polynomial).mul
    (((fl.add (Poly.const 75)).add oh).add (Poly.const 2))).add one
  exact ((Poly.const (portWidth p+1)).add ph).add (det.add one)


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
