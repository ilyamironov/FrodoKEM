import PublicDecisionTemp
import PublicDecisionSlot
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
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub


namespace Decision
open UniformCircuit.Routine.Streaming
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.PackedDetector (A F)
open Source.Adaptive.Readout.Hardware (route Room0 single)
open Joint.Switch.Focus (missing plan formulaGates fields fields_emit plan_size reverseTag)
open Address (layout pos number)
open Expr (K)
open Formula (Scanned Item)
variable (x : Input) [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)] {d : ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
variable {s v : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}

open Source.Adaptive.Readout (both eqBit disj)
open Joint.Switch.Focus (plan_disj)
open WideRead (workPin dirtyPin lanePin finalGate detector)

/-! The terminal decision reads the selected work bit with a one-hot
test. A separate dirty bit excludes the failed histories. -/

def result : Scan x d (fun _ _ _ => finalGate) := by
  let j := each x d
  let mode := Scanned.leaf G (zero:=Z) ((number x (d+2) chooseBase).add j)
  let work := Scanned.leaf G (zero:=Z) ((number x (d+2) workBase).add j)
  let enable := Scanned.lut G (Read.const (fun (a b _ : Bool) => a && b))
    mode work (Scanned.bit G (Read.const false))
  let first := leaf x (wire:=fun _ _ _ => dirtyPin) (number x d dirtyBase)
    (fun i z _ => dirty_eq x i z)
  let pin : Counter In d (fun i _ _ => x.w i+1) := number x d (Expr.w+1)
  refine conj x (eqFalse x first) (b:=fun i _ _ =>
    disj (fun j : Fin (x.w i+1) => both (.var (.inl (.inr (.inl j)))) (.var (workPin j)))
      (List.finRange (x.w i+1))) ?_
  refine (Scanned.vector G pin enable).congr ?_
  intro i z r _
  dsimp only
  rw [plan_disj,List.finRange,List.map_ofFn,Formula.vector]
  apply congrArg (Formula.disj G)
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply,both,plan,choose_eq,work_eq]
  rfl

def opcode (j : Fin 2) : Scan x d (fun _ _ _ => .var (.inl (.inl j))) :=
  leaf x (wire:=fun _ _ _ => .inl (.inl j))
    ((number x d Address.bankEnd).add (Counter.const j.val)) (fun i z _ => op_eq x i z j)

def decideRow : Scan x d (fun _ z _ => detector z) :=
  let lane := leaf x (wire:=fun _ _ _ => lanePin) (number x d laneBase)
    (fun i z _ => lane_eq x i z)
  mux x (opcode x 0) lane (mux x (opcode x 1) (scanUsers x) (result x))

variable (i : ℕ) (z : Packet x.p (x.u i) (x.c i))

def program : PulseEmit.Program x.p x.u x.c (Loader.width x) :=
  fun i z _ => (WideRead.check z (x.w i)).emit (WideRead.second (layout x i z)) (Header x.p)

private theorem unit_order : Rank.ordered Unit = [()] := by
  have h := Rank.length_ordered Unit
  rw [Fintype.card_unit] at h
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp h
  rw [ha]

open Source.Adaptive.Readout.Hardware (Wiring)
private theorem issued_single {I : Type} {w : ℕ} (p : Profile)
    (e : NormalForm.BitCircuit.Expr I) (a : Wiring I Unit (Room0 (fun _ : Unit => e)) (w+1))
    (base : ℕ) (ordered : ∀ j, (a.tmp j).val = base + j.val) :
    let b := plan p (fun i => (a.src i).val) e
    let dst := (a.dst ()).val
    ((single (fun _ : Unit => e)).emit a (Header p)).map fields =
      Formula.finish (formulaGates p) reverseTag b (Formula.bank base dst b.size) dst := by
  intro b dst
  let h := route (fun _ : Unit => e) a
  change ((Rank.ordered Unit).flatMap (h.issue (Header p))).map fields = _
  rw [unit_order,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  unfold b
  rw [plan_size]
  exact fields_emit (p:=p) e h.src (h.dst ()) (h.tmp ∘ h.mem ()) base
    (fun j => ordered (h.mem () j))

omit [∀ i, NeZero (x.c i)] in
theorem issued (r : List ℕ) :
    let e := plan x.p (pos x i z) (detector z)
    let dst := Loader.width x i
    (program x i z r).map fields = Formula.finish G reverseTag e
      (Formula.bank (temp x i) dst e.size) dst := by
  exact issued_single x.p (detector z (w:=x.w i)) (WideRead.second (layout x i z))
    (temp x i) (temp_eq x i z)

def reader (d : ℕ) : Indexed In d Z (fun i z r => (program x i z r).map fields) :=
  let out : Counter In d (fun i _ _ => Loader.width x i) :=
    ((number x d Expr.detector).sub (Counter.const 1)).congr
      (by intro i z r _;rw [Expr.detector_eq,Nat.add_sub_cancel])
  let a := decideRow (d:=d) x
  (Scanned.finish G a (a.bank (scratch x d) out) out reverseTag rfl).congr
    (fun i z r _ => (issued x i z r).symm)

def ops (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) :=
  WideRead.suffixOps (layout x i z)

def printer : Uniform (PacketBits x.p x.u x.c) (fun i z => SynthReader.bits (ops x i z)) :=
  (Binary.stream (program x) (reader x 0)).uniform

theorem generated :
    let f := printer x
    f.machine.emits i (serial true z) (f.time i) (SynthReader.bits (ops x i z)) :=
  (printer x).generates i z

end Decision
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
