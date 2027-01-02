import AddressCompact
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
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Wired
open AddressWire Compact Compact.Placement PublicGen
open UniformCircuit.Routine.Streaming (Counter atReg)
open AddressWire.Binary (encode)
open AddressWire.Binary.Framing (atProbe)
local notation "In" => MatrixOracle.Packed.PacketBits p users caps
local notation "F" => ofFamily a sz
variable (plan : ∀ i pkt, Plan a sz i pkt)

private def Final {A : Type} {bit : A → Bool} {n : ℕ} (m : PortMap A bit n) :=
  m.signal.val + 1 = n

private theorem resize_final {A : Type} {bit : A → Bool} {n d : ℕ}
    {m : PortMap A bit n} {h : n = d} (hm : Final m) : Final (m.resize h) := by
  subst d
  exact hm

private theorem left_final {A D : Type} {bit : A → Bool} {n d : ℕ}
    {m : PortMap A bit n} {b : D ↪ Bits d} (hm : Final m) : Final (m.left b) := by
  change d + m.signal.val + 1 = d + n
  rw [Nat.add_assoc,show m.signal.val+1 = n from hm]

private theorem pack_final (p : Profile) (w u q l s n : ℕ) :
    Final (packBoard p w u q l s n) := by
  unfold packBoard
  dsimp only
  iterate 7 apply left_final
  rfl

private theorem board_final : Final (layoutBoard a sz j) := by
  unfold layoutBoard
  exact resize_final (pack_final _ _ _ _ _ _ _)

theorem indicator_final : (indicator a sz j).val + 1 = placeWidth a sz j := by
  rw [indicator,Fin.val_castAdd]
  exact board_final a sz j

theorem probes_length : (listing a sz plan j z).probes.length = Q+Q := by
  change (plan j z).steps.list.length = Q+Q
  rw [Steps.length,Slim.run_eq]
  exact List.length_ofFn

def count : Counter In 0 (fun i t _ => (listing a sz plan i t).probes.length) :=
  (Counter.unary ((Expr.q+Expr.q).gen F).generate 1).congr
    (by intro i t r _;rw [one_mul,probes_length];rfl)

def offsetExpr (p : Profile) : PublicGen.Expr :=
  let row := PublicGen.Expr.lit (rowBits p)
  let key := 1 + (Expr.seed + Expr.seed)
  let select := Expr.port + Expr.selector (2*Expr.q)
  let ports := Expr.u*Expr.out + 3*(Expr.hash+Expr.out)
  let reserve := Expr.u*Expr.field + Expr.tail
  let memory := Expr.port + Expr.span
  let work := reserve + (Expr.port+(memory+(Expr.port+3)))
  let hw := (key+row+Expr.slots) + ((1+Expr.addr)+(Expr.payload+(row+work)))
  select + (ports+hw)

private theorem offset_add (a b c d e f g h : ℕ) :
    a+(b+(c+(d+(e+(f+(g+h)))))) + 1 =
    a+(b+(c+(d+(e+(f+((g+1)+h)))))) := by omega

theorem offset_eq : (offsetExpr p).eval F j = (indicator a sz j).val := by
  apply Nat.add_right_cancel (m:=1)
  rw [indicator_final,placeWidth]
  let row := PublicGen.Expr.lit (rowBits p)
  exact offset_add
    ((Expr.port + Expr.selector (2*Expr.q)).eval F j)
    ((Expr.u*Expr.out + 3*(Expr.hash+Expr.out)).eval F j)
    ((1+(Expr.seed+Expr.seed)+row+Expr.slots).eval F j)
    ((1+Expr.addr).eval F j) (Expr.payload.eval F j) (row.eval F j)
    ((Expr.u*Expr.field+Expr.tail).eval F j)
    ((Expr.port+((Expr.port+Expr.span)+(Expr.port+3))).eval F j)

def signal : Counter In 0 (fun i t _ => (listing a sz plan i t).signal.val) :=
  (Counter.unary ((offsetExpr p).gen F).generate 1).congr
    (by intro i t r _;rw [one_mul,offset_eq];rfl)

structure Bodies where
  boot : Routine.Streaming.Script In 0 (fun i z _ => encode (listing a sz plan i z).boot)
  before : Routine.Streaming.Script In 2 (fun i z r =>
    encode (atProbe (listing a sz plan i z).probes (atReg 1 r)).before)
  test : Routine.Streaming.Script In 2 (fun i z r =>
    encode (atProbe (listing a sz plan i z).probes (atReg 1 r)).test)
  oracle : Routine.Streaming.Script In 2 (fun i z r =>
    encode (atProbe (listing a sz plan i z).probes (atReg 1 r)).oracle)
  tail : Routine.Streaming.Script In 0 (fun i z _ => encode (listing a sz plan i z).tail)

def Bodies.printers (b : Bodies a sz plan) : Printers a sz plan where
  count := count a sz plan
  signal := signal a sz plan
  boot := b.boot
  before := b.before
  test := b.test
  oracle := b.oracle
  tail := b.tail

end Wired
end
end Frodo.Security.SeedOnly.UniformGate.Free
