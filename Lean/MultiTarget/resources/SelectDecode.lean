import SelectProgram
import SelectSchedule
import SelectBank
import SelectRow
import SelectWriteCommon

/-! Loop tags are consumed in program order. The public dimensions bound
the two loops. A reverse tag reuses the corresponding recorded operation.
The returned natural number counts the tags consumed. -/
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
set_option maxHeartbeats 185000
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

namespace Compact.Machine.SelectScan
open Compact.Placement
open AddressWire.Install (Moves)
open AddressWire (Plan Fragment)
attribute [local irreducible] AddressWire.Bridge.exchange placeWidth
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2


local notation "F" => Coherent.Pins.Code p W U Q → Bool
local notation "D" => Val (addressWidth p) → Bool
local notation "d" => placeWidth a sz j
local notation "reg" => AddressWire.Space p (d+1)
local notation "board" => Port p × Bank p U × P
local notation "anc" => (fun r : board => (initial p N,(Prod.fst (Prod.snd r),clear p,clear p),Prod.fst r,Prod.snd (Prod.snd r)))
local notation "E" => addressRegister a sz j z
local notation "e₀" => packed a sz j z
local notation "op₀" => lift e₀ (packed_inj a sz j z)
variable (h : Tape p) (T : Table p) (mode : AddressWire.Mode p (placeWidth a sz j))
variable (hp : Ports a sz j z h T mode)
local notation "SOp" => Free.SelectSchedule.Tag
open AddressWire (Instr)

def readFetch : List (Fin U) → List SOp → Option (Program p reg × List SOp)
  | [], ts => some (.block (.fixed (LinearIsometryEquiv.refl ℂ _)),ts)
  | i::is, .fetch::ts =>
    (readFetch is ts).map fun b => (.seq (fetch a sz j z mode i) b.1,b.2)
  | _::_, _ => none

def readRows : List (Fin M) → List SOp → Option (Program p reg × List SOp)
  | [], ts => some (.block (.fixed (LinearIsometryEquiv.refl ℂ _)),ts)
  | i::is, .test::ts =>
    (readRows is ts).map fun b => (.seq b.1 (row a sz j z mode i),b.2)
  | _::_, _ => none

theorem readFetch_ok (is : List (Fin U)) (ts : List SOp) :
    readFetch a sz j z mode is (List.replicate is.length .fetch ++ ts) =
      some (fetchAll a sz j z mode is,ts) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append,readFetch,ih]
    rfl

theorem readRows_ok (is : List (Fin M)) (ts : List SOp) :
    readRows a sz j z mode is (List.replicate is.length .test ++ ts) =
      some (rows a sz j z mode is,ts) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append,readRows,ih]
    rfl

def close : List SOp → Option (Program p reg × Program p reg)
  | .spread :: .record :: .unspread :: ts =>
    if ts = List.replicate M .untest ++ List.replicate U .unfetch then
      some (spread a sz j z, mode (SelectWrite.code a sz j))
    else none
  | _ => none

def interpretTags (ts : List SOp) : Option (Program p reg × ℕ) :=
  (readFetch a sz j z mode (List.finRange U) ts).bind fun front =>
  (readRows a sz j z mode (List.finRange M) front.2).bind fun rowsOut =>
  (close a sz j z mode rowsOut.2).bind fun tailPair =>
  let start := front.1.seq (rowsOut.1.seq tailPair.1)
  some (start.seq (tailPair.2.seq start.inverse),ts.length)

def read (raw : List Bool) :=
  (Free.SelectSchedule.decode raw).bind (interpretTags a sz j z mode)

theorem read_exact :
    interpretTags a sz j z mode (Free.SelectSchedule.schedule U Q) =
      some (let start := (fetchAll a sz j z mode (List.finRange U)).seq
                ((rows a sz j z mode (List.finRange M)).seq (spread a sz j z))
            (start.seq ((mode (SelectWrite.code a sz j)).seq start.inverse),2*U+8*Q+7)) := by
  have first := readFetch_ok a sz j z mode (List.finRange U)
  have second := readRows_ok a sz j z mode (List.finRange M)
  simp only [List.length_finRange] at first second
  unfold interpretTags
  rw [Free.SelectSchedule.length,Free.SelectSchedule.schedule,show 4*Q+2 = M by omega,first]
  simp only [Option.bind_some,second,List.cons_append,List.nil_append,close,↓reduceIte]

theorem from_printer :
    let m := Free.SelectSchedule.printer a sz
    read a sz j z mode (m.machine.run j (serial true z) (m.time j)).output =
      some (program a sz j z mode,2*U+8*Q+7) := by
  intro m
  unfold read
  rw [(Free.SelectSchedule.printed a sz j z).1]
  exact read_exact a sz j z mode

end Compact.Machine.SelectScan
end
end Frodo.Security.SeedOnly.UniformGate.Free
