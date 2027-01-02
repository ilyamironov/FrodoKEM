import RouteBoardAccess
import RouteBoardPos
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "C" => caps j
local notation "X" => PublicGen.ofFamily a sz
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q (2*Q)
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "Z" => Register p N × Aux p U × Port p × P
local notation "M" => 2*(Q+Q)+2
local notation "D" => placeWidth a sz j
local notation "board₀" => Port p × Bank p U × P
local notation "anc" => (fun r : board₀ => (initial p N,(Prod.fst (Prod.snd r),clear p,clear p),Prod.fst r,Prod.snd (Prod.snd r)))
local notation "pack" => SelectScan.packed a sz j z
attribute [local irreducible] placeWidth

open Compact.Placement

omit hu hc in
theorem bank_field (v : Fin U) (b : Fin (p.secBytes*8)) :
    Access (layoutBoard a sz j).put (bankPos p N v.val b) (fun x => x.2.1.1 v b) := by
  unfold layoutBoard
  apply Access.resize
  let tail := (tailMap p (WideRead.span p W Q S) ℓ).left (Placement.raw (rowBits p))
  let core := (tail.left (Placement.pins p W U Q)).left (addr (addressWidth p))
  let hw := (core.left (Placement.scan p M)).left (port p)
  let t := (bank_access p U v b).first (UniformGate.pair (port p) (port p))
  exact (t.first hw.put).second (UniformGate.binary p N)

theorem start_assoc (p : Profile) (u n v : ℕ) :
    scanStart p u n + v =
      let h := Figure5LimitedEncoding.bits p + p.secBytes*8
      (portWidth p+n)+((u*(p.secBytes*8)+(h+h))+(h+v)) := by
  simp only [scanStart,Nat.add_assoc]

omit hu hc in
theorem reply_field (b : Fin (rowBits p)) :
    Access (layoutBoard a sz j).put (replyPos p U N b) (fun x => x.2.2.2.1.1.2 b) := by
  rw [replyPos,start_assoc]
  unfold layoutBoard
  apply Access.resize
  let tail := (tailMap p (WideRead.span p W Q S) ℓ).left (Placement.raw (rowBits p))
  let core := (tail.left (Placement.pins p W U Q)).left (addr (addressWidth p))
  let t := ((raw_access b).second (publicAddr p)).first (Placement.raw M)
  exact (((t.first core.put).second (port p)).second (aux p U)).second (UniformGate.binary p N)

omit hu hc in
theorem flag_field (i : Fin M) :
    Access (layoutBoard a sz j).put (flagPos p U N i.val) (fun x => x.2.2.2.1.2 i) := by
  rw [flagPos,start_assoc]
  unfold layoutBoard
  apply Access.resize
  let tail := (tailMap p (WideRead.span p W Q S) ℓ).left (Placement.raw (rowBits p))
  let core := (tail.left (Placement.pins p W U Q)).left (addr (addressWidth p))
  let t := (raw_access i).second (UniformGate.pair (publicAddr p) (Placement.raw (rowBits p)))
  exact (((t.first core.put).second (port p)).second (aux p U)).second (UniformGate.binary p N)

omit hu hc in
theorem flag_lt (i : Fin M) : flagPos p U N i.val < D+1 :=
  Nat.lt_succ_of_lt (flag_field a sz j i).fits

def flag (i : Fin M) : Fin (D+1) := ⟨flagPos p U N i.val, flag_lt a sz j i⟩

theorem flag_value (i : Fin M) (x : board₀) :
    (pack x).2.2 (flag a sz j i) = x.2.2.1.2 i := by
  have zero : (run a sz j z).initial.2.2.2.1.2 i = false := by rw [run_eq]; rfl
  exact (flag_field a sz j i).get p (run a sz j z).initial (anc x) zero _ rfl

theorem bank_value (x : board₀) (v : Fin U) (b : Fin (p.secBytes*8)) (k : Fin (D+1))
    (eq : k.val = bankPos p N v.val b) : (pack x).2.2 k = x.2.1 v b := by
  have zero : (run a sz j z).initial.2.1.1 v b = false := by rw [run_eq]; rfl
  exact (bank_field a sz j v b).get p (run a sz j z).initial (anc x) zero _ eq

theorem reply_value (x : board₀) (b : Fin (rowBits p)) (k : Fin (D+1))
    (eq : k.val = replyPos p U N b) : (pack x).2.2 k = x.2.2.1.1.2 b := by
  have zero : (run a sz j z).initial.2.2.2.1.1.2 b = false := by rw [run_eq]; rfl
  exact (reply_field a sz j b).get p (run a sz j z).initial (anc x) zero _ eq

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
