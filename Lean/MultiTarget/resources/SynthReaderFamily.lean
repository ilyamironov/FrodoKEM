import SynthReaderSelect
import SynthReaderDetect
import CoherentInit

/-! The five indexed accessors instantiated on an arbitrary adaptive
source family. Startup executes on the same shared sparse register as
the detector. The detector's only extra operation is the paid work-wire
query between the two serialized local blocks. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k q m t : ℕ}

open Source.Adaptive.Readout QuantumChallengeCell Control.Structural
open QuantumSparseStorage.SlotGates Wire
open BitSparse.Packed (reserveSize)

namespace Fixed
open UniformCircuit.Routine

def emit (l : List Bool) := (Streaming.Script.fixed (input := raw) (d := 0) l).uniform

theorem time (l : List Bool) (n : ℕ) : (emit l).time n = l.length+1 := by
  change (Streaming.Script.fixed (input := raw) (d := 0) l).time n 0 = l.length+1
  induction l with
  | nil => rfl
  | cons b l ih =>
    change 1 + (Streaming.Script.fixed (input := raw) (d := 0) l).time n 0 = (b::l).length + 1
    rw [ih,List.length_cons,Nat.add_comm]

theorem states (l : List Bool) : (emit l).machine.states = l.length+1 := by
  change @Fintype.card (Streaming.Script.fixed (input := raw) (d := 0) l).program.State
    (Streaming.Script.fixed (input := raw) (d := 0) l).program.finite = l.length+1
  induction l with
  | nil =>
    change Fintype.card Unit = 1
    exact Fintype.card_unit
  | cons b l ih =>
    let s := (Streaming.Script.fixed (input := raw) (d := 0) l).program
    let _ := s.finite
    change Fintype.card (Unit ⊕ (Σ _ : Unit, s.State)) = (b::l).length + 1
    let e : (Σ _ : Unit, s.State) ≃ s.State := ⟨fun v => v.2,fun x => ⟨(),x⟩,by rintro ⟨⟨⟩,_⟩; rfl,by intro; rfl⟩
    rw [Fintype.card_sum,Fintype.card_congr e,Fintype.card_unit,List.length_cons]
    rw [show Fintype.card s.State = l.length+1 from ih,Nat.add_comm]

end Fixed

namespace Startup

/-- The startup gate words can also be generated directly on the
public packet input. The work width changes the type of each address
but leaves the binary representation of the startup fixed. -/
def code (p : Profile) := bits (Shadow.Print.constantBoot p)

theorem code_eq (p : Profile) (n : ℕ) : bits (Wide.setPort p n) = code p := by
  unfold code bits
  rw [tokens,tokens,UniformGate.Placement.tokens,UniformGate.Placement.tokens,
    UniformGate.Placement.listing,UniformGate.Placement.listing,Assembler.emit,Assembler.emit]
  dsimp only
  rw [Wide.prefix_words]
  rfl

def printer (p : Profile) (U C N : ℕ → ℕ) :
    Uniform (fun j => @MatrixOracle.serial p (U j) (C j) true)
      (fun j _ => bits (Wide.setPort p (N j))) where
  machine := (Fixed.emit (code p)).machine
  time := (Fixed.emit (code p)).time
  polynomial := (Fixed.emit (code p)).polynomial
  generates j z := by
    rw [code_eq]
    exact (Fixed.emit (code p)).generates j (MatrixOracle.serial true z)

theorem packet_cost (p : Profile) (U C N : ℕ → ℕ) (j : ℕ) :
    let g := cap p (Wide.span p (N j)+1) (portWidth p)
    (printer p U C N).time j ≤ g+1 ∧ (printer p U C N).machine.states ≤ g+1 := by
  intro g
  change (Fixed.emit (code p)).time j ≤ _ ∧ (Fixed.emit (code p)).machine.states ≤ _
  have h : (code p).length ≤ g := by
    rw [← code_eq p (N j)]
    exact bits_le _ (Wide.prefix_price p (N j) 0).1
  rw [Fixed.time,Fixed.states]
  exact ⟨Nat.succ_le_succ h,Nat.succ_le_succ h⟩

theorem from_packet (U C N : ℕ → ℕ) (j : ℕ) (z : Packet p (U j) (C j)) :
    let n := N j
    let f := printer p U C N
    let g := cap p (Wide.span p n+1) (portWidth p)
    recover p (Wide.span p n+1) g (f.machine.run j (MatrixOracle.serial true z) (f.time j)).output =
      some (block (Wide.setPort p n),charge (Wide.setPort p n) g) := by
  intro n f g
  rw [(f.generates j z).2]
  exact (recover_bits _ (Nat.succ_pos _) (bits_le _ (Wide.prefix_price p n 0).1)).1

/-- Include every step of printing directly from the public packet and
all parser slots. The input bound includes the serialized public cache. -/
theorem packet_space (U C N : ℕ → ℕ) (j : ℕ) (z : Packet p (U j) (C j)) :
    let n := N j
    let w := Wide.span p n
    let f := printer p U C N
    let g := cap p (w+1) (portWidth p)
    let l := inputSize p (U j) (C j) + U j * (p.n * (p.n * p.d))
    let xs := Wide.setPort p n
    f.time j + charge xs g ≤ g+1 + g * (4 * slot p w g) ∧
      ∀ i ≤ f.time j, (f.machine.run j (MatrixOracle.serial true z) i).space +
        (tokens xs).length * slot p w g ≤
        (g+1+1) + 3 * (j+l+3+2*(g+1)) + (symbolWidth Bool+1)*(g+1) + g * slot p w g := by
  intro n w f g l xs
  obtain ⟨ht,hc⟩ := packet_cost p U C N j
  obtain ⟨_,hp,hs⟩ := recover_bits xs (Nat.succ_pos _) (bits_le _ (Wide.prefix_price p n 0).1)
  refine ⟨Nat.add_le_add ht hp,fun i hi => Nat.add_le_add ?_ hs⟩
  have len : (MatrixOracle.serial true z).length ≤ l := (MatrixOracle.serial_exact true z).le
  have h := (f.machine.run_space j (MatrixOracle.serial true z) i).trans
    (f.machine.space_mono len (hi.trans ht))
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.succ_le_succ hc) _) _)

def batch (p : Profile) (n : ℕ) : Batch p (Wide.span p n + 1) 1 (portWidth p) where
  rows _ := Wide.setPort p n
  positive := Nat.succ_pos _
  bound _ := (Wide.prefix_price p n 0).1

def read (p : Profile) (n l : ℕ) (h : Tape p) (T : Table p) :
    Option (Unitary (Wide.Common.Space p n l)) :=
  ((batch p n).read 0).map (fun r => QuantumChallengeCell.act fun _ => Assembly.gate h T r.1)

theorem correct (p : Profile) (n l : ℕ) (h : Tape p) (T : Table p) :
    read p n l h T = some (Wide.Common.boot p n l h T) := by
  have e : Wide.start ([] : List (Op p n)) = Wide.setPort p n := List.append_nil _
  rw [read,Batch.correct,Wide.Common.boot,e]
  rfl

theorem primitive_bound (p : Profile) (n t : ℕ) :
    blockPhysical t ((batch p n).rows 0) ≤ portWidth p + 1 ∧
      (block ((batch p n).rows 0)).calls = 0 := (Wide.prefix_price p n t).2

end Startup

namespace Family
variable {users widths : ℕ → ℕ} (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (c : ℕ) [NeZero c] (z : Packet p (users j) c) (k n : ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "S" => reserveSize p W Q k
local notation "L" => WideRead.Board.reserve p W U c Q
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))

def boot (b : Fin (4*Q)) := Selector.boot W n z ops fit b
def pre (i : Fin (Q+Q)) (b : Fin (4*Q)) := Selector.pre W n z ops fit i b
def post (i : Fin (Q+Q)) (b : Fin (4*Q)) := Selector.post W n z ops fit i b
def probe (i : Fin (Q+Q)) (T : Table p) (coin : Coins p t) :=
  Detector.probe W Q S z ops fit i T coin
def terminal (T : Table p) (coin : Coins p t) := Detector.terminal W Q S z ops fit T coin

def expected (A : Pass) (b : Fin (4*Q)) :=
  let f := Selector.forward W n z ops fit A b.val
  (block f,block (daggerBlock f))

theorem five (T : Table p) (coin : Coins p t) :
    (∀ b, boot a j c z n b = some (expected a j c z n .boot b)) ∧
    (∀ i b, pre a j c z n i b = some (expected a j c z n (.pre i.val) b)) ∧
    (∀ i, probe a j c z k i T coin =
      some (WideRead.Board.concrete W U c Q S z (some i.val) ops T fit coin)) ∧
    (∀ i b, post a j c z n i b = some (expected a j c z n (.post i.val) b)) ∧
    terminal a j c z k T coin =
      some (WideRead.Board.concrete W U c Q S z none ops T fit coin) :=
  ⟨Selector.boot_correct W n z ops fit,Selector.pre_correct W n z ops fit,
    fun i => Detector.probe_correct W Q S z ops fit i T coin,
    Selector.post_correct W n z ops fit,Detector.terminal_correct W Q S z ops fit T coin⟩

theorem startup (F : Type) [Fintype F] (h : Tape p) (T : Table p) :
    (Startup.read p (WideRead.span p W Q S) L h T).map (Coherent.passive F) =
      some (Coherent.boot F p W Q k L h T) := by
  rw [Startup.correct]
  rfl

theorem test (F : Type) [Fintype F] (T : Table p) (coin : Coins p t)
    (i : Fin (Detector.count Q)) :
    (Detector.read W Q S z ops fit i T coin).map (Coherent.passive F) =
      some (Coherent.detect F a j c z coin T k (Detector.index i)) := by
  rw [Detector.correct]
  rfl

end Family

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
