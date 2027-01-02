import MonitorFive
import MonitorBoardBudget
/-! Size of the common wire listing, including routing and synchronization.
L is the actual length of the one packet-dependent instruction circuit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open PublicGen
open AddressWire.Binary (instructions probeInstructions emit)
open Source.Adaptive.Readout
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Wire Hardware QuantumSparseStorage.Reversible
open Structural.Control StructPort.Route
open Source.Adaptive.Readout.Packed.Tick.Sweep (board)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 420
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

private theorem rows {p : Profile} {u c q : ℕ} [NeZero u] (w n : ℕ) (z : Packet p u c)
    (ops : List (Source.Opcode p)) (fit : ops.length ≤ q) (A : Pass) (j : ℕ) :
    (SynthReader.Selector.forward w n z ops fit A j).length ≤
      Packed.Tick.time p w u c (4*q) q := by
  let dev := Packed.Tick.controller (Packed.rows z) (Physical.emptyEntry p w) n (4*q) A j ops
  have len := dev.length
    (board (Packed.rows z) (Physical.emptyEntry p w) n ops fit A j) (Header p)
  have paid := (Packed.Tick.controller_cost (Packed.rows z) (Physical.emptyEntry p w)
    n (4*q) A j ops fit).1
  unfold dev at len
  simp only [SynthReader.Selector.forward,Packed.Tick.gates,List.length_map]
  omega

private theorem loops {n b : ℕ} {Y : Type} (f : Fin n → List Y)
    (h : ∀ j, (f j).length ≤ b) :
    (List.ofFn f).flatten.length ≤ n*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,Nat.succ_mul,Nat.add_comm (n*b)]
    exact Nat.add_le_add (h 0) (ih _ (fun i => h i.succ))

private theorem sum_ofFn {n b : ℕ} (f : Fin n → ℕ) (h : ∀ j, f j ≤ b) :
    (List.ofFn f).sum ≤ n*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul,Nat.add_comm (n*b)]
    exact Nat.add_le_add (h 0) (ih _ (fun i => h i.succ))

def overhead : Expr := 4*(Routing.records+3*Expr.payload)+2*Expr.sweep

private theorem factors : overhead.sumCoeffs = 7313716384 ∧ overhead.degree = 10 := by decide

variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (b : Engine a sz)
    (i : ℕ) (z : Packet p (U i) (C i))
local notation "X" => ofFamily a sz
local notation "Q" => a.uniform.time i
local notation "L" => List.length (b.code i z)
local notation "im" => image a sz b i z
local notation "ls" => listing a sz b i z
local notation "D" => Detector.size p (W i) (U i) (C i) Q

theorem selector_length (r : List ℕ) (back : Bool) :
    (selector a sz back i z r).length ≤ Expr.sweep.eval X i := by
  have h := rows (W i) (2*Q) z (a.code i z.1.keys) (a.uniform.length i z.1.keys)
    (Selector.phaseAt r) (Routine.Streaming.atReg 0 r)
  rw [selector,AddressWire.Install.length,List.length_map]
  cases back <;> simp only [daggerBlock,ite_true,Bool.false_eq_true,ite_false,
    List.length_reverse,List.length_map] <;> exact h

theorem tick_length (r : List ℕ) :
    (tick a sz b i z r).length ≤ L + overhead.eval X i := by
  obtain ⟨hin,hout⟩ := Routing.lengths a sz i
  have f := selector_length a sz i z r false
  have g := selector_length a sz i z r true
  simp only [tick,AddressWire.Factory.Core.tick,AddressWire.Factory.Core.around,core,List.length_append]
  change _ ≤ L + (4*(Routing.records.eval X i+3*Expr.payload.eval X i)+2*Expr.sweep.eval X i)
  omega

theorem phase_length (mode pos : ℕ) :
    ((im).phase mode pos).length ≤ 4*Q*(L+overhead.eval X i) :=
  loops (n:=4*Q) (fun j => (im).step mode pos j.val)
    (fun j => tick_length a sz b i z [j.val,pos,mode])

def total (port q pass det : ℕ) := port + pass + (q+q)*(pass+det+pass) + det

theorem tape :
    instructions ls ≤ total (portWidth p) Q (4*Q*(L+overhead.eval X i)) D := by
  let n := 4*Q*(L+overhead.eval X i)
  have cell (j : Fin (Q+Q)) : probeInstructions ((im).cell j.val) ≤ n+D+n :=
    Nat.add_le_add (Nat.add_le_add (phase_length a sz b i z 1 j.val)
      (Detector.length a sz i z (some j.val))) (phase_length a sz b i z 2 j.val)
  have visits := sum_ofFn (fun j : Fin (Q+Q) => probeInstructions ((im).cell j.val)) cell
  unfold instructions
  simp only [listing,AddressWire.Factory.Image.listing,List.map_ofFn,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Routing.init_length a sz i)
    (phase_length a sz b i z 0 0)) visits) (Detector.length a sz i z none)

def passBound (m l : ℕ) := 4*m*(l+7313716384*m^10)
def gates (m l : ℕ) := total m m (passBound m l) (479437*m^6)
def bitBound (m l : ℕ) := 2*(gates m l * (3+2*((3*(70356342*m^10)+3)*(23+2*m)))) +
  4*(m+m) + 70356342*m^10 + 4

theorem engine_size : 2*L ≤ b.print.uniform.time i :=
  (AddressWire.Binary.encode_lb _).trans (b.print.uniform.length i z)

variable (m : ℕ) (h : Expr.Covers (ofFamily a sz) i m)
include h
theorem instructions_le : instructions ls ≤ gates m L := by
  have hp : portWidth p ≤ m := h.param .port
  have hq : Q ≤ m := h.clock
  have hd := Detector.size_bound a sz i m h
  have hg := Expr.majorize X i m h overhead
  rw [factors.1,factors.2] at hg
  apply (tape a sz b i z).trans
  unfold gates total passBound
  gcongr

theorem output_bits : (emit ls).length ≤ bitBound m L := by
  have hp : portWidth p ≤ m := h.param .port
  have hq : Q ≤ m := h.clock
  have hd := Detector.width_bound a sz i m h
  have hx := instructions_le a sz b i z m h
  have count : (ls).probes.length = Q+Q := (im).count
  apply (AddressWire.Binary.emit_bound _).trans
  rw [count]
  unfold AddressWire.Binary.lineCap bitBound
  gcongr

theorem output_by_clock :
    (emit ls).length ≤ bitBound m (b.print.uniform.time i) := by
  have e : L ≤ b.print.uniform.time i := by
    have := engine_size a sz b i z
    omega
  apply (output_bits a sz b i z m h).trans
  unfold bitBound gates total passBound
  gcongr

/-- The primitive tariff includes local gates, shared switching, private
polynomial evaluation, flags, and reflection on the entire register. -/
theorem fee_le (depth rounds : ℕ) :
    AddressWire.fee depth rounds ls ≤ ((2*rounds+1)*(3*bitBound m L)+2*rounds)*
      AddressWire.tariffs p (placeWidth a sz i) (Q+Q) depth :=
  AddressWire.bound _ _ _ _ _ (output_bits a sz b i z m h)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
