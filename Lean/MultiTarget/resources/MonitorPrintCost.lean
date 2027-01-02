import MonitorPrintIndexed
import AddressPrintCost

/-! State and clock accounting for a placed local reader. Length
prefixes and cursor moves each use three runs. The opcode is read
one bit at a time, with a maximum over the bit positions of a token. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (fields missing)
open Demand.Binary (stride token token_size)
open AddressWire.Print (meter meter_congr meter_append meter_fixed loopFee Bound cursor_le loop_poly)
open AddressWire.Binary (natBits)
open private Binary.one Binary.moves Binary.literalBits Binary.opcode from PublicGenBinary
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-- s and k bound one wire counter's states and clock. The fixed
term includes two resets, the length terminator, the three constant
tokens in the length, the two prefix bits and the end of the bit loop. -/
def recordFee (a s k R m : ℕ) :=
  6 * loopFee s k R (a+1) + a*m + 10*a + 16

theorem recordFee_poly {A S K R M : ℕ → ℕ}
    (a : Poly A) (s : Poly S) (k : Poly K) (r : Poly R) (m : Poly M) :
    Poly fun i => recordFee (A i) (S i) (K i) (R i) (M i) :=
  ((((Poly.const 6).mul (loop_poly s k r (a.add (Poly.const 1)))).add (a.mul m)).add
    ((Poly.const 10).mul a)).add (Poly.const 16)

variable {p : Profile} {U C W : ℕ → ℕ} {d : ℕ}
    {v : SequenceAt (Token p) (fun i => Packet p (U i) (C i))}
    (b : Indexed (PacketBits p U C) d (missing p) v)

def bitCost (i R : ℕ) := (Finset.range (stride p)).sup fun j =>
  meter (Binary.one b j) i R

private theorem bits_le (i R : ℕ) (js : List ℕ) (h : ∀ j ∈ js, j < stride p) :
    meter (Binary.literalBits b js) i R ≤ js.length * bitCost b i R + 2 := by
  induction js with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact le_rfl
  | cons j js ih =>
    have first : meter (Binary.one b j) i R ≤ bitCost b i R :=
      Finset.le_sup (f:=fun l : ℕ => meter (Binary.one b l) i R)
        (Finset.mem_range.mpr (h j List.mem_cons_self))
    have rest := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    rw [Binary.literalBits,meter_append,List.length_cons,Nat.succ_mul]
    omega

private def part (p : Profile) (j : Fin 3) : UniformCircuit.Routine.Streaming.Part (Token p) :=
  if j = 0 then .a else if j = 1 then .b else .c

def wireStates := Finset.univ.sup fun j : Fin 3 =>
  ((b.number (part p j)).weaken.program (α:=Bool)).states

def wireTime (i R : ℕ) := Finset.univ.sup fun j : Fin 3 =>
  (b.number (part p j)).weaken.time i R

private theorem wire_bound (j : Fin 3) (i R : ℕ) :
    Bound (b.number (part p j)).weaken i R (wireStates b) (wireTime b i R) :=
  ⟨Finset.le_sup (f:=fun j : Fin 3 =>
    ((b.number (part p j)).weaken.program (α:=Bool)).states) (Finset.mem_univ j),
   Finset.le_sup (f:=fun j : Fin 3 => (b.number (part p j)).weaken.time i R)
     (Finset.mem_univ j)⟩

def cost (i R : ℕ) := recordFee (stride p) (wireStates b) (wireTime b i R) R (bitCost b i R)

private theorem move_bound (i R : ℕ) (j : Fin 3) (t : Token p) :
    meter (Binary.moves (b.number (part p j)).weaken t) i R ≤
      loopFee (wireStates b) (wireTime b i R) R (stride p + 1) := by
  have h := cursor_le _ (token t) _ _ _ _ (wire_bound b j i R)
  rw [token_size] at h
  exact h

private theorem run_bound (i R : ℕ) (j : Fin 3) :
    meter (runBits (b.number (part p j)).weaken) i R ≤
      loopFee (wireStates b) (wireTime b i R) R (stride p + 1) := by
  have h := cursor_le _ (List.replicate (stride p) true) _ _ _ _ (wire_bound b j i R)
  rw [List.length_replicate] at h
  exact h

theorem record_bound (i R : ℕ) : meter (record b) i R ≤ cost b i R := by
  have tag : meter (Binary.opcode b) i R ≤ stride p * bitCost b i R + 2 := by
    have h := bits_le b i R (List.range (stride p)) (fun _ hj => List.mem_range.mp hj)
    rw [List.length_range] at h
    exact h
  have a := move_bound b i R 0 (Assembler.literal .incA)
  have u := move_bound b i R 1 (Assembler.literal .incB)
  have c := move_bound b i R 2 (Assembler.literal .incC)
  have l := run_bound b i R 0
  have m := run_bound b i R 1
  have n := run_bound b i R 2
  rw [show part p 0 = .a from rfl] at a l
  rw [show part p 1 = .b from rfl] at u m
  rw [show part p 2 = .c from rfl] at c n
  rw [record,meter_congr,meter_append,meter_append,meter_fixed,
    meter_append,meter_fixed,meter_append,meter_append,
    Binary.line,meter_congr,meter_append,meter_append,meter_append,
    meter_append,meter_append,meter_fixed]
  simp only [natBits,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,token_size,cost,recordFee]
  rw [show 23 + 2 * portWidth p = stride p from rfl]
  omega

def emitCost (i R : ℕ) :=
  let k := b.count.time i R
  loopFee (b.count.program (α:=Bool)).states k R (cost b i (Script.loopSize k R))

private theorem loop_bound {X : ℕ → Type} {input : ∀ i, X i → List Bool}
    {v u : ∀ i, X i → List ℕ → ℕ} {out : ∀ i, X i → List ℕ → List Bool}
    (c : Counter input d v) (e : ∀ i x r, r.length = d → v i x r = u i x r)
    (body : Script input (d+2) out) (i R m : ℕ)
    (h : meter body i (Script.loopSize (c.time i R) R) ≤ m) :
    meter (Script.forCounter (c.congr e) body) i R ≤
      loopFee (c.program (α:=Bool)).states (c.time i R) R m := by
  have s : body.states ≤ m := le_trans (Nat.le_add_right _ _) h
  have t : body.time i (Script.loopSize (c.time i R) R) ≤ m := le_trans (Nat.le_add_left _ _) h
  rw [meter,Script.forCounter_states,Script.forCounter_time]
  unfold loopFee Script.loopStates Script.loopTime Script.loopCost
  dsimp only [Counter.congr]
  gcongr

theorem emit_bound {g : PulseEmit.Program p U C W}
    (a : Indexed (PacketBits p U C) d (missing p) (fun i z r => (g i z r).map fields))
    (i R : ℕ) : meter (emit (g:=g) a) i R ≤ emitCost a i R := by
  rw [emit,meter_congr]
  exact loop_bound _ _ _ _ _ _ (record_bound a _ _)

private theorem range_poly (a : ℕ) (f : ℕ → ℕ → ℕ) (h : ∀ j, Poly (f j)) :
    Poly fun i => (Finset.range a).sup (fun j => f j i) := by
  have upper := finite_max_cost Finset.univ (fun j : Fin a => f j.val) (fun j => h _)
  refine upper.of_le (fun i => Finset.sup_le ?_)
  intro j hj
  exact Finset.le_sup (f:=fun l : Fin a => f l.val i)
    (Finset.mem_univ (⟨j,Finset.mem_range.mp hj⟩ : Fin a))

theorem cost_poly {R : ℕ → ℕ} (h : Poly R) : Poly fun i => cost b i (R i) := by
  have k : Poly (fun i => wireTime b i (R i)) :=
    finite_max_cost _ (fun j i => (b.number (part p j)).weaken.time i (R i))
      (fun j => (b.number (part p j)).weaken.poly h)
  have m : Poly (fun i => bitCost b i (R i)) :=
    range_poly (stride p) (fun j i => meter (Binary.one b j) i (R i))
      (fun j => (Poly.const (Binary.one b j).states).add ((Binary.one b j).poly h))
  exact recordFee_poly (Poly.const _) (Poly.const _) k h m

theorem emitCost_poly {R : ℕ → ℕ} (h : Poly R) : Poly fun i => emitCost b i (R i) := by
  have k := b.count.poly h
  have r := (((Poly.const 2).mul k).add (Poly.const 2)).add h
  exact loop_poly (Poly.const _) k h (cost_poly b r)

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint
