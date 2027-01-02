import MonitorPrice
import MonitorTraceRouting

/-! Charge the middle once per tick. Selector gates use only the local tariff. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open PublicGen
open AddressWire (Instr weighted_append)
open AddressWire.Factory (Block)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 420
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w : ℕ}
open AddressWire (charge bill charge_append probeFee passFee fee)
open private sum_ofFn from MonitorPrice
open Figure5LimitedEncoding (bits)

private theorem local_cost (gs : List (Local (Header p) n)) (t : ℕ) :
    charge t ((gs.map Op.localGate).map Instr.legacy) ≤ gs.length * localRate (portWidth p) := by
  induction gs with
  | nil => simp [charge]
  | cons g gs ih =>
    change g.gates (portWidth p) + charge t ((gs.map Op.localGate).map Instr.legacy) ≤ _
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (gs.length*_)]
    exact Nat.add_le_add (g.price _).1 ih

private theorem cost_loop (xs : ℕ → Block p w) (n t limit : ℕ)
    (h : ∀ j, charge t (xs j) ≤ limit) :
    charge t (List.ofFn fun j : Fin n => xs j.val).flatten ≤ n*limit := by
  induction n generalizing xs with
  | zero => simp [charge]
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,charge_append,Nat.succ_mul,Nat.add_comm (n*limit)]
    exact Nat.add_le_add (h 0) (ih (fun i => xs (i+1)) (fun i => h (i+1)))

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (b : Engine a sz)
    (i : ℕ) (z : Packet p (U i) (C i)) (t : ℕ)
local notation "Q" => a.uniform.time i
local notation "im" => image a sz b i z
local notation "ls" => listing a sz b i z
local notation "X" => ofFamily a sz
local notation "rate" => localRate (portWidth p)

theorem selector_cost (r : List ℕ) (back : Bool) :
    charge t (selector a sz back i z r) ≤ Expr.sweep.eval X i * rate := by
  apply le_trans _ (Nat.mul_le_mul_right _ (selector_length a sz i z r back))
  have e := Selector.emitted a (pass:=Selector.phaseAt) (tick:=Routine.Streaming.atReg 0) back i z r
  dsimp only at e
  apply Nat.le_of_succ_le_succ
  change bill t (selector a sz back i z r) ≤ _ + 1
  unfold selector
  dsimp only
  rw [AddressWire.Install.cost,AddressWire.Install.length,← e,List.length_map,List.length_map]
  exact Nat.succ_le_succ (local_cost _ _)

def phaseBill :=
  4*Q*(charge t (b.code i z) + 4*(Routing.records.eval X i+3*Expr.payload.eval X i) +
    2*(Expr.sweep.eval X i * rate))

theorem phase_cost (mode pos : ℕ) :
    bill t ((im).phase mode pos) ≤ phaseBill a sz b i z t + 1 := by
  apply Nat.succ_le_succ
  apply cost_loop ((im).step mode pos) (4*Q)
  intro j
  have f := selector_cost a sz i z t [j,pos,mode] false
  have g := selector_cost a sz i z t [j,pos,mode] true
  obtain ⟨hin,hout⟩ := Routing.lengths a sz i
  change charge t (tick a sz b i z [j,pos,mode]) ≤ _
  simp only [tick,AddressWire.Factory.Core.tick,AddressWire.Factory.Core.around,core,
    charge_append,(Routing.enter_cost a sz i).gates,(Routing.leave_cost a sz i).gates]
  omega

def detectorBill := WideRead.Board.time p (W i) (U i) (C i) Q t + 6*(p.secBytes*8) + 2*bits p

local notation "A" => phaseBill a sz b i z t + 1
local notation "B" => detectorBill (C:=C) a i t
def passInvoice :=
  portWidth p + A + 2*((Q+Q)*(A+2*B+A)+B) +
    (2*(Q+Q)+1)*writeCode.length + (phaseSequence true).length + 2

theorem pass_cost : passFee t ls ≤ passInvoice a sz b i z t := by
  have boot : bill t ((im).init ++ (im).phase 0 0) ≤ portWidth p + A := by
    rw [bill,charge_append,add_assoc]
    exact Nat.add_le_add (((Routing.init_cost a sz i).gates t).le.trans (Routing.init_length a sz i))
      (phase_cost a sz b i z t 0 0)
  have cell (j : Fin (Q+Q)) : probeFee t ((im).cell j.val) ≤ A+2*B+A :=
    Nat.add_le_add (Nat.add_le_add (phase_cost a sz b i z t 1 j.val)
      (Nat.mul_le_mul_left _ (Detector.bill a sz i z (some j.val) t))) (phase_cost a sz b i z t 2 j.val)
  have visits := sum_ofFn (fun j : Fin (Q+Q) => probeFee t ((im).cell j.val)) cell
  have tail : bill t ((im).detect none) ≤ B := Detector.bill a sz i z none t
  have count : (ls).probes.length = Q+Q := (im).count
  have probes : ((ls).probes.map (probeFee t)).sum ≤ (Q+Q)*(A+2*B+A) := by
    simp only [listing,AddressWire.Factory.Image.listing,List.map_ofFn]
    exact visits
  unfold passFee passInvoice
  rw [count]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add boot (Nat.mul_le_mul_left 2 (Nat.add_le_add probes tail))) _) _) _

theorem invoice (j : ℕ) :
    fee t j ls ≤ (2*j+1)*passInvoice a sz b i z t +
      j*((phaseSequence false).length + AddressWire.reflection p (placeWidth a sz i)) :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (pass_cost a sz b i z t)) _

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
