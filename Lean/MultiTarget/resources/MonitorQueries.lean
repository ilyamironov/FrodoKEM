import AddressBudget
import MonitorFive
import MonitorTraceRouting

/-! Actual private reads of the parsed adaptive script. The selector,
its inverse, the initialization and both port moves use zero calls. -/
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

private theorem local_zero (gs : List (Local (Header p) n)) (x y : ℕ) :
    (AddressWire.run ((gs.map Op.localGate).map Instr.legacy)).weighted x y 0 = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change 0 + (AddressWire.run ((gs.map Op.localGate).map Instr.legacy)).weighted x y 0 = 0
    exact (zero_add _).trans ih

private theorem charge_loop (xs : ℕ → Block p w) (x y n t : ℕ)
    (h : ∀ i, (AddressWire.run (xs i)).weighted x y 0 = t) :
    (AddressWire.run (List.ofFn fun j : Fin n => xs j.val).flatten).weighted x y 0 = n*t := by
  induction n generalizing xs with
  | zero => simp only [List.ofFn_zero,List.flatten_nil,zero_mul];rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,weighted_append,h,Nat.succ_mul,Nat.add_comm]
    exact congrArg (· + t) (ih (fun i => xs (i+1)) (fun i => h (i+1)))

private theorem uniform_sum (f : Fin n → ℕ) (t : ℕ) (h : ∀ j, f j = t) :
    (List.ofFn f).sum = n*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.sum_cons,h,ih _ (fun i => h i.succ),Nat.succ_mul,Nat.add_comm]

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (b : Engine a sz)
    (i : ℕ) (z : Packet p (U i) (C i))
local notation "Q" => a.uniform.time i
local notation "im" => image a sz b i z
local notation "ws" => placeWidth a sz i
local notation "body" => AddressWire.run (b.code i z)

theorem selector_free (back : Bool) (r : List ℕ) (x y : ℕ) :
    (AddressWire.run (selector a sz back i z r)).weighted x y 0 = 0 := by
  have e := Selector.emitted a (pass:=Selector.phaseAt) (tick:=Routine.Streaming.atReg 0) back i z r
  dsimp only at e
  unfold selector
  dsimp only
  rw [AddressWire.Install.weights,← e]
  exact local_zero _ _ _

theorem tick_weight (r : List ℕ) (x y : ℕ) :
    (AddressWire.run (tick a sz b i z r)).weighted x y 0 = (body).weighted x y 0 := by
  simp only [tick,AddressWire.Factory.Core.tick,AddressWire.Factory.Core.around,core]
  rw [weighted_append,weighted_append,weighted_append,weighted_append,
    weighted_append,weighted_append,selector_free,selector_free,
    (Routing.enter_cost a sz i).weight,(Routing.leave_cost a sz i).weight]
  simp only [Nat.zero_add,Nat.add_zero]

theorem phase_weight (mode pos x y : ℕ) :
    (AddressWire.run ((im).phase mode pos)).weighted x y 0 = 4*Q*(body).weighted x y 0 :=
  charge_loop ((im).step mode pos) x y (4*Q) _ (fun j => tick_weight a sz b i z [j,pos,mode] x y)

local notation "raw" => AddressWire.Budget.output (printers a sz b) i z
local notation "decoded₀" => AddressWire.decoded (p:=p) (w:=ws) AddressWire.run raw

theorem private_reads (t : ℕ) :
    ((decoded₀).compile t).program.calls =
      (1+8*Q)*(4*Q)*(body).calls + (8*Q+2)*(2*U i+1) := by
  have test (idx : Option ℕ) :
      (AddressWire.run ((im).detect idx)).weighted 1 0 0 = 2*U i+1 := by
    rw [← Program.weighted_calls]
    exact Detector.calls a sz i z idx
  let cost := 4*Q*(body).weighted 1 0 0
  let gate (c : AddressWire.Binary.Probe p ws) : Assembly.Cell p (AddressWire.Space p (ws+1)) :=
    ⟨AddressWire.run c.before,AddressWire.run c.test,AddressWire.run c.oracle,
      AddressWire.signal p (indicator a sz i)⟩
  have cell (j : Fin (Q+Q)) :
      Assembly.Cell.cost 1 0 0 (gate ((im).cell j.val)) = cost+2*(2*U i+1)+cost := by
    simp only [Assembly.Cell.cost,gate,AddressWire.Factory.Image.cell,test,cost]
    rw [phase_weight,phase_weight]
  have visits := uniform_sum _ _ cell
  rw [(AddressWire.Budget.packet (printers a sz b) i z).1,Program.weighted_calls,
    Assembly.Script.compile_cost,Program.weighted_calls]
  change (AddressWire.run ((im).init ++ (im).phase 0 0)).weighted 1 0 0 +
    2*((((List.ofFn fun j : Fin (Q+Q) => (im).cell j.val).map gate).map
      (Assembly.Cell.cost 1 0 0)).sum + (AddressWire.run ((im).detect none)).weighted 1 0 0) +
      _ * 0 = _
  have boot : (AddressWire.run (im).init).weighted 1 0 0 = 0 :=
    (Routing.init_cost a sz i).weight _ _
  rw [weighted_append,boot,phase_weight,List.map_ofFn,List.map_ofFn,test]
  simp only [Function.comp_def,visits]
  unfold cost
  ring

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
