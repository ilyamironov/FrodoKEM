import MonitorQueries
import MonitorAgreement
import SynthTests

/-! Count shared requests on the actual seeded gate stream. The detector
and all routing are free of shared queries. After seed specialization the
entire compiled monitor, including every inverse, is independent of its
formal private tape argument. -/

namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 420
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w r : ℕ}

namespace WideRead.Board
open Structural.Control StructPort.Route
open Source.Adaptive.Readout
attribute [local irreducible] AddressWire.Bridge.exchange

theorem wired_no_shared {u c : ℕ} (w q k : ℕ) (z : Packet p u c) [NeZero u] (idx : Option ℕ)
    (ops : List (Source.Opcode p)) (limit : ops.length ≤ q) :
    (AddressWire.run (wired w q k z idx ops limit)).weighted 0 1 0 = 0 := by
  let d := finalLayout w q k z
  have pre : (block (prepareOps w q k z idx ops limit)).weighted 0 1 0 = 0 := by
    rw [prepareOps,Placement.cat_calls,Placement.cat_calls,ctrlOps,Packed.gates,
      trOps,local_no_shared,local_no_shared,loader,BitSparse.Project.onBank,
      Placement.weighted_lift,digest_no_shared]
  have before : (block (prefixOps d)).weighted 0 1 0 = 0 := local_no_shared _
  have after : (block (suffixOps d)).weighted 0 1 0 = 0 := local_no_shared _
  have query : (AddressWire.run (AddressWire.Bridge.Raw.code (bus d))).weighted 0 1 0 = 0 := by
    rw [← AddressWire.queries (fun _ => 0 : Coins p 0)]
    exact (AddressWire.Bridge.countsH (bus d).addr (bus d).reply _).2
  rw [wired]
  erw [AddressWire.weighted_append,AddressWire.weighted_append,AddressWire.weighted_append]
  simp only [AddressWire.legacy_run,Program.weighted_reserve]
  exact congrArg₂ Nat.add pre (congrArg₂ Nat.add (congrArg₂ Nat.add before query) after)
end WideRead.Board

namespace AddressWire
variable (coin : Coins p r)

/-- The shared-query count is unchanged by replacing every private access
with a circuit specialized to the coefficient vector. This holds even for
unparseable words, because both interpretations use the same parser. -/
theorem decoded_shared (raw : List Bool) (t : ℕ) :
    ((decoded (w:=w) (seeded coin) raw).compile t).program.weighted 0 1 0 =
      ((decoded (w:=w) (p:=p) run raw).compile t).program.weighted 0 1 0 := by
  have eq (xs : List (Instr p (w+1))) :
      (seeded coin xs).weighted 0 1 0 = (run xs).weighted 0 1 0 := queries coin xs
  rw [Script.compile_cost,Script.compile_cost]
  simp only [decoded,interpret,List.map_map,Function.comp_def,Cell.cost,List.length_map,eq]

theorem decoded_no_private (raw : List Bool) (t : ℕ) :
    ((decoded (w:=w) (seeded coin) raw).compile t).program.calls = 0 := by
  have free (xs : List (Instr p (w+1))) : (seeded coin xs).weighted 1 0 0 = 0 :=
    (Program.weighted_calls _).symm.trans rfl
  rw [Program.weighted_calls, Script.compile_cost]
  simp [decoded,interpret,List.map_map,Function.comp_def,Cell.cost,free]

private theorem unused {I : Type} [Fintype I] (a : Program p I)
    (h g : Tape p) (empty : a.calls = 0) : a.lower h = a.lower g := by
  induction a with
  | block => rfl
  | lookup => cases empty
  | seq x y left right =>
    rw [Program.calls,Nat.add_eq_zero_iff] at empty
    exact congrArg₂ Shared.Circuit.seq (left empty.1) (right empty.2)
  | inverse x ih => exact congrArg Shared.Circuit.inverse (ih empty)

theorem decoded_tape_independent (raw : List Bool) (t : ℕ) (h g : Tape p) :
    ((decoded (w:=w) (seeded coin) raw).compile t).atTape h =
      ((decoded (w:=w) (seeded coin) raw).compile t).atTape g := by
  let m := (decoded (w:=w) (seeded coin) raw).compile t
  exact congrArg (fun code => Shared.Monitor.mk code m.initial m.hits)
    (unused m.program h g (decoded_no_private coin raw t))

end AddressWire

namespace Free.Compact.Machine
open PublicGen
open private uniform_sum from MonitorQueries
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (b : Engine a sz)
    (i : ℕ) (z : Packet p (U i) (C i))
local notation "Q" => a.uniform.time i
local notation "im" => image a sz b i z
local notation "ws" => placeWidth a sz i
local notation "body" => AddressWire.run (b.code i z)
local notation "raw" => AddressWire.Budget.output (printers a sz b) i z
local notation "decoded₀" => AddressWire.decoded (p:=p) (w:=ws) AddressWire.run raw

theorem detector_no_shared (idx : Option ℕ) :
    (AddressWire.run (Detector.code a sz i z idx)).weighted 0 1 0 = 0 := by
  rw [Detector.code,AddressWire.Install.weights]
  exact WideRead.Board.wired_no_shared _ _ _ _ _ _ _

theorem shared_reads (t : ℕ) :
    ((decoded₀).compile t).program.weighted 0 1 0 =
      (1+8*Q)*(4*Q)*(body).weighted 0 1 0 := by
  have test (idx : Option ℕ) :
      (AddressWire.run ((im).detect idx)).weighted 0 1 0 = 0 := detector_no_shared a sz i z idx
  let cost := 4*Q*(body).weighted 0 1 0
  let gate (c : AddressWire.Binary.Probe p ws) : Assembly.Cell p (AddressWire.Space p (ws+1)) :=
    ⟨AddressWire.run c.before,AddressWire.run c.test,AddressWire.run c.oracle,
      AddressWire.signal p (indicator a sz i)⟩
  have cell (j : Fin (Q+Q)) :
      Assembly.Cell.cost 0 1 0 (gate ((im).cell j.val)) = cost+2*0+cost := by
    simp only [Assembly.Cell.cost,gate,AddressWire.Factory.Image.cell,test,cost]
    rw [phase_weight,phase_weight]
  have visits := uniform_sum _ _ cell
  rw [(AddressWire.Budget.packet (printers a sz b) i z).1,Assembly.Script.compile_cost]
  change (AddressWire.run ((im).init ++ (im).phase 0 0)).weighted 0 1 0 +
    2*((((List.ofFn fun j : Fin (Q+Q) => (im).cell j.val).map gate).map
      (Assembly.Cell.cost 0 1 0)).sum + (AddressWire.run ((im).detect none)).weighted 0 1 0) +
      _ * 0 = _
  have boot : (AddressWire.run (im).init).weighted 0 1 0 = 0 :=
    (Routing.init_cost a sz i).weight _ _
  rw [AddressWire.weighted_append,boot,phase_weight,List.map_ofFn,List.map_ofFn,test]
  simp only [Function.comp_def,visits]
  unfold cost
  ring

variable (coin : Coins p r)

theorem seeded_no_private :
    (parsed a sz b i z (AddressWire.seeded coin)).program.calls = 0 :=
  AddressWire.decoded_no_private coin raw (Q+Q)

theorem seeded_at_any_tape (h : Tape p) :
    (parsed a sz b i z (AddressWire.seeded coin)).atTape h = actual a sz b i z coin :=
  AddressWire.decoded_tape_independent coin raw (Q+Q) h (PrivateCoins.eval coin)

theorem shared_pass :
    (actual a sz b i z coin).code.queries =
      (1+8*Q)*(4*Q)*(AddressWire.compile coin (b.code i z)).queries := by
  change (((parsed a sz b i z (AddressWire.seeded coin)).program.lower
    (PrivateCoins.eval coin)).charge 1 0) = _
  rw [Program.weighted_lower,parsed,AddressWire.decoded_shared,shared_reads,AddressWire.queries]

theorem shared_trial (j : ℕ) :
    ((actual a sz b i z coin).execute j).queries =
      (2*j+1)*((1+8*Q)*(4*Q)*(AddressWire.compile coin (b.code i z)).queries) := by
  rw [Shared.Monitor.execute,Shared.Circuit.amplify_queries,shared_pass]

end Free.Compact.Machine
end
end Frodo.Security.SeedOnly.UniformGate
