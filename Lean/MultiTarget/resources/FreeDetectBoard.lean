import FreeDetect
import SynthReaderDetect
import SynthTests

/-! The executable detector uses the three decoded programs and a pair
of private queries, one to load and one to clear the answer. The same
description applies to arbitrary tapes, including on uncoded inputs. -/
namespace Frodo.Security.SeedOnly.UniformGate.FreeDetect
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open QuantumChallengeCell Physical.HeaderGate Figure5LimitedEncoding
open Source.Adaptive.Readout
open WideRead (prefixOps suffixOps bus)
open WideRead.Board (width prepareOps finalLayout)

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w n q k c : ℕ} {I : Type} [Fintype I]
variable (h : Tape p) (T : Table p)

theorem reserved (a : Program p I) :
    Along (ext p) (gate h T a) (gate h T (a.reserve (Port p))) := by
  rw [Assembly.gate,Assembly.gate,Program.reserve_run]
  intro s t he x
  change (a.lower h).run T (WithLp.toLp 2 (fun y => t (ext p y))) x =
    (a.lower h).run T s x
  exact congrArg (fun u => (a.lower h).run T u x) (by ext y; exact he y)

def onBus (d : WidePort.Bus p n) : Program p (Port p × Register p n) :=
  read (fun x : Register p n => x.2 ∘ d.addr) (fun b => d.gate (fun _ => b) p)

theorem bus_ok (d : WidePort.Bus p n) :
    Along (ext p) (WidePort.tapeGate d h) (gate h T (onBus d)) := by
  refine read_along _ _ h T _ (fun _ _ => rfl) ?_
  intro b s t x he
  exact he (x.1,d.update (fun _ => b) x.2) (d.stable (fun _ => b) x.2)

variable [NeZero u] (w q k : ℕ) (z : Packet p u c)
    (ops : List (Source.Opcode p)) (fit : ops.length ≤ q)
local notation "N" => WideRead.Board.width p w u c q k + 1
local notation "d₀" => finalLayout w q k z

def splice (d : WidePort.Bus p n)
    (a b e : Program p (Register p n)) : Program p (Port p × Register p n) :=
  .seq (a.reserve (Port p))
    (.seq (.seq (b.reserve (Port p)) (onBus d)) (e.reserve (Port p)))

theorem splice_ok (d : WidePort.Bus p n) (a b e : Program p (Register p n)) :
    Along (ext p) ((gate h T a).trans
      (((gate h T b).trans (WidePort.tapeGate d h)).trans (gate h T e)))
      (gate h T (splice d a b e)) :=
  (reserved h T a).then_gate (((reserved h T b).then_gate (bus_ok h T d)).then_gate (reserved h T e))

def board (idx : Option ℕ) : Program p (Port p × Register p N) :=
  splice (bus d₀) (block (prepareOps w q k z idx ops fit)) (block (prefixOps d₀))
    (block (suffixOps d₀))

def fetched (i : Fin (SynthReader.Detector.count q)) : Option (Program p (Port p × Register p N)) :=
  (SynthReader.Detector.fetch w q k z ops fit i).map fun r => splice (bus d₀) r.1 r.2.1 r.2.2

theorem fetched_ok (i : Fin (SynthReader.Detector.count q)) :
    fetched w q k z ops fit i = some (board w q k z ops fit (SynthReader.Detector.index i)) := by
  unfold fetched SynthReader.Detector.fetch
  rw [SynthReader.Batch.correct,SynthReader.Batch.correct,SynthReader.Batch.correct]
  rfl

theorem board_ok (idx : Option ℕ) :
    Along (ext p) (WideRead.Board.read w u c q k z idx ops h T fit)
      (gate h T (board w q k z ops fit idx)) :=
  splice_ok h T (bus d₀) (block (prepareOps w q k z idx ops fit)) (block (prefixOps d₀))
    (block (suffixOps d₀))

theorem board_calls (idx : Option ℕ) :
    (board w q k z ops fit idx).calls = 2*u + 2 := by
  have h := WideRead.Board.private_calls w q k z idx ops fit
  dsimp only at h
  rw [board,splice,Program.calls,Program.calls,Program.calls,
    Program.reserve_calls,Program.reserve_calls,Program.reserve_calls,
    onBus,read_calls]
  omega

theorem board_queries (idx : Option ℕ) :
    ((board w q k z ops fit idx).lower h).queries = 0 := by
  have pre : (block (prepareOps w q k z idx ops fit)).weighted 0 1 0 = 0 := by
    open Structural.Control StructPort.Route Hardware WideRead.Board in
      rw [prepareOps,Placement.cat_calls,Placement.cat_calls,ctrlOps,Packed.gates,
        trOps,local_no_shared,local_no_shared,loader,BitSparse.Project.onBank,
        Placement.weighted_lift,digest_no_shared]
  have before : (block (prefixOps d₀)).weighted 0 1 0 = 0 := WideRead.Board.local_no_shared _
  have after : (block (suffixOps d₀)).weighted 0 1 0 = 0 := WideRead.Board.local_no_shared _
  have query : (onBus (bus d₀)).weighted 0 1 0 = 0 := rfl
  rw [Shared.Circuit.queries,Program.weighted_lower,board,splice,Program.weighted,
    Program.weighted,Program.weighted,Program.weighted_reserve,Program.weighted_reserve,
    Program.weighted_reserve,pre,before,after,query]

end
end Frodo.Security.SeedOnly.UniformGate.FreeDetect
