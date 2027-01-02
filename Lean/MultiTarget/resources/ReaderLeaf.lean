import ReaderLeafMux

/-! One reader for the full adaptive instruction alphabet. The four
disjoint readers emit the empty list off their own branch. Concatenating
the four produces exactly the local gate list of the actual backend. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Dynamic
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9500
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
variable {p : Profile} {u c w q k d : ℕ} {U C W : ℕ → ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (a : Source.Family p U W) (sz : Sizes U C)
    [∀ n, NeZero (U n)] [∀ n, NeZero (C n)]

def observeReader :
    Indexed (packetInput p U C true) 1 (missing p) (fun n x r =>
      if (Leaf.obs (args a n x r)).isSome then (leaf a sz n x r).map fields else []) := by
  let index := (operandReaders a sz).observe
  let code := Leaf.History.writeReader
    (v:=fun _ _ _ => Leaf.History.Value.observe (p:=p))
    (workReader a) (clockReader a) (recordReader a sz) index.value
    (fun b => Read.const (Leaf.History.Value.observe (p:=p) b))
  refine (Indexed.choose index.present code Indexed.nil).congr ?_
  intro n x r _
  unfold args branch leaf
  rcases chooseAt p (W n) (U n) (a.uniform.time n) (atReg 0 r) with _|⟨g,i⟩
  · rfl
  · cases g with
    | observe j =>
      exact (Leaf.History.writing_eq (q:=a.uniform.time n) i.val (gateFits a sz n)
        j Leaf.History.Value.observe).symm
    | _ => rfl

theorem partition (v : Pulse.Output p w u) (gs : List (RawGate p)) :
    let t := Leaf.operands (v.map Prod.fst)
    (if isBoard v then gs else []) ++
    (if (Leaf.lo t).isSome then gs else []) ++
    (if (Leaf.obs t).isSome then gs else []) ++
    (if isSave v then gs else []) = gs := by
  rcases v with _|⟨g,i⟩
  · change ((gs ++ []) ++ []) ++ [] = gs
    simp
  · cases g with
    | gate _ =>
      change (([] ++ gs) ++ []) ++ [] = gs
      simp
    | observe _ =>
      change (([] ++ []) ++ gs) ++ [] = gs
      simp
    | select _ _ | saveReply => rfl
    | _ =>
      change ((gs ++ []) ++ []) ++ [] = gs
      simp

def leafReader : Indexed (packetInput p U C true) 1 (missing p)
    (fun n x r => (leaf a sz n x r).map fields) :=
  ((((fixedReader a sz).append (gateReader a sz)).append (observeReader a sz)).append
    (saveReader a sz)).congr (fun n x r _ => partition (branch a n x r) _)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Dynamic
