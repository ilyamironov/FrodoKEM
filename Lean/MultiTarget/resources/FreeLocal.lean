import SynthQuery

/-! Executing a packed step without a held-slot query is independent of
the private coefficients, even when their number changes. A zero private
charge suffices to prove equality of the emitted shared circuits. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide.Common.Direct
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source Source.Adaptive Source.Adaptive.Readout
open WidePort WidePort.Sparse
open BitSparse BitSparse.Packed
variable {p : Profile} {d m t t' : ℕ}
variable (w q k l : ℕ) (le : d ≤ 2*q) (c : Coins p t) (f : Coins p t')

theorem compile_free (xs : List (Op p m)) (hx : (block xs).weighted 1 0 0 = 0) :
    Full.compile c xs = Full.compile f xs := by
  have one (g : Op p m) (h : g.lower.weighted 1 0 0 = 0) : Full.lower c g = Full.lower f g := by
    cases g with
    | privateHash => exact (Nat.one_ne_zero h).elim
    | localGate b =>
      exact (SynthField.Plan.local_lower (Wide.one b) (Wide.one_local _)
        (PrivateCoins.eval c) (PrivateCoins.eval f)).1
    | _ => rfl
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a.lower.weighted 1 0 0 + (block xs).weighted 1 0 0 = 0 at hx
    obtain ⟨ha,hxs⟩ := Nat.add_eq_zero_iff.mp hx
    rw [Full.compile,Full.compile,one a ha,ih hxs]

theorem execute_free (s : Step p w d) (hs : s.query = false) :
    execute w q k l le c s = execute w q k l le f s := by
  unfold execute Turn.plan
  simp only [hs, Bool.false_eq_true, ite_false]
  have z : (block (commands q (room p w q k) le s.commands)).weighted 1 0 0 = 0 := by
    rw [BitSparse.calls,Nat.mul_zero]
  rw [compile_free c f _ z]

theorem execute_gate_free (g : Local (Frame p) (w+1)) :
    execute w q k l le c (gateStep d g) = execute w q k l le f (gateStep d g) :=
  execute_free w q k l le c f _ rfl

theorem execute_expand_free :
    execute w q k l le c (expandStep p w d) = execute w q k l le f (expandStep p w d) :=
  execute_free w q k l le c f _ rfl

theorem execute_observe_free (j : ℕ) (i : Fin (w+1)) :
    execute w q k l le c (observeStep d j i) = execute w q k l le f (observeStep d j i) := by
  apply execute_free
  unfold observeStep
  split <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.Wide.Common.Direct
