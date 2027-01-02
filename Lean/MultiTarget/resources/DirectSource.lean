import DirectTree
import DirectFlow
import PhysColumnsProof

/-! Trace semantics of observations in the original adaptive source.
The history records in the reference store an entire blank frame
containing one observed bit. Inactive arms can never create probes. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct
open QuantumPuncture Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 400

open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture.Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source Source.Translate PrivateCoins Assembly
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w d k n q : ℕ}

open Physical RewindAmplify QuantumChallengeCell QuantumSparseStorage.SlotGates
open Games QuantumDecapInstrument.Sequence Wire
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open private Branch.large from BranchLower

def first (b : Field p) (w : ℕ) : Wires p w ↪ Physical.Base p w where
  toFun x := (b,x,fun _ => none)
  inj' _ _ eq := congrArg (fun x => x.2.1) eq

def observation (p : Profile) (w : ℕ) : Bool ↪ Entry p w where
  toFun b := .inl (.inl (Source.blank p w b))
  inj' := by
    intro a b eq
    have e := Sum.inl.inj (Sum.inl.inj eq)
    simpa [Source.blank] using congrArg (fun y : Wires p w => y.2.2.2 0) e

theorem expose (b : Field p) (U : Unitary (Wires p w)) :
    Along (first b w) U (Branch.large (Field p) (Ports.work (X:=Derive p) (R:=Seed p) U)) := by
  intro s v eq x
  let z : State (Wires p w) := WithLp.toLp 2 (fun y => v (first b w y))
  have hz : z = s := by ext i; exact eq i
  change U z x = U s x
  rw [hz]

namespace Flow
variable (T : Table p) (g : G₁ p) (past : History p u c)

def reference (a : Flow w) := Wire.emit g (Parallel.compile (a.program T)) past

theorem height (a : Flow w) :
    Transport.height (reference T g past a) = a.count := by
  induction a with
  | finish => rfl
  | apply _ _ ih =>
    rw [reference,program,Parallel.compile,Wire.emit,Transport.height]
    exact ih
  | observe i b a ih =>
    rw [reference,program,Parallel.compile,Wire.emit,Transport.height,count]
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro x _
      split
      · rw [Parallel.compile,Wire.emit,Transport.height]
        exact ih.le
      · exact ih.le
    · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (Source.blank p w false)))
      simp only [read,Source.blank,ite_true,Bool.false_eq_true,ite_false]
      exact ih.ge

variable (V : Transport.View u c (Field p) (Field p) (Salt p) (Seed p) (Body p)) (b : Field p)

theorem quiet (a : Flow w) :
    Quiet ((Transport.realize V (reference T g past a) []).lower b) := by
  induction a with
  | finish => trivial
  | apply _ _ ih =>
    rw [reference,program,Parallel.compile,Wire.emit,Transport.realize,Branch.Tree.lower,Quiet]
    exact ih
  | observe i x a ih =>
    rw [reference,program,Parallel.compile,Wire.emit,Transport.realize,Branch.Tree.lower,Quiet]
    rintro ((y|_)|_)
    · dsimp only
      split
      · rw [Parallel.compile,Wire.emit,Transport.realize,Branch.Tree.lower,Quiet]
        exact ih
      · exact ih
    · trivial
    · trivial

theorem agrees (a : Flow w) :
    Matches (first b w) (observation p w) (fun x => read a.output x)
      ((Transport.realize V (reference T g past a) []).lower b) (a.paths T) := by
  induction a with
  | finish i =>
    rw [reference,program,Parallel.compile,Wire.emit,Transport.realize,Branch.Tree.lower,paths]
    apply Direct.final
    intro x
    simp only [Finset.mem_product,Finset.mem_singleton,
      Finset.mem_filter,Finset.mem_univ,true_and,and_true,output]
    exact and_iff_right rfl
  | apply g' a ih =>
    rw [reference,program,Parallel.compile,Wire.emit,Transport.realize,Branch.Tree.lower,paths,output]
    exact ih.gate (expose _ _)
  | observe i x a ih =>
    rw [reference,program,Parallel.compile,Wire.emit,Transport.realize,Branch.Tree.lower,paths,output]
    refine Matches.sample (fun bit => ?_) (fun _ => rfl)
    cases bit
    · simp only [observation,Function.Embedding.coeFn_mk,read,Source.blank,ite_true,
        Bool.false_eq_true,ite_false]
      exact ih
    · simp only [observation,Function.Embedding.coeFn_mk,read,Source.blank,ite_true]
      rw [Parallel.compile,Wire.emit,Transport.realize,Branch.Tree.lower]
      exact ih.gate (expose _ _)

end Flow
end
end Frodo.Security.SeedOnly.UniformGate.Direct
