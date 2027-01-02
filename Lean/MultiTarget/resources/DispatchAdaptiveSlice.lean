import DispatchAdaptiveFixed
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Routed.Joint Physical.HeaderGate
open QuantumChallengeCell RewindAmplify SparseDB
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
variable {u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

/-- Include width zero, which has one live source wire. All extra wires
are free to take arbitrary values and stay fixed throughout each branch. -/
def extra (v : Bits (w+1)) (x : Bits 1) : Bits (w+1) :=
  fun i => if i = 0 then x 0 else v i

def more (v : Bits (w+1)) (x : Wires p 0) : Wires p w :=
  (x.1,x.2.1,x.2.2.1,extra v x.2.2.2)

abbrev PairState (p : Profile) (w : ℕ) :=
  Wires p w × DB (Derive p) (Seed p)

def pairUp (v : Bits (w+1)) (x : PairState p 0) : PairState p w :=
  (more v x.1,x.2)

def up (v : Bits (w+1)) (x : Physical.Base p 0) : Physical.Base p w :=
  (x.1,pairUp v x.2)

def down (x : Physical.Base p w) : Physical.Base p 0 :=
  (x.1,(x.2.1.1,x.2.1.2.1,x.2.1.2.2.1,fun _ => x.2.1.2.2.2 0),x.2.2)

theorem up_down (x : Physical.Base p w) : up x.2.1.2.2.2 (down x) = x := by
  have eq : extra x.2.1.2.2.2 (fun _ => x.2.1.2.2.2 0) = x.2.1.2.2.2 := by
    funext j
    by_cases h : j = 0 <;> simp [extra,h]
  simp only [up,pairUp,more,down,eq]

variable (v : Bits (w+1))

theorem large_up {U : Unitary (PairState p 0)} {V : Unitary (PairState p w)}
    (h : Along (pairUp v) U V) :
    Along (up v) (Branch.large _ U) (Branch.large _ V) := by
  rintro s t eq ⟨a,x⟩
  exact h (WithLp.toLp 2 fun y => s (a,y)) (WithLp.toLp 2 fun y => t (a,y))
    (fun y => eq (a,y)) x

theorem work_up {U : Unitary (Wires p 0)} {V : Unitary (Wires p w)}
    (h : Along (more v) U V) : Along (pairUp v) (Ports.work U) (Ports.work V) := by
  rintro s t eq ⟨a,d⟩
  rw [Ports.work_apply,Ports.work_apply]
  exact h (WithLp.toLp 2 fun y => s (y,d)) (WithLp.toLp 2 fun y => t (y,d))
    (fun y => eq (y,d)) a

open Figure5MeasuredCompiler (compressedRead_sum)
open private QuantumDecapInstrument.Sequence.update from SecurityProofs.Quantum.DecapCircuit

theorem read_up (pre : Derive p → Field p) : Along (pairUp v)
    (Rewind.Frame.gRead (seedPort pre (QuantumMeasuredParallel.g2 (0 : Fin 1))))
    (Rewind.Frame.gRead (seedPort pre (QuantumMeasuredParallel.g2 (0 : Fin 1)))) := by
  rintro s t eq ⟨a,d⟩
  unfold pairUp
  rw [Rewind.Frame.gRead_apply,Rewind.Frame.gRead_apply,compressedRead_sum,compressedRead_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (_ * ·)
  have same (x : Wires p w) (y : Wires p 0) (m n : DB (Derive p) (Seed p))
      (h : x = more v y) (k : m = n) : t (x,m) = s (y,n) := by
    subst x m
    exact eq (y,n)
  refine same _ _ _ _ ?_ ?_
  · cases i <;> rfl
  · rfl

theorem atom_up (h : Tape p) (T : Table p) (a : Atom p) :
    Along (up v) (atom h T 0 a) (atom h T w a) := by
  cases a with
  | expand =>
    apply large_up; apply work_up
    intro s t eq x
    exact eq (x.1,x.2.1,(x.2.2.1.1,QROM.wordXor x.2.2.1.2
      (publicCode p (Shared.read T x.2.2.1.1))),x.2.2.2)
  | launch => apply large_up; apply work_up; exact fun _ _ eq => eq
  | digest =>
    apply large_up
    apply work_up
    intro s t eq x
    let P := QuantumMeasuredParallel.g1 (p:=p) (W:=Aux p 0) (0 : Fin 1)
    exact eq ((P.write ((splitTape p h).1 (P.address x))).symm x)
  | lanePre => apply large_up; exact fun _ _ eq => eq
  | lanePost =>
    apply large_up
    apply (read_up v (splitTape p h).2.1).then_gate
    apply work_up
    intro s t eq x
    let P := QuantumMeasuredParallel.finalHash (p:=p) (W:=Aux p 0) (0 : Fin 1)
    exact eq ((P.write ((splitTape p h).2.2 (P.address x))).symm x)
  | requestPre => exact fun _ _ eq => eq
  | swap a b =>
    rintro s t eq ⟨m,x⟩
    let : DecidableEq (Field p) := Classical.typeDecidableEq _
    exact eq ((Equiv.swap a b).symm m,x)

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed
