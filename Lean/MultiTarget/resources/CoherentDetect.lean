import CoherentSpace
import CoherentMux
import WideJoin

/-! A clean register of instruction bits can stay in place during every
probe and terminal test. It occupies no extra lookup or control slot. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Physical

section
variable (F : Type) [Fintype F] {I J : Type} [Fintype I] [Fintype J]
    {weight : I → ℕ} {bound : ℕ}

def passive (V : Unitary J) : Unitary (Word F × J) :=
  act (fun _ : Word F => V)

def flagged (T : Finset J) : Finset (Word F × J) :=
  Finset.univ.filter fun y => y.2 ∈ T

theorem lift_test {L : Layout weight bound J} {E : Finset I} {V : Unitary J} {T : Finset J}
    (ok : BasisTest L E V T) :
    BasisTest (Extend.lift (clean_inj (F:=F)) L) E (passive F V) (flagged F T) := by
  refine Extend.test clean_inj L ?_ E T (flagged F T) ?_ ok
  · intro s t right x
    change V (WithLp.toLp 2 (fun i => t (clean F i))) x = V s x
    apply congrArg (fun ψ => V ψ x)
    ext i
    exact right i
  · intro x
    simp [flagged,clean]

end

open BitSparse.Packed (reserveSize)
open WideRead.Board (reserve)
variable (F : Type) [Fintype F]

def marks (p : Profile) (w u c q k : ℕ) : Finset (Word F × Space p w q k (reserve p w u c q)) :=
  flagged F (Finset.univ.filter fun y : WideRead.Board.Shared p w u c q (reserveSize p w q k) =>
    WideRead.Board.result w u c q (reserveSize p w q k) y = true)

variable (cx : Address (Derive p) (addressWidth p))
variable {users widths : ℕ → ℕ}
    (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    {t : ℕ} (coin : Coins p t) (T : Table p) (k : ℕ) (idx : Option ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "R" => Routed.Joint.programs a j cap z (PrivateCoins.eval coin) T
local notation "S" => reserveSize p W Q k
local notation "L" => reserve p W U cap Q

def detect : Unitary (Word F × Space p W Q k L) :=
  passive F (WideRead.Board.concrete W U cap Q S z idx
    (Source.Adaptive.Readout.output a j z.1.keys) T (Source.Adaptive.Readout.output_le a j z.1.keys) coin)

theorem detector (base : Ietf.Primitives) :
    BasisTest (Extend.lift (clean_inj (F:=F)) (Wide.Common.layout cx W Q S L (R).fits))
      (Finset.univ.filter (Control.Structural.test z.1.candidate (R).tree (R).height idx))
      (detect F a j cap z coin T k idx) (marks F p W U cap Q k) := by
  apply lift_test F
  intro x _ y hy
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  apply WideRead.Board.concrete_column S idx (PrivateCoins.eval coin) T cx a j cap z base coin rfl x y
  exact hy

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
