import UniformBasis
import UniformCount
import UniformSourceCost

/-! Matching an instrumented presentation to the original strategy.
The checks use individual basis columns and the support of each
predicate circuit. The checker never assumes equality of output laws. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Games Rewind
open Frodo.KEM (Profile)
open GHS25.Selector.Shift (Law)
open SparseDB Wire Assembly
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 260000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 5500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c n : ℕ} [NeZero u] [NeZero c]
  {K W : Type} [Fintype K] [Fintype W] [LinearOrder (Derive p)]

section
open GHS5 QuantumDecapInstrument.Sequence
variable {D M S R C Z : Type}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)] [Fintype C]
local notation "HistoryLabel" => Z ⊕ Option (D × M × S)
attribute [local instance 2000] Classical.typeDecidableEq

variable (pk : Fin u → D) (fb : Fin u → M) (enc : D → M → R → C)
    (pad : M → Equiv.Perm M)
    (a : Code u c D M S R C M Z) (ψ : State Z) (unit : ‖ψ‖ = 1)
    (paired : Transport.Paired a) {q d : ℕ} (cap : Bounded a Finset.univ q q d)
    (s : (GHS5.Slot u c) → S) (aux : Exchange.Coins (GHS5.Slot u c) D M S C) (body : (GHS5.Slot u c) → C)
    (h : PrivateCoins.Tape p) (T : Table p) (m : (GHS5.Slot u c) → M) (b : Script p K)

def Columns : Prop :=
  ∃ e : Layout (recordWeight (right (Y:=M) (weight (X:=D × M × S) (Z:=Z) (R:=R))) (HistoryLabel ⊕ M) (Transport.height a)) (2*(q+d)) K,
    BasisParts e h T m (Transport.controller pk fb enc pad a ψ unit paired cap s aux body).plan b

theorem Columns.linked (g : Columns pk fb enc pad a ψ unit paired cap s aux body h T m b) :
    Linked pk fb enc pad a ψ unit paired cap s aux body h T m b := by
  obtain ⟨e,ok⟩ := g
  exact ⟨e,ok.correct⟩

end

local notation "J" => GHS5.Slot u c
variable (build : PublicData p u c → Script p K) (base : Ietf.Primitives)
    (A : Table p → Parallel.Strategy p W n u)
    (D Q d : ℕ) (fit : ∀ T pk, Parallel.Fits ((A T).play pk) D Q d)

/-- The same program is used for all completions of the public input.
Only the verification of its constituents uses the hidden tables. -/
def Refines : Prop :=
  ∀ (v : J → Rich p) (s : J → Salt p) (aux : Shared.Coins p u c)
      (body : J → Body p) (m : J → Field p),
    let pubs : Fin u → Pub p := fun i => (v (i,0)).1
    let T := (v (0,0)).2.1
    let g := (v (0,0)).2.2.1
    let fb := fun i => (v (i,0)).2.2.2
    let dig := g ∘ pubs
    let enc := fun x => (pke p (primitives p base T)).encrypt (pubs (Frodo.Security.SeedOnly.Wire.digestOwner p dig x))
    let t := (A T).play pubs
    let start : History p u c := Hist.empty
    let witness := cfg (u:=u) base c (Classical.arbitrary _,T,g)
    Columns dig fb enc TwoMarks.pad (Wire.emit g (Parallel.compile t) start)
      ((A T).initial pubs) ((A T).unit pubs) (parallel_paired g t start)
      (parallel_bound witness t D Q d (fit T pubs)) s aux body
      ((splitTape p).symm (g,aux.1,aux.2.1)) T m (build ⟨pubs,fb,s,aux.2.2,body,m⟩)

theorem Refines.parts (h : Refines build base A D Q d fit) :
    Assembly.Parts build base A D Q d fit := by
  intro v s a body m
  exact (h v s a body m).linked

end
end Frodo.Security.SeedOnly.UniformGate
