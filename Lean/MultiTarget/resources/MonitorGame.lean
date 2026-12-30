import MonitorMatch
import SparseController

/-! Instantiate the local compilation theorem at the controller of the
public experiment. Its plan and the sparse weight are determined by the
source strategy. In particular the caller does not supply a growth proof. -/
namespace Frodo.Security.SeedOnly.Assembly
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Games Rewind
open Frodo.KEM (Profile)
open GHS25.Selector.Shift (Law)
open SparseDB Wire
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

def Linked : Prop :=
  ∃ e : Layout (recordWeight (right (Y:=M) (weight (X:=D × M × S) (Z:=Z) (R:=R))) (HistoryLabel ⊕ M) (Transport.height a)) (2*(q+d)) K,
    Assembly.Compatible e h T m (Transport.controller pk fb enc pad a ψ unit paired cap s aux body).plan b

theorem Linked.win (ok : Linked pk fb enc pad a ψ unit paired cap s aux body h T m b) :
    Hybrid.win (((b.compile (q+d)).atTape h).output T .once) =
      Hybrid.win (Transport.readout pk fb enc pad a ψ unit paired cap s aux body m .once) := by
  obtain ⟨e,g⟩ := ok
  exact g.correct (controller_safe pk fb enc pad a ψ unit paired cap s aux body)
    (Transport.controller pk fb enc pad a ψ unit paired cap s aux body).length le_rfl

theorem Linked.length (ok : Linked pk fb enc pad a ψ unit paired cap s aux body h T m b) :
    b.cells.length = q+d := by
  obtain ⟨e,g⟩ := ok
  exact g.probes.length_eq.symm.trans
    (Transport.controller pk fb enc pad a ψ unit paired cap s aux body).length

end

local notation "J" => GHS5.Slot u c
variable (build : PublicData p u c → Script p K) (base : Ietf.Primitives)
    (A : Table p → Parallel.Strategy p W n u)
    (D Q d : ℕ) (fit : ∀ T pk, Parallel.Fits ((A T).play pk) D Q d)

/-- The same program is used for all completions of the public input.
Only the verification of its constituents uses the hidden tables. -/
def Parts : Prop :=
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
    Linked dig fb enc TwoMarks.pad (Wire.emit g (Parallel.compile t) start)
      ((A T).initial pubs) ((A T).unit pubs) (parallel_paired g t start)
      (parallel_bound witness t D Q d (fit T pubs)) s aux body
      ((splitTape p).symm (g,aux.1,aux.2.1)) T m (build ⟨pubs,fb,s,aux.2.2,body,m⟩)

def emit (t : ℕ) (z : PublicData p u c) := (build z).compile t

theorem assembled (ok : Parts build base A D Q d fit) :
    Shared.Implements (fullMachine (emit build (Q+d))) base A D Q d fit := by
  intro v s a body m
  exact (ok v s a body m).win

theorem parts_length (ok : Parts build base A D Q d fit) (z : PublicData p u c) :
    (build z).cells.length = Q+d := by
  let v : J → Rich p := fun j => (z.keys j.1, Classical.arbitrary _, Classical.arbitrary _, z.fallback j.1)
  let aux : Shared.Coins p u c := (Classical.arbitrary _, Classical.arbitrary _, z.pads)
  exact (ok v z.salt aux z.body z.candidate).length

end
end Frodo.Security.SeedOnly.Assembly
