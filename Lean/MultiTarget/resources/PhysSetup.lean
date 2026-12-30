import PhysSetupBranch

/-! A single compiled experiment cannot distinguish hidden setup indices.
Its unmarked forward execution therefore constrains the whole adaptive
decision tree, in addition to the monitored readout. -/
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
set_option maxHeartbeats 420000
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

def Decision.reference :=
  Decision.value (Transport.realize (Transport.context pk fb enc pad s aux body) a [])
    (QuantumChallengeCell.emptyInit ψ)

theorem Linked.forward_eq (ok : Linked pk fb enc pad a ψ unit paired cap s aux body h T m b) :
    measureScript h T b = Decision.reference pk fb enc pad a ψ s aux body := by
  obtain ⟨e,g⟩ := ok
  refine (g.forward_eq (controller_safe pk fb enc pad a ψ unit paired cap s aux body) ?_).trans ?_
  · exact (Transport.controller pk fb enc pad a ψ unit paired cap s aux body).length.le.trans
      (Nat.le_mul_of_pos_left _ (by decide))
  · exact Decision.compileScore (Transport.realize (Transport.context pk fb enc pad s aux body) a [])
      (Transport.fits _ paired [] cap le_rfl) _ (empty_unit ψ unit)

end
end
end Frodo.Security.SeedOnly.Assembly

namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Games Rewind Assembly SparseDB Wire
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 340000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 5500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} [LinearOrder (Derive p)]
section
variable {u c n : ℕ} [NeZero u] [NeZero c] {K W : Type} [Fintype K] [Fintype W]
  {build : PublicData p u c → Assembly.Script p K}
  {A : Table p → Parallel.Strategy p W n u} {D Q d : ℕ}
  {fit : ∀ T pk, Parallel.Fits ((A T).play pk) D Q d}
  {base : Ietf.Primitives}
local notation "J" => GHS5.Slot u c

def decision (base : Ietf.Primitives) (A : Table p → Parallel.Strategy p W n u) (c : ℕ) [NeZero c]
    (v : GHS5.Slot u c → Rich p) (s : GHS5.Slot u c → Salt p) (aux : Shared.Coins p u c) (body : GHS5.Slot u c → Body p) : ℝ :=
  let pubs : Fin u → Pub p := fun i => (v (i,0)).1
  let T := (v (0,0)).2.1
  let g := (v (0,0)).2.2.1
  let fb := fun i => (v (i,0)).2.2.2
  let dig := g ∘ pubs
  let enc := fun x => (pke p (primitives p base T)).encrypt (pubs (Wire.digestOwner p dig x))
  let t := (A T).play pubs
  let start : History p u c := Hist.empty
  Decision.reference dig fb enc TwoMarks.pad (Wire.emit g (Parallel.compile t) start)
    ((A T).initial pubs) s aux body

theorem Refines.forward_eq (ok : Refines build base A D Q d fit) (v : J → Rich p)
    (s : J → Salt p) (aux : Shared.Coins p u c) (body : J → Body p) (m : J → Field p) :
    measureScript ((splitTape p).symm ((v (0,0)).2.2.1,aux.1,aux.2.1)) (v (0,0)).2.1
      (build ⟨fun i => (v (i,0)).1,fun i => (v (i,0)).2.2.2,s,aux.2.2,body,m⟩) =
      decision base A c v s aux body :=
  (ok v s aux body m).linked.forward_eq

end

variable {X : Type} {users caps work width : ℕ → ℕ}
    {a : Source.Family p users work} {b : Schedule p users caps width}
    {base : X → Ietf.Primitives} {n : ℕ} [NeZero (users n)] [NeZero (caps n)]
local notation "J" => GHS5.Slot (users n) (caps n)

/-- This constraint holds even when the layout witnesses differ. -/
theorem Corresponds.forward_eq (ok : Corresponds a b base n) (x y : X) (v : J → Rich p)
    (s : J → Salt p) (aux : Shared.Coins p (users n) (caps n)) (body : J → Body p) :
    decision (base x) (a.strategy n) (caps n) v s aux body =
    decision (base y) (a.strategy n) (caps n) v s aux body :=
  ((ok x).forward_eq v s aux body aux.2.2.1).symm.trans ((ok y).forward_eq v s aux body aux.2.2.1)

theorem no_common_decision (x y : X) (v : J → Rich p)
    (s : J → Salt p) (aux : Shared.Coins p (users n) (caps n)) (body : J → Body p)
    (gap : decision (base x) (a.strategy n) (caps n) v s aux body ≠
      decision (base y) (a.strategy n) (caps n) v s aux body) :
    ∀ (width : ℕ → ℕ) (schedule : Schedule p users caps width),
      ¬ Corresponds a schedule base n :=
  fun _ _ ok => gap (ok.forward_eq x y v s aux body)

end
end Frodo.Security.SeedOnly.UniformGate
