import MatBoundary
import PhysLayout
import PhysSuffix

/-! The common physical register has two spill slots and a clean
answer bit, including on every live label of maximal occupancy. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates QuantumSparseHadamard
open Frodo.KEM (Profile)
open Source.Translate SparseDB
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

private theorem spare {M Z X R : Type} [LinearOrder X] [Fintype X] [Fintype R]
    [Nonempty R] [Fintype M] [Fintype Z] {a b : ℕ}
    (cx : Address X a) (e : R ≃ Word b) (q : ℕ) (i j : M × Z × DB X R)
    (hi : right weight i ≤ q+2) (hj : right weight j ≤ q+2)
    (he : packBase cx e q i = packBase cx e q j) : i = j := by
  simp only [packBase,Prod.mk.injEq] at he
  refine Prod.ext he.1 (Prod.ext he.2.1 ?_)
  have h := @(SparseDB.layout cx e q).1 ⟨QuantumSparseStorage.encode i.2.2,hi⟩
    ⟨QuantumSparseStorage.encode j.2.2,hj⟩ he.2.2
  exact Function.LeftInverse.injective (f:=QuantumSparseStorage.encode)
    (g:=QuantumSparseStorage.decode) QuantumSparseStorage.decode_encode (congrArg Subtype.val h)

def answerFlip (p : Profile) (v : ℕ) : Equiv.Perm (Register p (v+1)) :=
  let f := fun x : Register p (v+1) => (x.1, Local.flip (Fin.last v) x.2)
  have inv : Function.Involutive f := by intro x; simp [f]
  Equiv.mk f f inv inv

theorem answerFlip_last (p : Profile) (v : ℕ) (x : Register p (v+1)) :
    (answerFlip p v x).2 (Fin.last v) = !(x.2 (Fin.last v)) := by
  simp [answerFlip,Local.flip]

variable {p : Profile} {w a h : ℕ} [LinearOrder (Derive p)]
    (cx : Address (Derive p) a) (q H k : ℕ) (m₀ : Field p)
    (y₀ : Entry p w) (cap : h ≤ H)

theorem layout_extra : Extended (layout cx q H k m₀ y₀ cap) := by
  intro x y hx hy g
  simp only [layout,label,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at g
  have he := extras_inj _ _ _ _ _ _ _ _ g.2.2
  apply join_records y₀ h x y _ (records_eq y₀ cap x y he.2.2)
  apply spare cx (seedBits p) q _ _ hx hy
  exact Prod.ext he.1 (Prod.ext ((reorder p w).injective (Prod.ext g.1 g.2.1)) he.2.1)

theorem layout_last (i : Label p w h) :
    ((layout cx q H k m₀ y₀ cap).label i).2 (Fin.last (Source.Translate.width p w +
      extra p w a q H k)) = false := by
  exact (Suffix.high _ _ (Fin.last _)).trans (extras_last ..)

theorem layout_clear (i j : Label p w h) :
    answerFlip p (Source.Translate.width p w + extra p w a q H k)
      ((layout cx q H k m₀ y₀ cap).label i) ≠ (layout cx q H k m₀ y₀ cap).label j := by
  intro eq
  have hc := congrArg (fun x : Register p (Source.Translate.width p w + extra p w a q H k + 1) =>
    x.2 (Fin.last _)) eq
  rw [answerFlip_last,layout_last,layout_last] at hc
  contradiction

end
end Frodo.Security.SeedOnly.UniformGate.Physical
