import PhysLayout
import PhysSuffix

/-! The flat decision tests a positive source output and a negative
response flag. A CNOT followed by a Toffoli computes their conjunction
directly on the final spare wire without altering either control. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open Source.Translate SparseDB Assembly PrivateCoins
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w a n : ℕ}

private def ANDNOT (p : Profile) (i j t : Fin n) : List (Op p n) :=
  [.localGate (.cx i t), .localGate (.ccx i j t)]

private theorem conjunction (h : Tape p) (T : Table p) (i j t : Fin n)
    (it : i ≠ t) (jt : j ≠ t) (ij : i ≠ j) (x : Register p n) (α : ℂ) :
    gate h T (block (ANDNOT p i j t)) (EuclideanSpace.single x α) =
    EuclideanSpace.single (Local.toggle t (fun y => y.2 i && !(y.2 j)) x) α := by
  change (Local.ccx i j t).run ((Local.cx i t).run (EuclideanSpace.single x α)) = _
  have ok : i ≠ t ∧ j ≠ t ∧ i ≠ j := ⟨it,jt,ij⟩
  simp only [Local.run,dite_eq_left it,dite_eq_left ok,Local.toggleGate,
    EuclideanSpace.piLpCongrLeft_single]
  change EuclideanSpace.single
    (Local.toggle t (fun y => y.2 i && y.2 j) (Local.toggle t (fun y => y.2 i) x)) α = _
  cases hi : x.2 i <;> cases hj : x.2 j <;>
    simp [Local.toggle,hi,hj,Local.flip,it,jt]

private theorem detect (h : Tape p) (T : Table p) (i j t : Fin n)
    (it : i ≠ t) (jt : j ≠ t) (ij : i ≠ j) (x y : Register p n) (ht : x.2 t = false)
    (supp : gate h T (block (ANDNOT p i j t)) (EuclideanSpace.single x 1) y ≠ 0) :
    y ∈ probeBit p t ↔ x.2 i = true ∧ x.2 j = false := by
  rw [conjunction h T i j t it jt ij] at supp
  have eq : y = Local.toggle t (fun y => y.2 i && !(y.2 j)) x := by
    by_contra ne
    exact supp (by simp [ne])
  rw [eq,probeBit_mem]
  cases hi : x.2 i <;> cases hj : x.2 j <;> simp [Local.toggle,Local.flip,hi,hj,ht]

private def basisOne (x : Register p n) : State (Register p n) := EuclideanSpace.single x 1

private theorem same {de : DecidableEq (Register p n)} (z : Register p n) :
    @EuclideanSpace.single _ ℂ _ de z 1 = basisOne z := by
  unfold basisOne
  congr 1
  exact Subsingleton.elim _ _

def decision (p : Profile) (k : ℕ) (i : Fin (w+1)) :
    List (Op p (Source.Translate.width p w + (k+1))) :=
  ANDNOT p (Fin.castAdd (k+1) (Fin.natAdd (spill p) i))
    (Fin.natAdd (Source.Translate.width p w) (0 : Fin (k+1)))
    (Fin.last (Source.Translate.width p w+k))

theorem decision_length (p : Profile) (k : ℕ) (i : Fin (w+1)) :
    (decision p k i).length = 2 := rfl

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem decision_correct (w : ℕ) (cx : Address (Derive p) a) (q k : ℕ)
    (m₀ : Field p) (h : Tape p) (T : Table p) (i : Fin (w+1)) :
    BasisTest (flat w cx q k m₀)
      ({m₀} ×ˢ ((Finset.univ.filter fun z : Source.Wires p w => z.2.2.2 i) ×ˢ Finset.univ))
      (gate h T (block (decision p (extra p w a q 0 k) i)))
      (probeBit p (Fin.last (Source.Translate.width p w + extra p w a q 0 k))) := by
  intro x _ y supp
  let K := extra p w a q 0 k
  let N := Source.Translate.width p w
  let f := Fin.natAdd N (0 : Fin (K+1))
  let t := Fin.natAdd N (Fin.last K)
  let r := Fin.castAdd (K+1) (Fin.natAdd (spill p) i)
  have ft : f ≠ t := by
    have hv : 0 < K := aux_room p w a q k
    intro eq
    have e := congrArg Fin.val eq
    simp [f,t] at e
    omega
  have ht : ((flat w cx q k m₀).label x).2 t = false := by
    rw [flat_label w cx q k m₀ x]
    exact (Suffix.high _ _ _).trans (aux_last ..)
  have h0 : ((flat w cx q k m₀).label x).2 f = decide (x.1 ≠ m₀) := by
    rw [flat_label w cx q k m₀ x]
    exact (Suffix.high _ _ _).trans (aux_flag ..)
  have hi : ((flat w cx q k m₀).label x).2 r = true ↔ x.2.1.2.2.2 i = true := by
    rw [flat_label w cx q k m₀ x]
    dsimp only [r]
    rw [Suffix.low, ←probeBit_mem, Source.Translate.probe]
  rw [same] at supp
  exact (detect h T r f t (Suffix.ne _ _) ft (Suffix.ne _ _) _ _ ht supp).trans (by
    rw [hi,h0]
    have ex (b : Base p w) :
        b.2.1.2.2.2 i = true ∧ decide (b.1 ≠ m₀) = false ↔
        b ∈ ({m₀} ×ˢ ((Finset.univ.filter fun z : Source.Wires p w => z.2.2.2 i) ×ˢ Finset.univ)) := by
      simp only [Finset.mem_product,Finset.mem_singleton,Finset.mem_filter,Finset.mem_univ]
      simp [and_comm]
    exact ex x)

end
end Frodo.Security.SeedOnly.UniformGate.Physical
