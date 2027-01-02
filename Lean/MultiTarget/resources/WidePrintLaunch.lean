import WideLayout
import StageStart

/-! The compatibility launcher remains width-independent after moving
its work wires past the shadow header. This equality does not improve
the cardinality-dependent cost of its exhaustive requests. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n a : ℕ}

def shiftedIns (xs : List (Op p n)) := Assembler.ins (Placement.lift (pin p n) xs)

theorem shifted_append (xs ys : List (Op p n)) :
    shiftedIns (xs ++ ys) = shiftedIns xs ++ shiftedIns ys := by
  simp only [shiftedIns,Placement.lift,Assembler.ins,List.map_append,List.flatMap_append]

theorem shifted_flatMap {ι : Type} (xs : List ι) (g : ι → List (Op p n)) :
    shiftedIns (xs.flatMap g) = xs.flatMap fun i => shiftedIns (g i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,shifted_append,ih,List.flatMap_cons]

variable (e : Fin a ≃ Fetch.Location p)

theorem shifted_samples (xs : List (Fin a)) (w b : ℕ) :
    shiftedIns (Fetch.samples e w xs) = shiftedIns (Fetch.samples e b xs) := by
  rw [Fetch.samples,Fetch.samples,shifted_flatMap,shifted_flatMap]
  rfl

theorem shifted_batch (r : Fetch.RowID p) (w b : ℕ) :
    shiftedIns (Fetch.batch e w r) = shiftedIns (Fetch.batch e b r) := by
  simp only [Fetch.batch,Fetch.batchAt,shifted_append]
  rw [shifted_samples e _ w b]
  cases r <;> rfl

theorem shifted_boot (w b : ℕ) :
    shiftedIns (Fetch.boot e w) = shiftedIns (Fetch.boot e b) := by
  unfold Fetch.boot Fetch.gather
  rw [shifted_flatMap,shifted_flatMap]
  exact congrArg (fun f => (Finset.univ : Finset (Fetch.RowID p)).toList.reverse.flatMap f)
    (funext fun r => shifted_batch e r w b)

theorem shifted_resize (n b : ℕ) (h : n = a+b+1) :
    shiftedIns (Fetch.resize e n b h) = shiftedIns (Fetch.boot e 0) := by
  subst n
  exact shifted_boot e b 0

theorem shifted_launch (p : Profile) (w : ℕ) :
    shiftedIns (Routed.Joint.launch p w) = shiftedIns (Fetch.boot (MatrixOracle.index p) 0) := by
  unfold Routed.Joint.launch Fetch.beginOps
  exact shifted_resize _ _ _ _

theorem launch_words (p : Profile) (w : ℕ) :
    Assembler.ins (Placement.lift (pin p _) (Routed.Joint.launch p w)) =
      Assembler.ins (Placement.lift (pin p _) (Routed.Joint.launch p 0)) :=
  (shifted_launch p w).trans (shifted_launch p 0).symm

end
end Frodo.Security.SeedOnly.UniformGate.Wide
