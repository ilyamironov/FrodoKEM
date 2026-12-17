import SeedOnly
import TwoMarks
import TwoSwaps
import SecurityProofs.Quantum.RewindFrame
import SecurityProofs.Quantum.RewindUnitary

/-! FrodoKEM coherent query gates. The compressed seed database changes
coordinates with the list of issued challenges. The ordinary prekey
read uses precisely the address of the seed read. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Ports
open QuantumChallengeCell QuantumDecapInstrument.Sequence SeedOnly
open Figure5MeasuredCompiler (compressedRead compressedRead_sum read_off)
open private QuantumDecapInstrument.Sequence.update from SecurityProofs.Quantum.DecapCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000

variable {X Y M J A R Z : Type} [Fintype X] [Fintype Z] [Fintype R] [Nonempty R]
attribute [local instance 2000] Classical.typeDecidableEq

def marks (a : J → Y) (p : Port Y A Z) : Finset (Z × DB X R) :=
  Frame.marks X R fun z => ∃ j, p.address z = a j

def work (U : Unitary Z) : Unitary (Z × DB X R) :=
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm Z (DB X R))
  (e.trans (act (fun _ => U))).trans e.symm

theorem work_apply (U : Unitary Z) (v : State (Z × DB X R)) :
    work U v = compute U v := by
  ext ⟨z,d⟩
  simp only [work,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

theorem work_undo (x : J → X) (r : J → R) (issued : List J)
    (U : Unitary Z) (v : State (Z × DB X R)) :
    work U (Frame.undo x r (fun _ => issued) v) = Frame.undo x r (fun _ => issued) (work U v) := by
  rw [work_apply, work_apply]
  ext ⟨z,d⟩
  rfl

theorem final_agree (y : J → Y) (p : Port Y M Z) (f : Y → M) (k : J → M)
    (b : Bool) (v : State (Z × DB X R)) :
    let w := keep (marks y p) v
    work (fixedQuery p f) w =
      work (fixedQuery p (if b then Patch.patch y f k else f)) w := by
  intro w
  cases b
  · simp
  simp only [ite_true,work_apply]
  ext ⟨z,d⟩
  let a := fun m => (p.write m).symm z
  change w (a (f (p.address z)),d) = w (a (Patch.patch y f k (p.address z)),d)
  by_cases hit : ∃ j, p.address z = y j
  · have zero (m : M) : w (a m,d) = 0 := by
      have eq : p.address (a m) = p.address z := by simpa [a] using (p.fixed m ((p.write m).symm z)).symm
      have mem : (a m,d) ∈ marks (X:=X) (R:=R) y p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [eq] using hit⟩
      simp [w,keep,mem]
    rw [zero,zero]
  · rw [Patch.outside y f k _ (fun j hj => hit ⟨j,hj.symm⟩)]

variable [LinearOrder X]

private theorem pair_patch (x : J → X) (p : Port X (R × M) Z) (g : X → M)
    (k : J → M) (v : State (Z × DB X R)) :
    let w := keep (marks x p) v
    Frame.gRead (seedPort g p) w = Frame.gRead (seedPort (Patch.patch x g k) p) w := by
  intro w
  ext ⟨z,d⟩
  rw [Frame.gRead_apply,Frame.gRead_apply]
  by_cases hit : ∃ j, p.address z = x j
  · obtain ⟨j,hj⟩ := hit
    have zero (z' : Z) (eq : p.address z' = x j) (db : DB X R) : w (z',db) = 0 := by
      have mem : (z',db) ∈ marks (X:=X) (R:=R) x p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,eq⟩
      simp [w,keep,mem]
    rw [read_off (seedPort g p) (x j) w zero z hj d,
      read_off (seedPort (Patch.patch x g k) p) (x j) w zero z hj d]
  · have eq (i : Option R) :
        (QuantumDecapInstrument.Sequence.update (seedPort g p) i).symm z =
          (QuantumDecapInstrument.Sequence.update (seedPort (Patch.patch x g k) p) i).symm z := by
      cases i with
      | none => rfl
      | some r =>
        change (p.write (r,g (p.address z))).symm z =
          (p.write (r,Patch.patch x g k (p.address z))).symm z
        rw [Patch.outside x g k _ (fun j hj => hit ⟨j,hj.symm⟩)]
    rw [compressedRead_sum,compressedRead_sum]
    simp only [eq]
    rfl

theorem pair_agree (x : J → X) (r : J → R) (issued : List J)
    (p : Port X (R × M) Z) (g : X → M) (k : J → M) (v : State (Z × DB X R)) :
    let w := keep (marks x p) v
    Frame.gRead (seedPort g p) w = Frame.undo x r (fun _ => issued)
      (Frame.gRead (seedPort (Patch.patch x g k) p) ((Frame.undo x r (fun _ => issued)).symm w)) := by
  intro w
  exact (pair_patch x p g k v).trans
    (Frame.undo_G_conj x r (fun _ => issued) (seedPort (Patch.patch x g k) p)
      (fun _ _ => rfl) v)

end
end Frodo.Security.QuantumPuncture.Rewind.Ports
