import UniformSourceCost
import StructReadout
import PhysLayoutCore

/-! A probe can check the two marked addresses in one scan of the
challenge slots. A refusal checks only the slots already issued. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}

abbrev View (p : Profile) (u c : ℕ) :=
  Transport.View u c (Field p) (Field p) (Salt p) (Seed p) (Body p)
abbrev Slot (u c : ℕ) := GHS5.Slot u c
abbrev Labels (p : Profile) := TwoMarks.Labels (Field p) (Field p) (Salt p) (Body p)

def slots (u c : ℕ) : List (Slot u c) :=
  (List.finRange u).flatMap fun i => (List.finRange c).map fun j => (i,j)

theorem slot_count (u c : ℕ) : (slots u c).length = u*c := by
  have aux (l : List (Fin u)) :
      (l.flatMap fun i => (List.finRange c).map fun j => (i,j)).length = l.length*c := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_finRange,
        List.length_cons,Nat.succ_mul, Nat.add_comm]
  rw [slots,aux,List.length_finRange]

theorem all_slots (j : Slot u c) : j ∈ slots u c :=
  List.mem_flatMap.mpr ⟨j.1, by simp, List.mem_map.mpr ⟨j.2,by simp,rfl⟩⟩

variable (V : View p u c) (m : Slot u c → Field p)

def matchAt (z : Labels p) (j : Slot u c) : Bool :=
  decide (z.derive = some (V.pk j.1, m j, V.salt j)) ||
    decide (z.final = some (V.body j, V.salt j, V.pad j (m j)))

def mark (z : Labels p) : Bool := (slots u c).any (matchAt V m z)

private theorem probe_law {I J M : Type} [Fintype I] (t : Probe I J M)
    (m : J → M) (i : I) :
    i ∈ (t.layer m).marked ↔ ∃ a ∈ t.candidates i, m a.1 = a.2 := by
  simp only [Probe.layer,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mark_iff (z : Labels p) :
    mark V m z = true ↔
      ∃ a ∈ TwoMarks.candidates (Transport.dg V) V.body V.salt V.pad z, m a.1 = a.2 := by
  let U := LinearIsometryEquiv.refl ℂ (State Unit)
  have a := TwoMarks.marked_iff (Transport.dg V) V.body V.salt V.pad (fun _ : Unit => z) U U m ()
  rw [probe_law] at a
  refine Iff.trans ?_ a.symm
  simp only [mark,List.any_eq_true,all_slots,true_and,matchAt,Bool.or_eq_true,decide_eq_true_eq,
    exists_or,Transport.dg]

def denied (l : List (Slot u c)) (i : Fin u) (ct : Cipher p) : Bool :=
  l.any fun j => decide ((j.1,V.body j,V.salt j) = (i,ct.1,ct.2))

theorem denied_iff (l : List (Slot u c)) (i : Fin u) (ct : Cipher p) :
    denied V l i ct = true ↔
      GHS5.Plan.forbidden false V.pk (Transport.issued V l) i ct.1 ct.2 := by
  simp only [denied,List.any_eq_true,decide_eq_true_eq,GHS5.Plan.forbidden,Bool.false_eq_true,
    ↓reduceIte,Transport.issued,List.mem_map]
  constructor
  · intro h; exact ⟨i,h,rfl⟩
  · rintro ⟨j,h,rfl⟩; exact h

open private QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel

/-- Read the address tag once. Neither oracle table nor the work register
is used to find the two labels of a transform probe. -/
def laneLabels (a : Figure5QuantumCPA.Addr p) : Labels p :=
  ⟨some ((match a with | .inr (.inl d) => some d | _ => none).getD
      (Vector.replicate _ 0,Vector.replicate _ 0,Vector.replicate _ 0)),
   some ((match a with | .inr (.inr f) => some f | _ => none).getD
      (⟨fun _ _ => 0,fun _ _ => 0⟩,Vector.replicate _ 0,Vector.replicate _ 0))⟩

theorem laneLabels_ok (z : Wires p w) :
    laneLabels (z.1 0) =
      ⟨some ((QuantumMeasuredParallel.g2 (p:=p) (W:=Aux p w) (0 : Fin 1)).address z),
       some ((QuantumMeasuredParallel.finalHash (p:=p) (W:=Aux p w) (0 : Fin 1)).address z)⟩ := rfl

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
