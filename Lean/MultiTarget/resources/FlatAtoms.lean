import FlatCode
import RouteElementary

/-! The ordered history transposition uses only X, CNOT and Toffoli
    instructions on distinct pins. Both added controls and both wire
    embeddings preserve that property. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Routed.Joint.Switch.Focus (plan plan_size missing formulaGates)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open Figure5Expansion PrivateCoins Rewind Assembly Physical.HeaderGate
open SelectWrite (Board)
open Structural.Control (en atBit tmp compileAll)
open MarkGate (Elementary)
variable {p : Profile} {n m b d : ℕ}

private abbrev atom (p : Profile) (g : Local (Header p) n) :=
  Elementary (p:=p) (.legacy (.localGate g))

private theorem issue_atoms {I O : Type} [Fintype O] {F : O → Expr I} {k : ℕ}
    (A : StructPort.Route.Layer F n k) (l : List O) :
    ∀ g ∈ l.flatMap (A.issue (Header p)), atom p g := by
  intro g hg
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hg
  apply place_elementary p (F j) A.src (A.dst j) (A.tmp ∘ A.mem j) (A.apart j)
    (fun i t => A.away i _) (fun t => A.far j _)
    (A.inj.comp (fun _ _ h => Fin.ext (congrArg (@Fin.val (3*k+2)) h)))
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨g,hj,rfl⟩,rfl⟩

private theorem record_atoms (p : Profile) (f : BitRecord.Format m b) (i : Fin d) :
    ∀ g ∈ record (Header p) f i, atom p g := by
  intro g hg
  simp only [record,List.mem_append] at hg
  rcases hg with (h|h)|h
  · exact issue_atoms (BitRecord.mark f i) _ g h
  · exact issue_atoms (BitRecord.applyMask f i) _ g h
  · exact issue_atoms (BitRecord.mark f i) _ g h

private theorem control_atoms (l : List (Local (Header p) n)) (h : ∀ g ∈ l, atom p g) :
    ∀ g ∈ compileAll l, atom p g := by
  intro u hu
  obtain ⟨g,hg,em⟩ := List.mem_flatMap.mp hu
  have a := h g hg
  cases g with
  | x i =>
    simp only [Structural.Control.compile,List.mem_singleton] at em
    subst u
    exact Structural.Control.end_ne _
  | cx x i =>
    simp only [Structural.Control.compile,List.mem_singleton] at em
    subst u
    exact ⟨Structural.Control.end_ne _,
      fun eq => a ((Structural.Control.atBit_eq x i).mp eq),Structural.Control.end_ne _⟩
  | ccx x y i =>
    change x ≠ i ∧ y ≠ i ∧ x ≠ y at a
    simp only [Structural.Control.compile,ite_eq_left a,List.mem_cons,List.not_mem_nil,or_false] at em
    rcases em with rfl|rfl|rfl
    · exact ⟨Structural.Control.en_tmp,Structural.Control.ntmp _,Structural.Control.end_ne _⟩
    · exact ⟨Structural.Control.tmp_ne _,
        fun eq => a.2.1 ((Structural.Control.atBit_eq y i).mp eq),Structural.Control.tmp_ne _⟩
    · exact ⟨Structural.Control.en_tmp,Structural.Control.ntmp _,Structural.Control.end_ne _⟩
  | _ => exact False.elim a

private theorem wire_atom {k : ℕ} (e : Fin n ↪ Fin k) (g : Local (Header p) n)
    (h : atom p g) : atom p (UniformGate.Placement.wire e g) := by
  cases g with
  | x => trivial
  | cx => exact e.injective.ne h
  | ccx => exact ⟨e.injective.ne h.1,e.injective.ne h.2.1,e.injective.ne h.2.2⟩
  | _ => exact False.elim h

private theorem placed_atoms {k : ℕ} (e : Fin n ↪ Fin k)
    (B : Board n m b d) (p : Profile) (f : BitRecord.Format m b) :
    ∀ g ∈ AddressWire.Install.code e (program B p f), Elementary g := by
  intro g hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
  obtain ⟨op,ho,rfl⟩ := List.mem_map.mp hi
  obtain ⟨op',ho',rfl⟩ := List.mem_map.mp ho
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ho'
  have controlled := control_atoms _ (control_atoms _ (record_atoms p f i))
  exact wire_atom e _ (wire_atom (B.wires i) _ (controlled z hz))

variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
attribute [local irreducible] placeWidth pool

theorem write_elementary : ∀ g ∈ write a sz j, MarkGate.Elementary g :=
  placed_atoms (shift (dataBits p (users j)) (pool p (users j)) (placeWidth a sz j))
    (SelectWrite.place a sz j).board p
    (BitRecord.selectionFormat (Classical.arbitrary (Field p)) (widths j))

theorem write_charge (fee : ℕ) :
    AddressWire.charge fee (write a sz j) = (write a sz j).length :=
  elementary_charge _ (write_elementary a sz j) fee


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
