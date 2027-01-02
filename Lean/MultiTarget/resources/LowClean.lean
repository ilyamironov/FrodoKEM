import LowCompute
import LowExprGates
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u n k : ℕ} (B : Board p u n k)
variable (h : Tape p) (T : Table p)
local notation "op" => fun xs => Assembly.gate h T (AddressWire.run xs)

theorem mark_moves (x : AddressWire.Space p n)
    (zero : ∀ r, x.2.2 (B.bit r) = false) (cl : ∀ j, x.2.2 (B.stack j) = false) :
    Moves (Assembly.gate h T (AddressWire.run (mark B))) x
      (x.1,x.2.1,put x.2.2 B.out ((formula p u).eval (x.2.2 ∘ B.input))) := by
  let vals := x.2.2 ∘ B.input
  let v := (formula p u).eval vals
  obtain ⟨y,fwd,rest,hit⟩ := scan_moves B h T _ (visits_nodup u) x cl
  have sy : y ∘ B.bit = summary p vals := by
    funext r
    rw [Function.comp_apply,hit r (visits_all r),zero,Bool.false_xor]
  have cy (i) : y (B.stack i) = false :=
    (rest _ (fun t _ => (B.free t i).symm)).trans (cl i)
  have mid := Route.place_moves (expression tests u) B.bit B.out (aux B) B.far
    (fun _ _ => B.free _ _) (fun _ => B.endFree _) (aux_inj B) h T (x.1,x.2.1,y)
    (fun _ => cy _)
  dsimp only at mid
  rw [sy,summary_ok] at mid
  let z := put y B.out v
  have cz (i) : z (B.stack i) = false := (other _ _ (B.endFree i).symm).trans (cy i)
  have sz : z ∘ B.input = vals := funext fun r =>
    (other _ _ (B.sep r)).trans (rest _ (fun t _ => B.apart r t))
  obtain ⟨w,back,keep,clear⟩ := scan_moves B h T _ (visits_nodup u) (x.1,x.2.1,z) cz
  have done : w = put x.2.2 B.out v := by
    funext j
    by_cases occ : ∃ t, j = B.bit t
    · obtain ⟨t,rfl⟩ := occ
      have e : w (B.bit t) = (z (B.bit t) ^^ summary p (z ∘ B.input) t) :=
        clear t (visits_all t)
      rw [e,sz,show z (B.bit t) = y (B.bit t) from other _ _ (B.far t),
        show y (B.bit t) = summary p vals t from congrFun sy t,Bool.xor_self,
        other _ _ (B.far t),zero]
    · have diff : ∀ t ∈ visits u, j ≠ B.bit t := fun t _ eq => occ ⟨t,eq⟩
      refine (keep _ diff).trans ?_
      change put y B.out v j = _
      by_cases isOut : j = B.out
      · subst j
        rw [put_here,put_here,rest _ (fun t _ => (B.far t).symm)]
      · rw [other _ _ isOut,other _ _ isOut,rest _ diff]
  rw [done] at back
  rw [mark,AddressWire.run_append,AddressWire.run_append]
  exact (fwd.next mid).next back

theorem mark_elementary : ∀ g ∈ mark B, MarkGate.Elementary g := by
  have a : ∀ g ∈ compute B, MarkGate.Elementary g := by
    intro g hg
    obtain ⟨r,_,h'⟩ := List.mem_flatMap.mp hg
    exact elementary p (probe p r.2) (fun t => B.input (r.1,t)) (B.bit r) (frames B r.2)
      (fun _ => B.apart _ _) (fun _ _ => B.clean _ _) (fun _ => B.free _ _)
      (frames_inj B r.2) g h'
  intro g hg
  simp only [mark,List.mem_append] at hg
  rcases hg with (e|e)|e
  · exact a g e
  · exact Route.place_elementary p _ B.bit B.out (aux B) B.far
      (fun _ _ => B.free _ _) (fun _ => B.endFree _) (aux_inj B) g e
  · exact a g e

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
