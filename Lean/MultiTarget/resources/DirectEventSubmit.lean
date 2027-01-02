import DirectEventMachine

/-! Correspondence of the request handler with both nested measurements.
The marked query precedes the reply record, so a mark at index zero
does not depend on the presence or value of that record. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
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
open QuantumChallengeCell
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (V : View p u c) (m : Slot u c → Field p) (b : Field p)

open private Branch.request from BranchLower

def reference (a : Target p w u c) (l : List (Slot u c)) (i : Option ℕ)
    (x : Physical.Label p w n) : Prop :=
  Control.Structural.test m ((Transport.realize V a l).lower b) n i x

def Continues (k : Continue p w u c) (a : Reply p → History p u c → Target p w u c) : Prop :=
  ∀ (y : Reply p) (h : History p u c) (l : List (Slot u c)) (i : Option ℕ)
    {d : ℕ} (x : Physical.Label p w d),
    result V m b x (k y (headOf V h l i x)) = true ↔ reference V m b (a y h) l i x

theorem issued (h : History p u c) (l : List (Slot u c)) (i : Option ℕ)
    (x : Physical.Label p w n) (j : Fin u) (room : (h.entries j).length < c) :
    issue V (headOf V h l i x) j room =
      headOf V (h.record j (V.body (j,⟨_,room⟩),V.salt (j,⟨_,room⟩)) room)
        ((j,⟨_,room⟩)::l) i x := by
  have ct : (fun a => if a = j then (h.entries j).length + 1 else (h.entries a).length) =
      (fun a => ((h.record j (V.body (j,⟨_,room⟩),V.salt (j,⟨_,room⟩)) room).entries a).length) := by
    funext a
    by_cases e : a = j
    · subst a; simp
    · simp [e]
  simp only [issue,headOf,ct,deniedFor,denied]
  rfl

theorem submit_ok (a : Reply p → History p u c → Target p w u c) (k : Continue p w u c)
    (ih : Continues V m b k a)
    (h : History p u c) (l : List (Slot u c)) (i : Option ℕ)
    (x : Physical.Label p w n) (j : Fin u) (ct : Cipher p) :
    result V m b x (submit V (headOf V h l i x) k j ct) = true ↔
      reference V m b (.decap j ct.1 ct.2 fun z => a (false,decapBits z) h) l i x := by
  rw [submit,reference,Transport.realize]
  change (result V m b x (if denied V l j ct then _ else _) = true) ↔ _
  by_cases stop : denied V l j ct = true
  · rw [ite_eq_left stop,ite_eq_left ((denied_iff V l j ct).mp stop)]
    exact ih _ _ _ _ x
  rw [ite_eq_right stop,ite_eq_right (mt (denied_iff V l j ct).mpr stop)]
  cases n with
  | zero =>
    simp only [headOf,tags,Branch.Tree.lower,Control.Structural.test,result,evaluate]
    simp
  | succ n =>
    obtain ⟨e,y⟩ := x
    rcases e with ((z|a')|r)
    · simp [headOf,tags,compress,Branch.Tree.lower,Control.Structural.test,result,evaluate]
    · simp only [Branch.Tree.lower,Control.Structural.test]
      erw [Branch.Tree.lower.eq_def]
      dsimp only
      cases i with
      | some i =>
        cases i with
        | zero =>
          simp only [headOf,tags,compress,Control.Structural.test,
            result,evaluate,ite_true,Branch.request,Ports.replyCandidates]
          exact mark_iff V m _
        | succ i =>
          cases n with
          | zero =>
            simp [headOf,tags,compress,resume,Control.Structural.test,result,evaluate]
          | succ n =>
            obtain ⟨f,z⟩ := y
            rcases f with ((_|_)|r)
            · simp [headOf,tags,compress,resume,Control.Structural.test,result,evaluate]
            · simp [headOf,tags,compress,resume,Control.Structural.test,result,evaluate]
            · simp only [headOf,tags,compress,resume,Control.Structural.test,
                Option.some.injEq,Nat.succ_ne_zero,ite_false]
              exact ih (false,decapBits (some r)) h l (some i) z
      | none =>
        cases n with
        | zero =>
          simp [headOf,tags,compress,resume,Control.Structural.test,result,evaluate]
        | succ n =>
          obtain ⟨f,z⟩ := y
          rcases f with ((_|_)|r)
          · simp [headOf,tags,compress,resume,Control.Structural.test,result,evaluate]
          · simp [headOf,tags,compress,resume,Control.Structural.test,result,evaluate]
          · simp only [headOf,tags,compress,resume,Control.Structural.test,
              reduceCtorEq,ite_false]
            exact ih (false,decapBits (some r)) h l none z
    · simp [headOf,tags,compress,Branch.Tree.lower,Control.Structural.test,result,evaluate]

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
