import RouteReadGood
import RouteRead
import RouteExact

/-! Construct exact finite local realizations for each kind of quantum
operation in the adaptive source. A frozen private tape is allowed here.
The sparse physical query itself is independent of the tape entries. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity PrivateCoins Assembly
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w u c : ℕ}

open QuantumChallengeCell QuantumDecapInstrument.Sequence
open StructPort.Measured

theorem Exact.fixed {D Y Z : Type} [Fintype Z] (p : Profile) (P : Port D Y Z) (f : D → Y) :
    Exact p (fixedQuery P f) := by
  unfold fixedQuery
  exact Exact.perm p _

theorem Exact.expansion (w : ℕ) (T : Table p) : Exact p ((Source.shared p w).run T) := by
  let h : Tape p := fun _ => Vector.replicate _ 0
  let xs : List (Op p (Source.Translate.width p w)) := [.shared]
  exact (Exact.tape h T xs).restrict (Source.Translate.reorder p w).toEmbedding
    (Source.Translate.shared_register T)

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem Exact.work {Z : Type} [Fintype Z] {U : Unitary Z} (ok : Exact p U) :
    Exact p (Ports.work (X:=Derive p) (R:=Seed p) U) := by
  let e := (Equiv.prodComm Z (DB (Derive p) (Seed p))).toEmbedding
  have larger := Exact.act (p:=p) (fun _ : DB (Derive p) (Seed p) => U) (fun _ => ok)
  refine larger.restrict e ?_
  rintro s t eq ⟨z,d⟩
  rw [Ports.work_apply]
  change U (WithLp.toLp 2 fun i => t (d,i)) z = U (WithLp.toLp 2 fun i => s (i,d)) z
  exact congrArg (fun v : State Z => U v z) (by ext i; exact eq (i,d))

theorem Exact.g₂ (w : ℕ) (T : Table p) (pre : Derive p → Field p) :
    Exact p (Frame.gRead (seedPort pre (StructPort.Measured.g₂ p w))) := by
  let h : Tape p := fun a => match a with
    | .inr (.inl x) => pre x
    | _ => Vector.replicate _ 0
  obtain ⟨n,E,xs,eq⟩ := StructPort.Measured.finite p w
  exact (Exact.tape h T xs).restrict E (eq h T)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
