import DispatchAdaptive
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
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
open Control.Structural (Pass Inst tick)

open QuantumChallengeCell
section
variable {I Y : Type} [Fintype I] [Fintype Y]
attribute [local instance 2000] Classical.typeDecidableEq

inductive Result (I Y : Type) [Fintype I] where
  | nop
  | work (U : Unitary I)
  | save (r : ℕ) (f : I → Y)

def seek (d : ℕ) : {n : ℕ} → Inst I Y n → Control.Space I Y n → Result I Y
  | _, .nop, _ => .nop
  | _, .work U, _ => .work U
  | _, .save f, _ => .save d f
  | _, .fork a, x => seek (d+1) (a x.1) x.2

def Result.shift : Result I Y → Result I Y
  | .save d f => .save (d+1) f
  | v => v

theorem shift_seek (d : ℕ) (g : Inst I Y n) (x : Control.Space I Y n) :
    seek (d+1) g x = (seek d g x).shift := by
  induction g generalizing d with
  | nop | work | save => simp only [seek,Result.shift]
  | fork a ih => exact ih x.1 (d+1) x.2

def saveAt (z : Y) (f : I → Y) : ℕ → (n : ℕ) → Unitary (Control.Space I Y n)
  | _, 0 => LinearIsometryEquiv.refl ℂ _
  | 0, n+1 => Control.record z f n
  | r+1, n+1 => act (B := Control.Space I Y n) (fun _ : Y => saveAt z f r n)

def Result.eval (z : Y) (n : ℕ) : Result I Y → Unitary (Control.Space I Y n)
  | .nop => LinearIsometryEquiv.refl ℂ _
  | .work U => Control.liftGate Y U n
  | .save r f => saveAt z f r n

theorem eval_shift (z : Y) (n : ℕ) (v : Result I Y) :
    v.shift.eval z (n+1) = act (B := Control.Space I Y n) (fun _ : Y => v.eval z n) := by
  cases v with
  | work | save => rfl
  | nop => ext x ⟨a,b⟩; rfl

theorem eval_seek (z : Y) (g : Inst I Y n) (x : Control.Space I Y n) :
    (seek 0 g x).eval z n = Control.Structural.select z g x := by
  induction g with
  | save => rfl
  | nop | work => simp only [seek,Result.eval,Control.Structural.select]
  | fork a ih => erw [seek,shift_seek 0 (a x.1) x.2,eval_shift,ih x.1 x.2,Control.Structural.select]
end

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (V : View p u c) (T : Table p) (g : G₁ p) (b : Field p)
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower

abbrev Value (p : Profile) (w : ℕ) [LinearOrder (Derive p)] :=
  Result (Physical.Base p w) (Physical.Entry p w)

def Code.meaning (d : ℕ) : Code p w u → Value p w
  | .gate l => .work (Branch.large _ (Ports.work (localGate l)))
  | .expand => .work (Branch.large _ (Ports.work ((shared p w).run T)))
  | .launch => .work (Branch.large _ (Ports.work (lane p w).prepare))
  | .digest => .work (Branch.large _ (Ports.work (fixedQuery (QuantumMeasuredParallel.g1 (0 : Fin 1)) g)))
  | .lanePre => .work (Branch.large _ (Transport.fused V (QuantumMeasuredParallel.g2 (0 : Fin 1))
      (QuantumMeasuredParallel.finalHash (0 : Fin 1))).prepare)
  | .lanePost => .work (Branch.large _ (Transport.fused V (QuantumMeasuredParallel.g2 (0 : Fin 1))
      (QuantumMeasuredParallel.finalHash (0 : Fin 1))).reference)
  | .observe i => .save d (fun x => .inl (.inl (Source.blank p w (x.2.1.2.2.2 i))))
  | .select j ct => .save d (fun x => .inl (.inr (Transport.select V j ct.1 ct.2 x.2)))
  | .requestPre => .work (LinearIsometryEquiv.refl ℂ _)
  | .response j ct x => .work (Branch.switch _ b (SeedOnly.response V.tables V.pk j ct.1 ct.2 x))
  | .saveReply => .save d (fun x => .inr x.1)
  | .restore r => .work (Branch.switch _ r b)

def meaning : Output p w u → Value p w
  | none => .nop
  | some (v,d) => v.meaning V T g b d

def reference (a : Target p w u c) (l : List (Slot u c)) (A : Pass) (i d : ℕ)
    (x : Physical.Label p w n) : Value p w :=
  seek d (tick ((Transport.realize V a l).lower b) n A i) x

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
