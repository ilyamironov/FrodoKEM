import DirectEventMachine

/-! Read a small projection of the actual physical record. An observation
uses work wire zero regardless of the source work width. Selection and
reply fields have fixed widths for each fixed profile. -/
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

namespace Record
open QuantumSparseStorage.SlotGates

abbrev Parts (p : Profile) :=
  Unit ⊕ Unit ⊕ Unit ⊕ Fin (1 + addressWidth p) ⊕ Fin (8*p.secBytes)

def code : Tag p → Parts p → Bool
  | .bit b => Sum.elim (fun _ => false) (Sum.elim (fun _ => false)
      (Sum.elim (fun _ => b) (fun _ => false)))
  | .selection x => Sum.elim (fun _ => false) (Sum.elim (fun _ => true)
      (Sum.elim (fun _ => false) (Sum.elim (Physical.optional (Physical.address p) x)
        (fun _ => false))))
  | .reply x => Sum.elim (fun _ => true) (Sum.elim (fun _ => false)
      (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (bytes _ x))))

theorem code_inj : Function.Injective (code (p:=p)) := by
  intro a b h
  have u := congrFun h (.inl ())
  have v := congrFun h (.inr (.inl ()))
  cases a <;> cases b <;> simp only [code,Sum.elim_inl,Sum.elim_inr] at u v
  all_goals try contradiction
  · exact congrArg Tag.bit (congrFun h (.inr (.inr (.inl ()))))
  · apply congrArg Tag.selection
    apply (Physical.optional (Physical.address p)).injective
    exact funext fun i => congrFun h (.inr (.inr (.inr (.inl i))))
  · apply congrArg Tag.reply
    apply (bytes _).injective
    exact funext fun i => congrFun h (.inr (.inr (.inr (.inr i))))

def L {a : ℕ} (b : ℕ) (i : Fin a) : Fin (a+b) := finSumFinEquiv (.inl i)
def R (a : ℕ) {b : ℕ} (i : Fin b) : Fin (a+b) := finSumFinEquiv (.inr i)

theorem left {a b : ℕ} (x : Bits a) (y : Bits b) (i : Fin a) :
    concat (x,y) (L b i) = x i := by simp [L,concat]

theorem right {a b : ℕ} (x : Bits a) (y : Bits b) (i : Fin b) :
    concat (x,y) (R a i) = y i := by simp [R,concat]

def project (w : ℕ) : Parts p → Fin (Physical.entryWidth p w)
  | .inl _ => L _ (0 : Fin 1)
  | .inr (.inl _) => R 1 (L _ (L _ (0 : Fin 1)))
  | .inr (.inr (.inl _)) =>
    R 1 (L _ (R 1 (L _ (R (frameWidth p) (0 : Fin (w+1))))))
  | .inr (.inr (.inr (.inl i))) => R 1 (L _ (R 1 (R (frameWidth p + (w+1)) i)))
  | .inr (.inr (.inr (.inr i))) => R 1 (R _ i)

theorem project_ok (e : Physical.Entry p w) (i : Parts p) :
    Physical.entryCode p w e (project w i) = code (compress e) i := by
  rcases e with ((z|a)|r)
  · have h : Physical.entryCode p w (.inl (.inl z)) =
        concat ((fun _ : Fin 1 => false),concat
          (concat ((fun _ : Fin 1 => false),concat
            (concat (frameCode p (view p w z).1,z.2.2.2),fun _ : Fin (1+addressWidth p) => false)),
            fun _ : Fin (8*p.secBytes) => false)) := rfl
    rw [h]
    rcases i with _|(_|(_|(j|j))) <;>
      simp only [project,compress,code,Sum.elim_inl,Sum.elim_inr,left,right]
  · have h : Physical.entryCode p w (.inl (.inr a)) =
        concat ((fun _ : Fin 1 => false),concat
          (concat ((fun _ : Fin 1 => true),concat
            ((fun _ : Fin (frameWidth p+(w+1)) => false),Physical.optional (Physical.address p) a)),
            fun _ : Fin (8*p.secBytes) => false)) := rfl
    rw [h]
    rcases i with _|(_|(_|(j|j))) <;>
      simp only [project,compress,code,Sum.elim_inl,Sum.elim_inr,left,right]
  · have h : Physical.entryCode p w (.inr r) =
        concat ((fun _ : Fin 1 => true),concat
          ((fun _ : Fin (1+((frameWidth p+(w+1))+(1+addressWidth p))) => false),bytes _ r)) := rfl
    rw [h]
    rcases i with _|(_|(_|(j|j))) <;>
      simp only [project,compress,code,Sum.elim_inl,Sum.elim_inr,left,right]

theorem tag_read (x : Physical.Label p w n) (e : Physical.Entry p w) (i : Fin n) :
    (tags n x)[i.val]? = some (compress (Physical.history e n x i.val)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih x.2 i

def read (x : Physical.Entry p w) (a : Bits (n * Physical.entryWidth p w))
    (i : Fin n) (z : Parts p) : Bool :=
  code (compress x) z ^^ a (finProdFinEquiv (i,project w z))

theorem read_eq (x : Physical.Label p w n) (e : Physical.Entry p w) (i : Fin n) :
    read e (Physical.records e n x) i = code (compress (Physical.history e n x i.val)) := by
  funext z
  simp only [read,Physical.records,Equiv.symm_apply_apply,Physical.offset,QROM.wordXor]
  erw [project_ok e z,project_ok _ z]
  cases code (compress e) z <;> cases code (compress (Physical.history e n x i.val)) z <;> rfl

end Record

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
