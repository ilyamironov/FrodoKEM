import MatSchedule
import MatRowFlip
import MatRowIndex

/-! A uniform schedule for loading any fixed contiguous part of the
registered matrix bank. The numbers of users and challenges and the
slice bounds are fixed for this finite control. The unary input length,
all keys and all oracle answers may vary. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
namespace Printer
open Assembler (literal)
variable {u c w : ℕ}

def script (p : Profile) (u c off len : ℕ) :=
  copy (literal (p:=p) .flip) (literal .incA) (inputSize p u c + off) len

def copier (p : Profile) (u c w off len : ℕ) :
    Schedule p (fun _ => u) (fun _ => c) (fun _ => w) where
  readCache := true
  words _ z := stream (script p u c off len) (serial true z)
  uniform := generate (script p u c off len) _
  widthGen := Physical.Printer.fixed (List.replicate w true) _
  boundGen := clock ((script p u c off len).length+2)

theorem copier_time (p : Profile) (u c w off len n : ℕ) :
    (copier p u c w off len).uniform.time n = inputSize p u c + off + 2*len + 2 + n := by
  change (script p u c off len).length+2+n = _
  rw [script,copy_length]

def cacheBits (A : Oracle p) (z : Wire.PublicData p u c) :=
  encodeCache p u (registered A z.keys)

variable (A : Oracle p) (z : Wire.PublicData p u c)
    (off len : ℕ) (range : off + len ≤ u*(p.n*(p.n*p.d)))

theorem copier_build (n w : ℕ) :
    (copier p u c w off len).build n A z =
      parse w (program p (List.ofFn (slice (cacheBits A z) off len range))) := by
  rw [Schedule.build_eq]
  have h := copy_stream (literal (p:=p) .flip) (literal .incA) (publicInput z)
    (cacheBits A z) off len range
  rw [publicInput_exact] at h
  exact congrArg (parse w) h

variable (h : PrivateCoins.Tape p) (T : Table p)
    (ψ : State (Register p (w+1))) (r : Header p) (x : Fin (w+1) → Bool)

include range in
theorem copier_apply (n : ℕ) (fit : len ≤ w) :
    Assembly.gate h T ((copier p u c w off len).build n A z).boot ψ (r,x) =
      ψ (r,fun j => x j ^^
        (if hj : j.val < len then cacheBits A z ⟨off + j.val,by omega⟩ else false)) := by
  rw [copier_build A z off len range, boot_apply]
  apply congrArg (fun y => ψ (r,y))
  funext j
  rw [put_ofFn _ _ fit]
  rfl

include range in
theorem copier_undo (n : ℕ) (fit : len ≤ w) :
    let U := Assembly.gate h T ((copier p u c w off len).build n A z).boot
    U (U ψ) = ψ := by
  rw [copier_build A z off len range]
  exact boot_undo h T _ (by simpa using fit) ψ

theorem copy_bit (n : ℕ) (i : Fin (u*(p.n*(p.n*p.d)))) (v : State (Register p (1+1)))
    (y : Fin (1+1) → Bool) :
    Assembly.gate h T ((copier p u c 1 i.val 1).build n A z).boot v (r,y) =
      v (r,Function.update y 0 (y 0 ^^ cacheBits A z i)) := by
  rw [copier_apply A z i.val 1 i.isLt h T v r y n le_rfl]
  apply congrArg (fun a => v (r,a))
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · simp [Subsingleton.elim k (0 : Fin 1)]

theorem copy_coefficient_bit (n : ℕ) (i : Fin u) (j k : Fin p.n) (l : Fin p.d)
    (v : State (Register p (1+1))) (y : Fin (1+1) → Bool) :
    Assembly.gate h T ((copier p u c 1 (position p i j k l).val 1).build n A z).boot v (r,y) =
      v (r,Function.update y 0
        (y 0 ^^ (BitVec.ofFin (A (z.keys i).seedA j k)).getLsbD l.val)) := by
  rw [copy_bit,cacheBits,encodeCache_at]
  rfl

theorem copy_all (n : ℕ) (fit : u*(p.n*(p.n*p.d)) ≤ w) :
    Assembly.gate h T ((copier p u c w 0 (u*(p.n*(p.n*p.d)))).build n A z).boot ψ (r,x) =
      ψ (r,fun j => x j ^^
        (if hj : j.val < u*(p.n*(p.n*p.d)) then cacheBits A z ⟨j.val,hj⟩ else false)) := by
  rw [copier_apply A z 0 _ (by simp) h T ψ r x n fit]
  simp

end Printer
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
