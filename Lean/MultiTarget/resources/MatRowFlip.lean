import MatRowWires
import QAssembler
import MonitorAssembly

/-! Lower the copier to existing tokens. The proof follows the reader
and the resulting local gates on arbitrary amplitudes. Neither port is
used by the boot block. -/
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
variable {w : ℕ}

def program (p : Profile) := tokens (literal (p:=p) .flip) (literal .incA)

def ops (p : Profile) (i : Fin (w+1)) : List Bool → List (Op p (w+1))
  | [] => []
  | false :: bs => ops p (i+1) bs
  | true :: bs => .localGate (.x i) :: ops p (i+1) bs

private def reader (i : Fin (w+1)) (xs : List (Op p (w+1))) : Reader p w :=
  {i := i, boot := xs}

private theorem read_tokens (bs : List Bool) (i : Fin (w+1)) (xs : List (Op p (w+1))) :
    ((program p bs).foldl Reader.step (reader i xs)).boot.reverse =
      xs.reverse ++ ops p i bs := by
  induction bs generalizing i xs with
  | nil => simp [program,tokens,reader,ops]
  | cons b bs ih =>
    cases b
    · exact ih (i+1) xs
    · change ((program p bs).foldl Reader.step (reader (i+1) (.localGate (.x i) :: xs))).boot.reverse = _
      rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append,ops]

theorem parse_program (w : ℕ) (bs : List Bool) :
    (parse w (program p bs)).boot = block (ops p (0 : Fin (w+1)) bs) :=
  congrArg block ((read_tokens bs (0 : Fin (w+1)) []).trans (List.nil_append _))

variable (h : PrivateCoins.Tape p) (T : Table p)

theorem block_apply (bs : List Bool) (i : Fin (w+1))
    (ψ : State (Register p (w+1))) (r : Header p) (x : Fin (w+1) → Bool) :
    Assembly.gate h T (block (ops p i bs)) ψ (r,x) = ψ (r,put i bs x) := by
  induction bs generalizing i ψ with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · exact ih (i+1) ψ
    · change Assembly.gate h T (block (ops p (i+1) bs))
        ((Local.x (H:=Header p) i).run ψ) (r,x) = _
      rw [ih]
      rfl

theorem boot_apply (bs : List Bool) (ψ : State (Register p (w+1)))
    (r : Header p) (x : Fin (w+1) → Bool) :
    Assembly.gate h T (parse w (program p bs)).boot ψ (r,x) = ψ (r,put 0 bs x) := by
  rw [parse_program,block_apply]

theorem boot_undo (bs : List Bool) (fit : bs.length ≤ w) (ψ : State (Register p (w+1))) :
    let U := Assembly.gate h T (parse w (program p bs)).boot
    U (U ψ) = ψ := by
  intro U
  ext y
  obtain ⟨r,x⟩ := y
  unfold U
  rw [boot_apply,boot_apply,put_twice _ _ _ (by simpa using fit)]

end Printer
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
