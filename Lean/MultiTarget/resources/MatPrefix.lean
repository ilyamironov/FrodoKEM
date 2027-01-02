import MatFetchAll
import MatHeaderExtension

/-! The same bootstrap leaves the trailing answer and comparison
scratch untouched. This statement uses the register size of the parser. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}
open PrivateCoins Assembly RewindAmplify
open GHS25.Selector QROM
namespace Fetch
variable {a : ℕ} {h : Tape p} {T : Table p}
open Physical.Suffix

def pad (v : Bits a) (n : ℕ) : Register p n :=
  ((initial p n).1, fun i => if hi : i.val < a then v ⟨i.val,hi⟩ else false)

theorem pad_right (d : Bits a) (n k : ℕ) (ha : a ≤ n) :
    append (fun _ : Fin k => false) (pad (p:=p) d n) = pad d (n+k) := by
  refine Prod.ext rfl ?_
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j; simp [append,low,pad]
  · intro j
    have hi : ¬ n + j.val < a := by omega
    simp [append,high,pad,hi]

theorem view_pad (p : Profile) (w : ℕ) (d : Bits a) :
    view p a w (d,initial p (w+1)) = pad d (a+w+1) := by
  refine Prod.ext rfl ?_
  change concat (d,fun _ : Fin (w+1) => false) = _
  funext i
  refine Fin.addCases (m:=a) (n:=w+1) ?_ ?_ i
  · intro j; rw [low]; simp [pad]
  · intro j; rw [high]; simp [pad]

variable (e : Fin a ≃ Location p)

def resize (n b : ℕ) (hn : n = a+b+1) : List (Op p n) :=
  hn.symm ▸ boot e b

theorem resize_ok (h : Tape p) (T : Table p) (n b : ℕ) (hn : n = a+b+1) :
    prepared (Assembly.gate h T (block (resize e n b hn))) (initial p n) =
      Loader.vector (pad (saved e h T) n) := by
  subst n
  exact (boot_ok e h T b).trans (congrArg Loader.vector (view_pad p b _))

abbrev space (n : ℕ) := n+1+(n+3)

def beginOps (w : ℕ) : List (Op p (space (a+w+1))) :=
  resize e _ (w+1+(a+w+1+3)) (by unfold space; omega)

theorem begin_ok (h : Tape p) (T : Table p) (w : ℕ) :
    prepared (Assembly.gate h T (block (beginOps e w))) (initial p (space (a+w+1))) =
      Loader.vector (Detect.extend (view p a w (saved e h T,initial p (w+1)))) := by
  rw [beginOps,resize_ok,view_pad,Detect.extend,
    pad_right (p:=p) (saved e h T) (a+w+1) 1 (by omega)]
  exact congrArg Loader.vector (pad_right (p:=p) (saved e h T) (a+w+1+1) (a+w+1+3) (by omega)).symm
end Fetch
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
