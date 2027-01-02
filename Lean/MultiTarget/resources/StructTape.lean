import StructStage
import QAssembler
import QWordGateOp

/-! Assemble clocked operations directly into the finite token alphabet.
Only public data is available to the emitter. Every pass starts with the
same clock, so branching cannot move the physical probe boundaries. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

abbrev Ops (p : Profile) (w : ℕ) := List (Op p (w+1))

structure Pieces (p : Profile) (w : ℕ) where
  start : Ops p w
  step : Pass → ℕ → Ops p w
  read : Option ℕ → Ops p w
  out : Option ℕ → Fin (w+1)

def sweep (f : ℕ → Ops p w) : ℕ → Ops p w
  | 0 => []
  | r+1 => f 0 ++ sweep (fun i => f (i+1)) r

variable (a : Pieces p w)

def segment (d i : ℕ) : Segment p (w+1) where
  pre := sweep (a.step (.pre i)) d
  post := sweep (a.step (.post i)) d
  test := a.read (some i)
  signal := a.out (some i)

def listing (d q : ℕ) : Assembler.Listing p w where
  boot := a.start ++ sweep (a.step .boot) d
  probes := List.ofFn (fun i : Fin q => segment a d i.val)
  tail := a.read none
  signal := a.out none

def emit (d q : ℕ) := Assembler.emit (listing a d q)

theorem parsed (d q : ℕ) : parse w (emit a d q) = Assembler.script (listing a d q) :=
  Assembler.parse_emit _

theorem probe_count (d q : ℕ) : (parse w (emit a d q)).cells.length = q := by
  rw [parsed]; simp [Assembler.script, listing]

/-- A uniform upper bound on individual code blocks. -/
structure Sized (d q r : ℕ) : Prop where
  start : a.start.length ≤ r
  step : ∀ b i, i < d → (a.step b i).length ≤ r
  read : ∀ i, (a.read i).length ≤ r

theorem sweep_size (f : ℕ → Ops p w) (d r : ℕ) (h : ∀ i, i < d → (f i).length ≤ r) :
    (sweep f d).length ≤ d*r := by
  induction d generalizing f with
  | zero => simp [sweep]
  | succ d ih =>
    rw [sweep, List.length_append, Nat.succ_mul,Nat.add_comm (d*r)]
    exact Nat.add_le_add (h 0 (Nat.zero_lt_succ _))
      (ih _ (fun i e => h _ (Nat.succ_lt_succ e)))

def operations (d q r : ℕ) := r + d*r + r + q*(d*r + r + d*r + 1)

theorem size {r} (h : Sized a d q r) :
    Assembler.size (listing a d q) ≤ operations d q r := by
  have bound (i : ℕ) : (segment a d i).size+1 ≤ d*r+r+d*r+1 :=
    Nat.add_le_add_right (by
      exact Nat.add_le_add (Nat.add_le_add (sweep_size _ _ _ (h.step (.pre i))) (h.read _))
        (sweep_size _ _ _ (h.step (.post i)))) 1
  have each (xs : List (Fin q)) :
      (xs.map (fun i => (segment a d i.val).size+1)).sum ≤ xs.length*(d*r+r+d*r+1) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length*_)]
      exact Nat.add_le_add (bound _) ih
  simp only [Assembler.size, listing, List.length_append, operations, List.map_ofFn]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.start
    (sweep_size _ _ _ (h.step .boot))) (h.read none)) ?_
  simpa [List.map_ofFn, Function.comp_def] using each (List.ofFn id)

theorem emit_size {r} (h : Sized a d q r) :
    (emit a d q).length ≤ (3*w+6)*(operations d q r + 1) :=
  (Assembler.emit_le _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (size a h) _))

end
end Frodo.Security.SeedOnly.UniformGate.Routed
