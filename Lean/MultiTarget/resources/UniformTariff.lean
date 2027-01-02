import UniformTape
import UniformLocalCost
import UniformPrivate
import UniformFlagPhase

/-! Elementary gate counts obtained by following the same reader as
the public test. The only externally supplied operation is a tagged
expansion query at its dedicated port. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind QuantumLimitedBitCost
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (basis bits)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 7500
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}

def rate (p : Profile) (t w : ℕ) := localRate (portWidth p) + flagRate t (portWidth p+w+1)

theorem rate_poly (p : Profile) {t w : ℕ → ℕ} (ht : Poly t) (hw : Poly w) :
    Poly (fun n => rate p (t n) (w n)) :=
  (Poly.const _).add (flagRate_poly ht (((Poly.const _).add hw).add (Poly.const 1)))

/-- One-hot flag, header and work bits, initial reflection ladder, and
the scratch for the two types of header operation. Horner evaluation
has separate scratch and the coefficient bank is retained externally. -/
theorem physical_space (p : Profile) (t w : ℕ) :
    2*t+2+2*(portWidth p+(w+1))+(portWidth p+1) ≤ rate p t w := by
  simp only [rate,localRate,flagRate]
  omega

def Op.physical (q : ℕ) : Op p w → ℕ
  | .localGate g => g.gates (portWidth p)
  | .tap .. | .drive .. => 1
  | .shared => 1
  | .privateHash => 2 * reversibleGates (basis p) (2*q) + p.secBytes*8

def blockPhysical (q : ℕ) (ops : List (Op p w)) :=
  (ops.map (Op.physical q)).sum + 1

def Segment.physical (q : ℕ) (s : Segment p w) :=
  blockPhysical q s.pre + 2*blockPhysical q s.test + blockPhysical q s.post

def Reader.physical (q : ℕ) (s : Reader p w) :=
  blockPhysical q s.boot +
    2*((s.probes.map (Segment.physical q)).sum + blockPhysical q s.tail) +
    (2*s.probes.length+1)*writeCode.length + (phaseSequence true).length + 2

/-- Read the source stream once. Execute each pass or its adjoint on
the same wires. A single iteration adds two reflections. The size
of the allocated flag bank affects storage but each write uses three gates. -/
def physical (w _t q j : ℕ) (xs : List (Token p)) :=
  let s := xs.foldl Reader.step ({} : Reader p w)
  let y := binary p (w+1) (initial p (w+1))
  (2*j+1) * s.physical q + j * ((phaseSequence false).length + reflectionCost _ y)

private theorem one (p : Profile) (t w q : ℕ) :
    1 ≤ rate p t w + queryWork q (bits p) := by
  unfold rate localRate; omega

theorem Op.physical_le (t q : ℕ) (g : Op p (w+1)) :
    let k := rate p t w + queryWork q (bits p)
    g.physical q ≤ g.lower.weighted k 1 k := by
  intro k
  cases g with
  | localGate g =>
    change g.gates _ ≤ k
    exact (g.price _).1.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  | shared => exact le_rfl
  | tap | drive => exact one p t w q
  | privateHash => exact (hash_cost p q).trans (Nat.le_add_left _ _)

private theorem direct (t q : ℕ) (gs : List (Op p (w+1))) :
    let k := rate p t w + queryWork q (bits p)
    blockPhysical q gs ≤ (block gs).weighted k 1 k := by
  intro k
  induction gs with
  | nil => exact one p t w q
  | cons g gs ih =>
    rw [block,Program.weighted]
    simp only [blockPhysical,List.map_cons,List.sum_cons,add_assoc] at ih ⊢
    exact Nat.add_le_add (g.physical_le t q) ih

theorem blockPhysical_le (t q : ℕ) (gs : List (Op p (w+1))) :
    let k := rate p t w + queryWork q (bits p)
    blockPhysical q gs ≤ (block gs.reverse).weighted k 1 k := by
  simpa only [blockPhysical,List.map_reverse,List.sum_reverse] using direct t q gs.reverse

theorem Segment.physical_le (t q : ℕ) (s : Segment p (w+1)) :
    let k := rate p t w + queryWork q (bits p)
    s.physical q ≤ s.emit.cost k 1 k := by
  intro k
  exact Nat.add_le_add (Nat.add_le_add (blockPhysical_le t q s.pre)
    (Nat.mul_le_mul_left _ (blockPhysical_le t q s.test))) (blockPhysical_le t q s.post)


private theorem visits (t q : ℕ) (xs : List (Segment p (w+1))) :
    let k := rate p t w + queryWork q (bits p)
    (xs.map (Segment.physical q)).sum ≤
      ((xs.reverse.map Segment.emit).map (Assembly.Cell.cost k 1 k)).sum := by
  intro k
  simp only [List.map_reverse,List.sum_reverse]
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (x.physical_le t q) ih

private theorem extras (p : Profile) (t w q n : ℕ) :
    let k := rate p t w + queryWork q (bits p)
    (2*n+1)*writeCode.length + (phaseSequence true).length + 2 ≤ (2*n+4)*k := by
  intro k
  have h := elementary t (binary p (w+1) (initial p _)) true
  have flag : flagRate t (portWidth p+(w+1)) ≤ k :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have a := Nat.mul_le_mul_left (2*n+1) (h.2.2.1.trans flag)
  have b := h.2.1.trans flag
  have c : 1 ≤ k := one p t w q
  have d : (2*n+4)*k = (2*n+1)*k + 3*k := by ring
  omega

theorem Reader.physical_le (t q : ℕ) (s : Reader p w) :
    let k := rate p t w + queryWork q (bits p)
    s.physical q ≤ (s.script.compile t).program.weighted k 1 k := by
  intro k
  rw [Assembly.Script.compile_cost]
  have a := Nat.add_le_add (blockPhysical_le t q s.boot)
    (Nat.mul_le_mul_left 2 (Nat.add_le_add (visits t q s.probes) (blockPhysical_le t q s.tail)))
  have b : s.script.cells.length = s.probes.length := by
    simp only [script,List.length_map,List.length_reverse]
  rw [b]
  unfold physical
  rw [add_assoc _ _ 2, add_assoc _ _ ((phaseSequence true).length + 2),
      ← add_assoc _ (phaseSequence true).length 2]
  exact Nat.add_le_add a (extras p t w q s.probes.length)

theorem physical_le (w t q j : ℕ) (xs : List (Token p)) (seed : Coins p q) :
    physical w t q j xs ≤ ((((parse w xs).compile t).atTape (eval seed)).execute j).charge
      1 (rate p t w + queryWork q (bits p)) := by
  let s := xs.foldl Reader.step ({} : Reader p w)
  let k := rate p t w + queryWork q (bits p)
  let y := binary p (w+1) (initial p (w+1))
  have h := elementary t y false
  have flag : flagRate t (portWidth p+(w+1)) ≤ k :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  rw [Shared.Monitor.execute,Shared.Circuit.amplify_cost]
  change (2*j+1) * s.physical q + j * ((phaseSequence false).length + reflectionCost _ y)
    ≤ (2*j+1) * (((s.script.compile t).program).lower (eval seed)).charge 1 k + 2*j*k
  rw [Program.weighted_lower, Nat.mul_comm 2 j, Nat.mul_assoc j 2 k, two_mul k]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (s.physical_le t q))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (h.2.1.trans flag) (h.1.trans flag)))

end
end Frodo.Security.SeedOnly.UniformGate
