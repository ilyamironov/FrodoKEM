import RoutePlace
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! The low interval holds the operand copies and the shared clean work
bits. The compact register is translated by a single constant offset.
Its header and both address buses remain where they were. -/
open Physical.Suffix (low high)
variable {p : Profile} {w n k : ℕ}

def inputAt (k w : ℕ) (b : Fin n) : Fin (n+k+w+1) := Fin.castAdd (w+1) (Fin.castAdd k b)
def boardAt (n k : ℕ) (b : Fin (w+1)) : Fin (n+k+w+1) := Fin.natAdd (n+k) b
def workAt (n w : ℕ) {s : ℕ} (fit : s ≤ k) (b : Fin s) : Fin (n+k+w+1) :=
  Fin.castAdd (w+1) (Fin.natAdd n (Fin.castLE fit b))

def extend (k : ℕ) (d : Bits n) (x : AddressWire.Space p (w+1)) :
    AddressWire.Space p (n+k+w+1) :=
  (x.1,x.2.1,(@concat (n+k) (w+1)) ((@concat n k) (d,fun _ : Fin k => false),x.2.2))

@[simp] theorem read_input (k : ℕ) (d : Bits n) (x : AddressWire.Space p (w+1)) (b : Fin n) :
    (extend k d x).2.2 (inputAt k w b) = d b := by
  simp only [extend,inputAt,low]

@[simp] theorem read_board (k : ℕ) (d : Bits n) (x : AddressWire.Space p (w+1)) (b : Fin (w+1)) :
    (extend k d x).2.2 (boardAt n k b) = x.2.2 b := by simp only [extend,boardAt,high]

@[simp] theorem read_work (k : ℕ) (d : Bits n) (x : AddressWire.Space p (w+1))
    {s : ℕ} (fit : s ≤ k) (b : Fin s) :
    (extend k d x).2.2 (workAt n w fit b) = false := by simp only [extend,workAt,low,high]

theorem extend_inj (k : ℕ) (d : Bits n) :
    Function.Injective (extend (p:=p) (w:=w) k d) := by
  intro x y h
  have a := congrArg Prod.fst h
  have b := congrArg (fun t => t.2.1) h
  refine Prod.ext a (Prod.ext b ?_)
  funext b
  exact (read_board k d x b).symm.trans ((congrArg (fun t => t.2.2 (boardAt n k b)) h).trans
    (read_board k d y b))

theorem distinct (k : ℕ) (i : Fin n) (j : Fin (w+1)) : inputAt k w i ≠ boardAt n k j := by
  intro eq
  have e : i.val = n+k+j.val := congrArg Fin.val eq
  omega

theorem separate {s : ℕ} (fit : s ≤ k) (i : Fin n) (j : Fin s) :
    inputAt k w i ≠ workAt n w fit j := by
  intro eq
  have e : i.val = n+j.val := congrArg Fin.val eq
  omega

theorem clear_board {s : ℕ} (fit : s ≤ k) (i : Fin (w+1)) (j : Fin s) :
    boardAt n k i ≠ workAt n w fit j := by
  intro eq
  have e : n+k+i.val = n+j.val := congrArg Fin.val eq
  omega

theorem work_inj {s : ℕ} (fit : s ≤ k) : Function.Injective (workAt n w fit) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (show n+i.val = n+j.val from congrArg Fin.val h))

def flipBoard (x : AddressWire.Space p (w+1)) (t : Fin (w+1)) (b : Bool) :
    AddressWire.Space p (w+1) := (x.1,x.2.1,put x.2.2 t b)

theorem write_input (k : ℕ) (d : Bits n) (x : AddressWire.Space p (w+1)) (t : Fin n) (b : Bool) :
    put (extend k d x).2.2 (inputAt k w t) b = (extend k (put d t b) x).2.2 := by
  funext i
  refine Fin.addCases (m:=n+k) (n:=w+1) ?_ ?_ i
  · intro j
    refine Fin.addCases (m:=n) (n:=k) ?_ ?_ j
    · intro r
      change put _ _ _ (inputAt k w r) = (extend _ _ _).2.2 (inputAt k w r)
      by_cases e : r = t
      · subst r; rw [put_here,read_input,read_input,put_here]
      · have ne : inputAt k w r ≠ inputAt k w t := fun he => by
          have h := congrArg Fin.val he
          exact e (Fin.ext h)
        rw [other _ _ ne,read_input,read_input,other _ _ e]
    · intro r
      change put _ _ _ (workAt n w (le_refl k) r) = (extend _ _ _).2.2 (workAt n w (le_refl k) r)
      rw [other _ _ (separate le_rfl t r).symm,read_work,read_work]
  · intro r
    change put _ _ _ (boardAt n k r) = (extend _ _ _).2.2 (boardAt n k r)
    rw [other _ _ (distinct k t r).symm,read_board,read_board]

theorem write_board (k : ℕ) (d : Bits n) (x : AddressWire.Space p (w+1)) (t : Fin (w+1)) (b : Bool) :
    put (extend k d x).2.2 (boardAt n k t) b = (extend k d (flipBoard x t b)).2.2 := by
  funext i
  refine Fin.addCases (m:=n+k) (n:=w+1) ?_ ?_ i
  · intro j
    have ne : Fin.castAdd (w+1) j ≠ boardAt n k t := by
      intro eq
      have e : j.val = n+k+t.val := congrArg Fin.val eq
      omega
    rw [other _ _ ne]; simp only [extend,low]
  · intro r
    change put _ _ _ (boardAt n k r) = (extend _ _ _).2.2 (boardAt n k r)
    by_cases e : r = t
    · subst r; rw [put_here,read_board,read_board]; exact (put_here x.2.2 t b).symm
    · have ne : boardAt n k r ≠ boardAt n k t := fun he =>
        e (Fin.ext (Nat.add_left_cancel (show n+k+r.val = n+k+t.val from congrArg Fin.val he)))
      rw [other _ _ ne,read_board,read_board]; exact (other x.2.2 b e).symm

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
