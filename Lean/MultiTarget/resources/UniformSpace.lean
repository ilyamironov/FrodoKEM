import UniformClock

/-! Bounds for the generated instruction stream, including initialization,
randomness, the first-hit register, the program and reusable scratch.
There is no free scalar gate price or unbounded setup parameter. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind
open Frodo.KEM (Profile)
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
open Figure5LimitedEncoding (bits)

namespace Schedule
variable {u c v : ℕ → ℕ} (a : Schedule p u c v)

/-- Number of private queries allowed over the largest execution.
The sampled seed is retained across the adjoints. -/
def bound (n l : ℕ) := (2*(2^l)-1)*pass (a.uniform.time n)

def startup (n l : ℕ) :=
  a.frontend n + l + seedBits (a.bound n l) (bits p)

def elapsed (n t l j : ℕ) (z : Wire.PublicData p (u n) (c n)) :=
  a.startup n l + rate p t (v n) +
    physical (v n) t (a.bound n l) j (a.words n z)

def time (n t l : ℕ) :=
  a.startup n l + rate p t (v n) +
    (a.bound n l + 2*2^l)*unitCost p t (v n) (a.bound n l)

def memory (n l : ℕ) :=
  a.bank n + l + seedBits (a.bound n l) (bits p)

def allocated (n t l : ℕ) :=
  a.memory n l + (2*t+2+2*(portWidth p + (v n+1))+(portWidth p+1)) +
    Horner.scratch p (2*a.bound n l)

def space (n t l : ℕ) :=
  a.memory n l + unitCost p t (v n) (a.bound n l)

theorem limits (n t l : ℕ) (z : Wire.PublicData p (u n) (c n)) (j : Fin (2^l))
    (seed : Coins p (a.bound n l)) :
    a.elapsed n t l j z ≤ a.time n t l ∧ a.allocated n t l ≤ a.space n t l := by
  constructor
  · apply Nat.add_le_add_left
    refine (physical_bound t _ _ _ _ _ (a.uniform.length n z) seed).trans ?_
    apply Nat.mul_le_mul_right
    have h := j.isLt
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  · unfold allocated space unitCost
    rw [add_assoc]
    have sq := (Horner.scratch_bound p (2*a.bound n l)).trans
      (show QuantumLimitedBitCost.reversibleGates (Figure5LimitedEncoding.basis p)
         (2*a.bound n l) ≤ queryWork (a.bound n l) (bits p) from
         by have := hash_cost p (a.bound n l); omega)
    exact Nat.add_le_add_left (Nat.add_le_add (physical_space p t (v n)) sq) _

theorem preservation {t l : ℕ → ℕ} (hu : Poly u) (hc : Poly c)
    (ht : Poly t) (hl : Poly (fun n => 2^l n)) :
    Poly (fun n => a.time n (t n) (l n)) ∧ Poly (fun n => a.space n (t n) (l n)) := by
  have nbits : Poly l := hl.of_le fun _ => Nat.lt_two_pow_self.le
  have sweeps := (Poly.const 2).mul hl
  have q : Poly (fun n => a.bound n (l n)) :=
    (sweeps.sub (g:=fun _ => 1)).mul a.pass_poly
  obtain ⟨hash,seed⟩ := finite_coins q (Poly.const (bits p))
  have unit := rate_poly p ht a.width_poly
  have prep := (((a.frontend_poly hu hc).add nbits).add seed).add unit
  have space := ((a.bank_poly hu hc).add nbits).add seed
  exact ⟨prep.add ((q.add sweeps).mul (unit.add hash)),space.add (unit.add hash)⟩

theorem both {t : ℕ → ℕ} (hu : Poly u) (hc : Poly c) (ht : Poly t) :
    (Poly (fun n => a.time n (t n) 0) ∧ Poly (fun n => a.space n (t n) 0)) ∧
    (Poly (fun n => a.time n (t n) (logWindow (t n))) ∧
     Poly (fun n => a.space n (t n) (logWindow (t n)))) :=
  ⟨a.preservation (l:=fun _ => 0) hu hc ht (Poly.const 1),
   a.preservation (l:=fun n => logWindow (t n)) hu hc ht (window_poly ht)⟩

end Schedule
end
end Frodo.Security.SeedOnly.UniformGate
