import StructTape
import MatScheduleCost

/-! Bounds for running emitted tapes. Charges for a tagged XOR,
reversible limited-independence hash, scratch, control flags, the seed
bank, token parsing and the amplification window are included here.
The description machine is accounted for separately by Schedule. -/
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

open UniformCircuit
open Figure5LimitedEncoding (bits)

def tokens (w d q r : ℕ) := (3*w+6)*(operations d q r + 1)
def calls (w d q r l : ℕ) := (2*2^l-1) * pass (tokens w d q r)
def bootCost (p : Profile) (w d q r l : ℕ) :=
  tokens w d q r * (4 * slot p w (tokens w d q r)) +
    l + seedBits (calls w d q r l) (bits p)
def elapsed (p : Profile) (w d q r l : ℕ) :=
  bootCost p w d q r l + rate p q w +
    (calls w d q r l + 2*2^l)*unitCost p q w (calls w d q r l)
def space (p : Profile) (w d q r l : ℕ) :=
  bootCost p w d q r l + unitCost p q w (calls w d q r l)
def memory (p : Profile) (w d q r l : ℕ) :=
  bootCost p w d q r l + (2*q+2+2*(portWidth p+(w+1))+(portWidth p+1)) +
    Horner.scratch p (2*calls w d q r l)

theorem run_bound {r l} (a : Pieces p w) (h : Sized a d q r)
    (j : Fin (2^l)) (seed : Coins p (calls w d q r l)) :
    bootCost p w d q r l + rate p q w +
      physical w q (calls w d q r l) j.val (emit a d q) ≤ elapsed p w d q r l ∧
    memory p w d q r l ≤ space p w d q r l := by
  constructor
  · apply Nat.add_le_add_left
    refine (physical_bound q w (tokens w d q r) _ _ _ (emit_size a h) seed).trans ?_
    apply Nat.mul_le_mul_right
    have := j.isLt
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  · unfold memory space unitCost
    rw [add_assoc]
    have sq := (Horner.scratch_bound p (2*calls w d q r l)).trans
      (show QuantumLimitedBitCost.reversibleGates (Figure5LimitedEncoding.basis p)
         (2*calls w d q r l) ≤ queryWork (calls w d q r l) (bits p) from
         by have := hash_cost p (calls w d q r l); omega)
    exact Nat.add_le_add_left (Nat.add_le_add (physical_space p q w) sq) _

theorem tokens_poly {ws ds qs rs : ℕ → ℕ} (hw : Poly ws) (hd : Poly ds)
    (hq : Poly qs) (hr : Poly rs) :
    Poly (fun i => tokens (ws i) (ds i) (qs i) (rs i)) := by
  have s := hd.mul hr
  have z := ((hr.add s).add hr).add (hq.mul (((s.add hr).add s).add (Poly.const 1)))
  exact (((Poly.const 3).mul hw).add (Poly.const 6)).mul (z.add (Poly.const 1))

theorem polynomial (p : Profile) {ws ds qs rs ls : ℕ → ℕ}
    (hw : Poly ws) (hd : Poly ds) (hq : Poly qs) (hr : Poly rs)
    (hl : Poly (fun i => 2^ls i)) :
    Poly (fun i => elapsed p (ws i) (ds i) (qs i) (rs i) (ls i)) ∧
    Poly (fun i => space p (ws i) (ds i) (qs i) (rs i) (ls i)) := by
  have t := tokens_poly hw hd hq hr
  have a := (Poly.const 2).mul hl
  have c : Poly fun i => calls (ws i) (ds i) (qs i) (rs i) (ls i) :=
    (a.sub (g:=fun _ => 1)).mul (((Poly.const 10).mul t).add (Poly.const 7))
  have b : Poly ls := hl.of_le fun _ => Nat.lt_two_pow_self.le
  obtain ⟨hash,seed⟩ := finite_coins c (Poly.const (bits p))
  have cost := rate_poly p hq hw
  have slots : Poly (fun i => slot p (ws i) (tokens (ws i) (ds i) (qs i) (rs i))) :=
    (((Poly.const _).add ((Poly.const 3).mul (hw.add (Poly.const 1)))).add
      (Poly.const 5)).add (t.add (Poly.const 1))
  have tape := t.mul ((Poly.const 4).mul slots)
  have start := (tape.add b).add seed
  exact ⟨(start.add cost).add ((c.add a).mul (cost.add hash)),start.add (cost.add hash)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Routed
