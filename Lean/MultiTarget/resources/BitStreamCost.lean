import BitStream

/-! Resource bounds for binary schedules. All serial machine transitions,
including non-writing steps, are charged. The record scanner is priced
in the same scan model as the underlying slot reader. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Streamed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit BitBudget
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Figure5LimitedEncoding (bits)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}

namespace Target
open Demand.Binary
variable (a : Target p u c v)

def rowCalls (n : ℕ) := if a.readCache then u n*p.n else 0

def inputLen (n : ℕ) :=
  inputSize p (u n) (c n) + (if a.readCache then u n*(p.n*(p.n*p.d)) else 0)

def portBits := if a.readCache then addressBits p else 0

theorem row_cost (n : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) :
    (if a.readCache then (Port.fill A z.keys).gates else 0) = a.rowCalls n * rowPrice p := by
  cases h : a.readCache <;> simp [rowCalls, h, (Port.fill_cost A z.keys).1]

theorem rowCalls_poly (hu : Poly u) : Poly a.rowCalls :=
  (hu.mul (Poly.const p.n)).of_le fun n => by unfold rowCalls; split <;> omega

theorem inputLen_poly (hu : Poly u) (hc : Poly c) : Poly a.inputLen :=
  (inputSize_poly p hu hc).add ((hu.mul (Poly.const (p.n*(p.n*p.d)))).of_le
    (fun n => show (if a.readCache then u n*(p.n*(p.n*p.d)) else 0) ≤ _ from
      by split <;> omega))

def printTime (n : ℕ) :=
  14 * a.output.time n + a.widthGen.time n + a.clockGen.time n

def printSpace (n : ℕ) :=
  a.output.space n (a.inputLen n) + a.widthGen.space n 0 + a.clockGen.space n 0

def frontend (n : ℕ) :=
  a.printTime n +
    a.inputLen n + u n*c n + drawBits p (u n) (c n) +
    a.clock n * (4*slot p (v n) (a.clock n)) + (bits p)^3 + 1 +
    a.rowCalls n * rowPrice p

def bank (n : ℕ) :=
  a.printSpace n +
    a.clock n * slot p (v n) (a.clock n) +
    a.inputLen n + drawBits p (u n) (c n) + (bits p)^3 + 1 + a.portBits

def spent (n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) :=
  a.output.time n + a.widthGen.time n + a.clockGen.time n +
    a.inputLen n + u n*c n + drawBits p (u n) (c n) +
    ((a.loaded n A z).getD (parse (p:=p) (v n) [],0)).2 + (bits p)^3 + 1 +
    (if a.readCache then (Port.fill A z.keys).gates else 0)

theorem parse_charge (n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) :
    let ts := a.words n (a.packet n A z)
    ts.length * price p (v n) (a.clock n) ≤
      a.clock n * (4*slot p (v n) (a.clock n)) + 13*a.output.time n := by
  intro ts
  have out := a.output.length n (a.packet n A z)
  rw [encoded_size] at out
  have hs : 12 * stride p + 23*23 ≤ stride p * 13 := by
    unfold stride portWidth
    rw [BitContract.row_length]
    omega
  unfold price
  rw [add_assoc,Nat.mul_add]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ (a.fit n _)) ?_
  apply (Nat.mul_le_mul_left ts.length hs).trans
  rw [← Nat.mul_assoc, Nat.mul_comm 13]
  exact Nat.mul_le_mul_right 13 out

theorem spent_le (n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) :
    a.spent n A z ≤ a.frontend n := by
  rw [spent, (a.generated n A z).1, a.row_cost]
  simp only [Option.getD_some,frontend,printTime]
  have := a.parse_charge n A z
  omega

theorem generator_live (n : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) (k : ℕ)
    (hk : k ≤ a.output.time n) :
    (a.output.machine.run n (serial a.readCache (a.packet n A z)) k).space ≤ a.bank n :=
  (a.output.space_bound n (a.packet n A z) (serial_exact _ _).le hk).trans
    (by unfold bank printSpace inputLen; omega)

theorem slot_poly : Poly (fun n => slot p (v n) (a.clock n)) :=
  (((Poly.const _).add ((Poly.const 3).mul (a.width_poly.add (Poly.const 1)))).add
    (Poly.const 5)).add (a.clock_poly.add (Poly.const 1))

theorem frontend_poly (hu : Poly u) (hc : Poly c) : Poly a.frontend :=
  ((((((((((Poly.const 14).mul a.output.polynomial).add a.widthGen.polynomial).add a.clockGen.polynomial).add
    (a.inputLen_poly hu hc)).add (hu.mul hc)).add (drawBits_poly p hu hc)).add
    (a.clock_poly.mul ((Poly.const 4).mul a.slot_poly))).add (Poly.const _)).add
    (Poly.const 1)).add ((a.rowCalls_poly hu).mul (Poly.const _))

theorem bank_poly (hu : Poly u) (hc : Poly c) : Poly a.bank :=
  ((((((((a.output.space_poly (a.inputLen_poly hu hc)).add
    (a.widthGen.space_poly (Poly.const 0))).add (a.clockGen.space_poly (Poly.const 0))).add
    (a.clock_poly.mul a.slot_poly)).add (a.inputLen_poly hu hc)).add
    (drawBits_poly p hu hc)).add (Poly.const _)).add (Poly.const 1)).add (Poly.const a.portBits)

/-- Number of private queries allowed over the largest execution.
The sampled seed is retained across the adjoints. -/
def bound (n l : ℕ) := (2*(2^l)-1)*pass (a.clock n)

def startup (n l : ℕ) :=
  a.frontend n + l + seedBits (a.bound n l) (bits p)

def runTime (t n l j : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) :=
  a.spent n A z + l + seedBits (a.bound n l) (bits p) + rate p t (v n) +
    physical (v n) t (a.bound n l) j (a.decoded n A z)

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

theorem limits (n t l : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) (j : Fin (2^l))
    (seed : Coins p (a.bound n l)) :
    a.runTime t n l j A z ≤ a.time n t l ∧ a.allocated n t l ≤ a.space n t l := by
  constructor
  · unfold runTime time startup
    rw [(a.generated n A z).2]
    refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (a.spent_le n A z) _) _) _) ?_
    refine (physical_bound t _ _ _ _ _ (a.fit n (a.packet n A z)) seed).trans ?_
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

theorem pass_poly : Poly fun n => pass (a.clock n) :=
  ((Poly.const 10).mul a.clock_poly).add (Poly.const 7)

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

end Target

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Streamed
