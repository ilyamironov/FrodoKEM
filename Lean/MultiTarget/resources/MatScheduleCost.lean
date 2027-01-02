import MatSchedule

/-! The bank is filled once before printing the monitoring circuit. The
ciphertext and tagged-oracle instruction set is unchanged. A row XOR is
one external query. Address preparation and clearing are charged separately
using the public seed and a one-hot row selector. The destination of each
row XOR is its final place on the description machine's input tape. -/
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
open Figure5LimitedEncoding (bits)

namespace Schedule
variable {u c v : ℕ → ℕ} (a : Schedule p u c v)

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

def frontend (n : ℕ) :=
  a.uniform.time n + a.widthGen.time n + a.boundGen.time n +
    a.inputLen n + u n*c n + drawBits p (u n) (c n) +
    a.uniform.time n * (4*slot p (v n) (a.uniform.time n)) + (bits p)^3 + 1 +
    a.rowCalls n * rowPrice p

def bank (n : ℕ) :=
  a.uniform.space n (a.inputLen n) +
    a.widthGen.space n 0 + a.boundGen.space n 0 +
    a.uniform.time n * slot p (v n) (a.uniform.time n) +
    a.inputLen n + drawBits p (u n) (c n) + (bits p)^3 + 1 + a.portBits

theorem parse_charge (n : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) :
    let xs := a.words n (a.prepare n A z)
    let r := ingest (a.uniform.time n) xs ({} : Reader p (v n))
    r.1.script = a.build n A z ∧
      r.2 + (if a.readCache then (Port.fill A z.keys).gates else 0) ≤ a.frontend n := by
  dsimp only
  rw [ingest_exact,a.row_cost]
  refine ⟨rfl,?_⟩
  have h := Nat.mul_le_mul_right (4*slot p (v n) (a.uniform.time n))
    (a.uniform.length n (a.prepare n A z))
  unfold frontend
  exact Nat.add_le_add_right (h.trans (by omega)) _

theorem generator_live (n : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) (k : ℕ)
    (hk : k ≤ a.uniform.time n) :
    (a.uniform.machine.run n (serial a.readCache (a.prepare n A z)) k).space ≤ a.bank n :=
  (a.uniform.space_bound n (a.prepare n A z) (serial_exact _ _).le hk).trans
    (by unfold bank inputLen; omega)

theorem slot_poly : Poly (fun n => slot p (v n) (a.uniform.time n)) :=
  (((Poly.const _).add ((Poly.const 3).mul (a.width_poly.add (Poly.const 1)))).add
    (Poly.const 5)).add (a.uniform.polynomial.add (Poly.const 1))

theorem frontend_poly (hu : Poly u) (hc : Poly c) : Poly a.frontend :=
  ((((((((a.uniform.polynomial.add a.widthGen.polynomial).add a.boundGen.polynomial).add
    (a.inputLen_poly hu hc)).add (hu.mul hc)).add (drawBits_poly p hu hc)).add
    (a.uniform.polynomial.mul ((Poly.const 4).mul a.slot_poly))).add (Poly.const _)).add
    (Poly.const 1)).add ((a.rowCalls_poly hu).mul (Poly.const _))

theorem bank_poly (hu : Poly u) (hc : Poly c) : Poly a.bank :=
  ((((((((a.uniform.space_poly (a.inputLen_poly hu hc)).add
    (a.widthGen.space_poly (Poly.const 0))).add (a.boundGen.space_poly (Poly.const 0))).add
    (a.uniform.polynomial.mul a.slot_poly)).add (a.inputLen_poly hu hc)).add
    (drawBits_poly p hu hc)).add (Poly.const _)).add (Poly.const 1)).add (Poly.const a.portBits)

/-- Number of private queries allowed over the largest execution.
The sampled seed is retained across the adjoints. -/
def bound (n l : ℕ) := (2*(2^l)-1)*pass (a.uniform.time n)

def startup (n l : ℕ) :=
  a.frontend n + l + seedBits (a.bound n l) (bits p)

def elapsed (n t l j : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) :=
  a.startup n l + rate p t (v n) +
    physical (v n) t (a.bound n l) j (a.words n (a.prepare n A z))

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
    a.elapsed n t l j A z ≤ a.time n t l ∧ a.allocated n t l ≤ a.space n t l := by
  constructor
  · apply Nat.add_le_add_left
    refine (physical_bound t _ _ _ _ _ (a.uniform.length n (a.prepare n A z)) seed).trans ?_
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

open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open GHS25.Selector.Shift (Law)

variable {users caps work wires : ℕ → ℕ}
    (a : Source.Family p users work) (b : Schedule p users caps wires)

theorem preservation (sizes : Sizes users caps) :
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (fun n => b.time n (probes a n) 0) ∧ Poly (fun n => b.space n (probes a n) 0)) ∧
    (Poly (fun n => b.time n (probes a n) (logWindow (probes a n))) ∧
     Poly (fun n => b.space n (probes a n) (logWindow (probes a n)))) :=
  ⟨a.preservation sizes.polynomial.1, b.both sizes.polynomial.1 sizes.polynomial.2 (probes_poly a)⟩

variable {X : Type} [Fintype X] (μ : Law X) (base : X → Ietf.Primitives)
  (n : ℕ) [NeZero (users n)] [NeZero (caps n)] [LinearOrder (Derive p)]
  [Fintype (Setup p (users n))]

/-- Fixed shared-table interpreter, bounded binary private coins and
one readout schedule for the two challenge bits. -/
theorem uniformCCA (ok : Corresponds a b base n)
    (large : 4 ≤ Fintype.card (Seed p)) (δ : ℝ)
    (fail : publicJointFail μ base (fun _ => a.strategy n) (caps n)
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (fun _ => a.fit n) ≤ δ) :
    let q := a.uniform.time n
    let t := probes a n
    let L := 2^logWindow t
    let k := pass (b.uniform.time n)
    let test := fun x => b.code t n (ofBase p (base x))
    publicJointAdv μ base (fun _ => a.strategy n) (caps n) ≤
      publicLoss μ p base (users n) (caps n) q q L (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) δ
        (shortJoint μ base test k) ∧
    (∀ x l mode, Meter.draws mode = 2^l →
      drawTest (binaryGuess (test x) k l) mode = sampleTest (shortGuess (test x) k) mode) ∧
    ∀ x l z (j : Fin (2^l)) (_seed : Coins p (b.bound n l)),
      b.elapsed n t l j (ofBase p (base x)) z ≤ b.time n t l ∧ b.allocated n t l ≤ b.space n t l := by
  intro q t L k test
  refine ⟨?_,fun x l mode h => binaryTest_eq _ _ _ mode h,fun x l z j seed => b.limits n t l (ofBase p (base x)) z j seed⟩
  exact publicCCA_short μ base test k (fun _ => a.strategy n)
    q q q (fun _ => a.fit n) (fun x => b.calls t n (ofBase p (base x)))
    (fun x => Assembly.assembled _ _ _ _ _ _ _ (ok x).parts) large L
    (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) (window_valid t) δ fail

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
