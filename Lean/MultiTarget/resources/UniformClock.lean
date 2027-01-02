import UniformCount
import UniformDraw

/-! Account for generating and storing the description, as well as gates.
Use power-of-two amplification windows to avoid unbounded rejection loops.
Each external challenge and each shared tagged XOR counts once. -/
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
open UniformCircuit
variable {u c v : ℕ → ℕ}

/-- A slot fits the tag, both port literals, three one-hot wire addresses,
a block selector, and a one-hot index into the bounded description. -/
def slot (p : Profile) (w g : ℕ) := 23 + 2*portWidth p + 3*(w+1) + 5 + (g+1)

/-- Sequential pass with fixed-size records. Charge a read, a write,
a cursor update and a copy for the reverse traversal. -/
def ingest (g : ℕ) : List (Token p) → Reader p w → Reader p w × ℕ
  | [], s => (s,0)
  | x :: xs, s =>
    let z := ingest g xs (s.step x)
    (z.1,4*slot p w g + z.2)

theorem ingest_exact (g : ℕ) (xs : List (Token p)) (s : Reader p w) :
    ingest g xs s = (xs.foldl Reader.step s,xs.length*(4*slot p w g)) := by
  induction xs generalizing s with
  | nil => simp [ingest]
  | cons x xs ih =>
    simp only [ingest,ih,List.foldl_cons,List.length_cons,Prod.mk.injEq,true_and]
    ring

/-- The least power of two covering the required number of iterations. -/
def logWindow (t : ℕ) := Nat.clog 2 (Nat.sqrt (2*t-1) + 1)

theorem window_valid (t : ℕ) : 2*t ≤ (2^logWindow t)^2 := by
  have h := Nat.le_pow_clog (b:=2) (by decide) (Nat.sqrt (2*t-1)+1)
  have lt := (Nat.lt_succ_sqrt' (2*t-1)).trans_le (Nat.pow_le_pow_left h _)
  unfold logWindow
  omega

theorem window_poly {t : ℕ → ℕ} (h : Poly t) :
    Poly (fun n => 2^logWindow (t n)) := by
  apply ((Poly.const 2).mul (((Poly.const 2).mul h).add (Poly.const 1))).of_le
  intro n
  let a := Nat.sqrt (2*t n-1) + 1
  have ha : a ≤ 2*t n+1 := by have := Nat.sqrt_le_self (2*t n-1); omega
  change 2 ^ Nat.clog 2 a ≤ _
  cases e : Nat.clog 2 a with
  | zero => simp; omega
  | succ k =>
    have hk : 2^k < a := lt_of_not_ge fun he =>
      Nat.not_succ_le_self k (e.symm.le.trans (Nat.clog_le_of_le_pow he))
    rw [pow_succ,mul_comm _ 2]
    exact Nat.mul_le_mul_left _ (hk.le.trans ha)

namespace Schedule
variable (a : Schedule p u c v)

/-- The tape machines run before the private coefficients are sampled.
The static binary field multiplication tensor has m³ bits. -/
def frontend (n : ℕ) :=
  a.uniform.time n + a.widthGen.time n + a.boundGen.time n +
    inputSize p (u n) (c n) + u n*c n + drawBits p (u n) (c n) +
    a.uniform.time n * (4*slot p (v n) (a.uniform.time n)) + (bits p)^3 + 1

def bank (n : ℕ) :=
  a.uniform.space n (inputSize p (u n) (c n)) +
    a.widthGen.space n 0 + a.boundGen.space n 0 +
    a.uniform.time n * slot p (v n) (a.uniform.time n) +
    inputSize p (u n) (c n) + drawBits p (u n) (c n) + (bits p)^3 + 1

theorem parse_charge (n : ℕ) (z : Wire.PublicData p (u n) (c n)) :
    let xs := a.words n z
    let r := ingest (a.uniform.time n) xs ({} : Reader p (v n))
    r.1.script = a.build n z ∧ r.2 ≤ a.frontend n := by
  dsimp only
  rw [ingest_exact]
  refine ⟨rfl,?_⟩
  have h := Nat.mul_le_mul_right (4*slot p (v n) (a.uniform.time n)) (a.uniform.length n z)
  unfold frontend
  exact h.trans (by omega)

theorem generator_live (n : ℕ) (z : Wire.PublicData p (u n) (c n)) (k : ℕ)
    (hk : k ≤ a.uniform.time n) :
    (a.uniform.machine.run n (publicInput z) k).space ≤ a.bank n :=
  (a.uniform.space_bound n z (publicInput_length z) hk).trans (by unfold bank; omega)

theorem slot_poly : Poly (fun n => slot p (v n) (a.uniform.time n)) :=
  (((Poly.const _).add ((Poly.const 3).mul (a.width_poly.add (Poly.const 1)))).add
    (Poly.const 5)).add (a.uniform.polynomial.add (Poly.const 1))

theorem frontend_poly (hu : Poly u) (hc : Poly c) : Poly a.frontend :=
  (((((((a.uniform.polynomial.add a.widthGen.polynomial).add a.boundGen.polynomial).add
    (inputSize_poly p hu hc)).add (hu.mul hc)).add (drawBits_poly p hu hc)).add
    (a.uniform.polynomial.mul ((Poly.const 4).mul a.slot_poly))).add (Poly.const _)).add (Poly.const 1)

theorem bank_poly (hu : Poly u) (hc : Poly c) : Poly a.bank :=
  ((((((((a.uniform.space_poly (inputSize_poly p hu hc)).add
    (a.widthGen.space_poly (Poly.const 0))).add (a.boundGen.space_poly (Poly.const 0))).add
    (a.uniform.polynomial.mul a.slot_poly)).add (inputSize_poly p hu hc)).add
    (drawBits_poly p hu hc)).add (Poly.const _)).add (Poly.const 1))

end Schedule
end
end Frodo.Security.SeedOnly.UniformGate
