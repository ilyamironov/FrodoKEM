import QSampleCompare

/-! For sorted thresholds the passed comparisons form an initial segment.
Each successful comparison contributes the XOR difference between adjacent
signed counts. These are public constants, so a column needs at most one
CNOT and one Toffoli per output bit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo Figure5Profile Algebraic
open Frodo.KEM (Profile)
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
variable {d n : ℕ}

namespace Threshold

def code (d : ℕ) (neg : Bool) (j : ℕ) : BitVec d :=
  BitVec.ofInt d (if neg then -(j:ℤ) else j)

def mask (d : ℕ) (neg : Bool) (j : ℕ) := code d neg j ^^^ code d neg (j+1)

def columnBit (pos diff neg pass dst : Bool) : Bool :=
  let a := if pos then dst ^^ pass else dst
  if diff then a ^^ (neg && pass) else a

def column (j : ℕ) (neg pass : Bool) (z : BitVec d) :=
  let a := mask d false j
  let b := a ^^^ mask d true j
  Encoding.bitsLE d fun i => columnBit (a.getLsbD i) (b.getLsbD i) neg pass (z.getLsbD i)

private theorem column_bit (a b neg pass z : Bool) :
    columnBit a (a ^^ b) neg pass z =
      (if pass then z ^^ (if neg then b else a) else z) := by
  cases a <;> cases b <;> cases neg <;> cases pass <;> cases z <;> rfl

theorem column_eq (j : ℕ) (neg pass : Bool) (z : BitVec d) :
    column j neg pass z = if pass then z ^^^ mask d neg j else z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [column,Encoding.bit_bitsLE _ hi,BitVec.getLsbD_xor,column_bit]
  cases pass <;> cases neg <;> simp

def scan (x : ℕ) (neg : Bool) : List ℕ → ℕ → BitVec d → Bank 15 →
    BitVec d × Bank 15 × ℕ
  | [], _, z, tmp => (z,tmp,0)
  | t :: ts, j, z, tmp =>
    let a := ladder (column j neg) 15 t x false tmp z
    let b := scan x neg ts (j+1) a.1 a.2.1
    (b.1,b.2.1,a.2.2 + 2*d + b.2.2)

def budget (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | t :: ts => price 15 t + 2*d + budget d ts

theorem budget_le (d : ℕ) (ts : List ℕ) : budget d ts ≤ ts.length*(90+2*d) := by
  induction ts with
  | nil => simp [budget]
  | cons t ts ih =>
    rw [budget,List.length_cons,Nat.succ_mul ts.length]
    have := price_le 15 t
    omega

def passed (x : ℕ) (ts : List ℕ) := ts.countP (fun t => decide (t < x))

theorem scan_clean (x : ℕ) (neg : Bool) (ts : List ℕ) (j : ℕ) (z : BitVec d)
    (hx : x < 2^15) (ht : ∀ t ∈ ts, t < 2^15) (sorted : ts.Pairwise (· ≤ ·)) :
    scan x neg ts j z (clear 15) =
      (z ^^^ code d neg j ^^^ code d neg (j + passed x ts),clear 15,budget d ts) := by
  induction ts generalizing j z with
  | nil => simp [scan,passed,budget,BitVec.xor_assoc]
  | cons t ts ih =>
    obtain ⟨lo,s⟩ := List.pairwise_cons.mp sorted
    have tail : ∀ r ∈ ts, r < 2^15 := fun r h => ht r (List.mem_cons_of_mem _ h)
    rw [scan,ladder_clean _ _ _ _ _ _ (ht _ List.mem_cons_self) hx]
    have cmp : outcome t x false = decide (t < x) := by
      by_cases h : t = x <;> simp [outcome,h]
    simp only [cmp,column_eq,ih _ _ tail s,budget]
    by_cases eq : t < x
    · have hp : j + passed x (t :: ts) = j + 1 + passed x ts := by
        simp [passed,eq]; omega
      rw [hp,ite_eq_left (decide_eq_true eq),mask]
      simp only [←BitVec.xor_assoc]
      rw [BitVec.xor_assoc _ (code d neg (j+1)) (code d neg (j+1)),BitVec.xor_self,
        BitVec.xor_zero]
    · have no : passed x ts = 0 := List.countP_eq_zero.mpr fun a ha => by
        simp only [decide_eq_true_eq]; have := lo a ha; omega
      have nh : passed x (t :: ts) = 0 := by
        unfold passed at no ⊢
        simp [no,eq]
      simp [no,nh,eq,BitVec.xor_assoc]

theorem profile (p : Profile) :
    (∀ t ∈ p.thresholds, t < 2^15) ∧ p.thresholds.Pairwise (· ≤ ·) := by
  unfold Profile.thresholds
  cases p.level <;> decide

def sample (p : Profile) (w : BitVec 16) (z : BitVec p.d) (tmp : Bank 15) :=
  scan (w.toNat / 2) (w.getLsbD 0) p.thresholds 0 z tmp

theorem sample_clean (p : Profile) (w : BitVec 16) (z : BitVec p.d) :
    sample p w z (clear 15) =
      (z ^^^ BitVec.ofInt p.d (Ietf.Sample p w),clear 15,budget p.d p.thresholds) := by
  have hw : w.toNat / 2 < 2^15 := by have := w.isLt; omega
  rw [sample,scan_clean _ _ _ _ _ hw (profile p).1 (profile p).2]
  have sign : w.getLsbD 0 = decide (w.toNat % 2 = 1) := Nat.testBit_zero _
  rw [sign]
  rcases Nat.mod_two_eq_zero_or_one w.toNat with e | e <;>
    simp [code,passed,Ietf.Sample,e]

end Threshold

end Frodo.Security.SeedOnly.UniformGate.Arithmetic
