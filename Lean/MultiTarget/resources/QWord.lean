import QWordAdd

/-! Reversible shift-and-add multiplication. Each row computes one
partial product and a fresh ripple sum. Copy the final sum into an
arbitrary target, then run the rows backwards in descending order. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo.Algebraic
variable {d : ℕ}
namespace Word

/-- A left shift is static routing. Positions below k have no control
wire and thus require no physical gate. -/
def row (x y : BitVec d) (k : ℕ) : Fin d → Pulse :=
  fun i => .ccx (y.getLsbD k) (if i.val < k then false else x.getLsbD (i.val-k))

theorem row_eq (x y : BitVec d) (k : ℕ) :
    layer (row x y k) 0 = ((if y.getLsbD k then x <<< k else 0),d) := by
  apply Prod.ext _ (layer_cost ..)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [layer_bit _ _ hi]
  have sub : i-k < d := by omega
  cases hy : y.getLsbD k <;> by_cases h : i < k <;>
    simp [row,fire,hy,hi,h,sub]

/-- Store a word of partial products and one two-bit-per-position
ripple chain per row. Outputs are projections of this storage. -/
def Stack (d : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => Stack d n × BitVec d × Chain d

def zeroStack (d : ℕ) : (n : ℕ) → Stack d n
  | 0 => ()
  | n+1 => (zeroStack d n,0,clear d)

def total (d : ℕ) : (n : ℕ) → Stack d n → BitVec d
  | 0,_ => 0
  | _+1,s => result d s.2.2

def rows (x y : BitVec d) : (n : ℕ) → Stack d n → Stack d n × ℕ
  | 0,s => (s,0)
  | k+1,s =>
    let p := rows x y k s.1
    let a := layer (row x y k) s.2.1
    let b := forward (total d k p.1) a.1 d s.2.2
    ((p.1,a.1,b.1),p.2+a.2+b.2)

def erase (x y : BitVec d) : (n : ℕ) → Stack d n → Stack d n × ℕ
  | 0,s => (s,0)
  | k+1,s =>
    let b := backward (total d k s.1) s.2.1 d s.2.2
    let a := layer (row x y k) s.2.1
    let p := erase x y k s.1
    ((p.1,a.1,b.1),p.2+a.2+b.2)

theorem rows_cost (x y : BitVec d) (n : ℕ) (s : Stack d n) :
    (rows x y n s).2 = 7*(n*d) := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    simp only [rows,forward_cost,layer_cost,ih,Nat.succ_mul n d]
    omega

theorem erase_rows (x y : BitVec d) (n : ℕ) (s : Stack d n) :
    erase x y n (rows x y n s).1 = (s,7*(n*d)) := by
  induction n with
  | zero => simp [erase,rows]
  | succ n ih =>
    change Stack d n × BitVec d × Chain d at s
    simp only [rows,erase,restore,unlayer,ih,Nat.succ_mul n d]
    refine Prod.ext rfl ?_
    change 7*(n*d)+d+6*d = 7*(n*d+d)
    omega

theorem total_succ (x y : BitVec d) (n : ℕ) :
    total d (n+1) (rows x y (n+1) (zeroStack d (n+1))).1 =
      total d n (rows x y n (zeroStack d n)).1 +
        if y.getLsbD n then x <<< n else 0 := by
  rw [total]
  simp only [zeroStack,rows,row_eq,forward_eq]

theorem total_mulRec (x y : BitVec d) (n : ℕ) :
    total d (n+1) (rows x y (n+1) (zeroStack d (n+1))).1 = BitVec.mulRec x y n := by
  induction n with
  | zero => rw [total_succ,BitVec.mulRec_zero_eq]; simp [total]
  | succ n ih => rw [total_succ,ih,BitVec.mulRec_succ_eq]

theorem total_mul (x y : BitVec d) :
    total d d (rows x y d (zeroStack d d)).1 = x*y := by
  cases d with
  | zero => exact BitVec.eq_of_getLsbD_eq fun _ h => by omega
  | succ d => rw [total_mulRec,BitVec.mulRec_eq_mul_signExtend_setWidth]; simp

def product (x y z : BitVec d) (s : Stack d d) :=
  let a := rows x y d s
  let out := copy (total d d a.1) z
  let b := erase x y d a.1
  (out.1,b.1,a.2+out.2+b.2)

theorem product_eq (x y z : BitVec d) :
    product x y z (zeroStack d d) = (z ^^^ (x*y),zeroStack d d,14*(d*d)+d) := by
  simp only [product,copy_eq,total_mul,erase_rows,rows_cost]
  rw [show 7*(d*d)+d+7*(d*d) = 14*(d*d)+d by omega]

def stackBits (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => stackBits d n + d + chainBits d

theorem stackBits_eq (n d : ℕ) : stackBits d n = 3*(n*d) := by
  induction n with
  | zero => simp [stackBits]
  | succ n ih => rw [stackBits,ih,chainBits_eq,Nat.succ_mul n d]; omega

end Word
open Word

def mulXor (x y z : Residue d) : Residue d :=
  (product (.ofFin x) (.ofFin y) (.ofFin z) (zeroStack d d)).1.toFin

def mulGates (d : ℕ) := (product 0 0 0 (zeroStack d d)).2.2
def mulScratch (d : ℕ) := stackBits d d

theorem mulXor_eq (x y z : Residue d) : mulXor x y z = z ^^^ (x*y) := by
  rw [mulXor,product_eq]
  simp only [BitVec.toFin_xor,BitVec.toFin_mul]

theorem mulXor_inv (x y z : Residue d) : mulXor x y (mulXor x y z) = z := by
  rw [mulXor_eq,mulXor_eq,resXor_cancel]

theorem mulGates_eq (d : ℕ) : mulGates d = 14*(d*d)+d := by rw [mulGates,product_eq]

theorem mulScratch_eq (d : ℕ) : mulScratch d = 3*(d*d) := stackBits_eq d d

end Frodo.Security.SeedOnly.UniformGate.Arithmetic
