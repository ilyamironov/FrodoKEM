import Shared

/-! # Counted straight-line operations for encryption

Each profile fixes all loop bounds. Indexing uses static offsets. A scalar load,
store, modular operation, comparison or bit operation costs one. A table is
materialized once, so reads from it never repeat the producer's work.
-/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Frodo Figure5Profile Figure5Expansion
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 6500
namespace Encryption
open Algebraic
variable {p : Profile} {d r n c : ℕ}

/-- Write one residue per entry. The second projection sums the local costs
and one store for each result. -/
def tab (r c : ℕ) (f : Fin r → Fin c → Residue d × ℕ) : Mat d r c × ℕ :=
  let a := Vector.ofFn fun i => Vector.ofFn fun j => (f i j).1
  (fun i j => (a.get i).get j, ∑ i, ∑ j, ((f i j).2 + 1))

theorem tab_eq (A : Mat d r c) (cost : ℕ) (f : Fin r → Fin c → Residue d × ℕ)
    (h : ∀ i j, f i j = (A i j, cost)) : tab r c f = (A, r * (c * (cost + 1))) := by
  apply Prod.ext
  · funext i j
    simp [tab, h]
  · simp [tab, h]

/-- Two loads and a multiply-add, with an accumulator in a register. -/
def dot (x y : Fin n → Residue d) : Residue d × ℕ :=
  Fin.foldl n (fun a k => (a.1 + x k * y k, a.2 + 4)) (0,0)

theorem dot_eq (x y : Fin n → Residue d) :
    dot x y = (Fin.foldl n (fun a k => a + x k * y k) 0, 4*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot, Fin.foldl_succ_last]
    rw [show Fin.foldl n _ _ = _ from (show dot (fun k : Fin n => x k.castSucc)
      (fun k => y k.castSucc) = _ from ih _ _)]
    simp [Nat.mul_succ]

def prod (A : Mat d r n) (B : Mat d n c) :=
  tab r c fun i j => dot (A i) (fun k => B k j)

theorem prod_eq (A : Mat d r n) (B : Mat d n c) :
    prod A B = (A * B, r * (c * (4*n + 1))) :=
  tab_eq _ _ _ fun _ _ => dot_eq _ _

def plus (A B : Mat d r c) := tab r c (d := d) fun i j => (A i j + B i j, 3)

theorem plus_eq (A B : Mat d r c) :
    plus A B = (A + B, r * (c * 4)) :=
  tab_eq _ 3 _ fun _ _ => rfl

/-- Load threshold, compare, accumulate one bit. -/
def scan (w : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | t :: ts =>
    let a := scan w ts
    (a.1 + if t < w then 1 else 0, a.2 + 3)

theorem scan_eq (w : ℕ) (ts : List ℕ) :
    scan w ts = (ts.countP (fun t => decide (t < w)), 3 * ts.length) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t < w <;> simp [scan, ih, h, Nat.mul_succ]

/-- Besides the scan, extract sign and magnitude, negate, select and truncate. -/
def sample (p : Profile) (w : BitVec 16) : Residue p.d × ℕ :=
  let a := scan (w.toNat / 2) p.thresholds
  let z := if w.toNat % 2 = 0 then (a.1 : ℤ) else -(a.1 : ℤ)
  ((BitVec.ofInt p.d z).toFin, a.2 + 5)

theorem sample_eq (p : Profile) (w : BitVec 16) :
    sample p w = ((BitVec.ofInt p.d (Ietf.Sample p w)).toFin,
      3*p.thresholds.length + 5) := by
  simp [sample, scan_eq, Ietf.Sample]

/-- Two loads, a shift and an addition to read each little-endian word. -/
def noise (p : Profile) (raw : Ietf.Bytes n) (off r c : ℕ) :=
  tab r c (d := p.d) fun i j =>
    let a := sample p (BitVec.ofNat 16 (Ietf.read16 raw (off + i.val * c + j.val)))
    (a.1, a.2 + 4)

theorem noise_eq (p : Profile) (raw : Ietf.Bytes n) (off r c : ℕ) :
    noise p raw off r c =
      (AlgebraicIetf.ofWords (Ietf.SampleMatrix p raw off p.d r c),
       r * (c * (3*p.thresholds.length + 10))) := by
  apply tab_eq _ (3*p.thresholds.length + 9)
  intro i j
  simp only [sample_eq]
  rfl

/-- Load, extract and append each bit, then scale the chunk by a shift. -/
def encode (p : Profile) (m : Field p) :=
  tab 8 8 (d := p.d) fun i j =>
    ((Ietf.ec p (Ietf.messageChunk p m (Ietf.cellIndex i j))).toFin, 3*p.b+1)

theorem encode_eq (p : Profile) (m : Field p) :
    encode p m = (AlgebraicIetf.ofWords (Ietf.Encode p m), 8*(8*(3*p.b+2))) :=
  tab_eq _ (3*p.b+1) _ fun _ _ => rfl

end Encryption
end
end Frodo.Security.Figure5Matching.Resources.Indexed
