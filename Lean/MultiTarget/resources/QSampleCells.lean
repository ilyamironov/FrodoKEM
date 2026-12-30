import QSampleThreshold

/-! The cell indices are compile-time constants. Every cell receives the
same scratch bank, used sequentially. The static list of indices has no
quantum registers. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo Figure5Profile Algebraic
open Frodo.KEM (Profile)
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
variable {d n : ℕ}

namespace SampleCells
open Threshold
variable {r c b : ℕ}

abbrev Cell (b d : ℕ) := BitVec d → Bank b → BitVec d × Bank b × ℕ

def write (z : Mat d r c) (x : Fin r × Fin c) (v : Residue d) : Mat d r c :=
  fun i j => if (i,j) = x then v else z i j

def place (f : Fin r → Fin c → Cell b d) (z : Mat d r c) (tmp : Bank b) :
    List (Fin r × Fin c) → Mat d r c × Bank b × ℕ
  | [] => (z,tmp,0)
  | (i,j) :: xs =>
    let r := place f z tmp xs
    let a := f i j (BitVec.ofFin (r.1 i j)) r.2.1
    (write r.1 (i,j) a.1.toFin, a.2.1, a.2.2 + r.2.2)

theorem place_clean (f : Fin r → Fin c → Cell b d) (z result : Mat d r c) (fee : ℕ)
    (ok : ∀ i j v, f i j (BitVec.ofFin v) (clear b) =
      (BitVec.ofFin (v ^^^ result i j),clear b,fee))
    (xs : List (Fin r × Fin c)) (valid : xs.Nodup) :
    place f z (clear b) xs =
      (fun i j => if (i,j) ∈ xs then z i j ^^^ result i j else z i j, clear b, xs.length*fee) := by
  induction xs with
  | nil => simp [place]; rfl
  | cons x xs ih =>
    obtain ⟨i,j⟩ := x
    obtain ⟨new,tail⟩ := List.nodup_cons.mp valid
    rw [place,ih tail]
    simp only [ok,BitVec.toFin_ofFin,List.length_cons,Nat.succ_mul xs.length]
    refine Prod.ext ?_ (Prod.ext rfl (Nat.add_comm _ _))
    funext k l
    by_cases e : (k,l) = (i,j)
    · cases Prod.mk.inj e with
      | intro hi hj => subst k; subst l; simp [write,new]
    · simp [write,List.mem_cons,e]

def run (f : Fin r → Fin c → Cell b d) (z : Mat d r c) (tmp : Bank b) :=
  place f z tmp (List.finRange r ×ˢ List.finRange c)

theorem run_clean (f : Fin r → Fin c → Cell b d) (z result : Mat d r c) (fee : ℕ)
    (ok : ∀ i j v, f i j (BitVec.ofFin v) (clear b) =
      (BitVec.ofFin (v ^^^ result i j),clear b,fee)) :
    run f z (clear b) =
      (fun i j => z i j ^^^ result i j,clear b, r*c*fee) := by
  rw [run,place_clean f z result fee ok _ ((List.nodup_finRange r).product (List.nodup_finRange c))]
  simp [List.mem_finRange,List.length_product]
  rfl

theorem cancel (x y : Residue d) : x ^^^ y ^^^ y = x := by
  have h := congrArg BitVec.toFin (show (BitVec.ofFin x ^^^ BitVec.ofFin y ^^^ BitVec.ofFin y) =
    BitVec.ofFin x by rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero])
  simpa only [BitVec.toFin_xor,BitVec.toFin_ofFin] using h

end SampleCells

end Frodo.Security.SeedOnly.UniformGate.Arithmetic
