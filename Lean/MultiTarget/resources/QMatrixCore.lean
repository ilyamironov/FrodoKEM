import AlgebraicFrodoKEM
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.List.FinRange

/-! # Reversible modular multiply-accumulate

A circuit acts on basis registers by a permutation. Gates add in series,
and temporary wires can be reused after a clean scalar operation. The three
named registers are the running sum, an alternate sum and a product.
-/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo.Algebraic
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
variable {d n r c : ℕ}

structure Circuit (X : Type) where
  perm : Equiv.Perm X
  gates : ℕ
  aux : ℕ

namespace Circuit
variable {X Y : Type}

def skip (X : Type) : Circuit X := ⟨Equiv.refl _, 0, 0⟩

def seq (p q : Circuit X) : Circuit X :=
  ⟨p.perm.trans q.perm, p.gates + q.gates, max p.aux q.aux⟩

def rev (p : Circuit X) : Circuit X := ⟨p.perm.symm, p.gates, p.aux⟩

def relabel (e : X ≃ Y) (p : Circuit Y) : Circuit X :=
  ⟨(e.trans p.perm).trans e.symm, p.gates, p.aux⟩

def left (p : Circuit X) (Y : Type) : Circuit (X × Y) :=
  ⟨p.perm.prodCongr (Equiv.refl _),p.gates,p.aux⟩

@[simp] theorem seq_apply (p q : Circuit X) (x : X) :
    (p.seq q).perm x = q.perm (p.perm x) := rfl

@[simp] theorem left_apply (p : Circuit X) (x : X) (y : Y) :
    (p.left Y).perm (x,y) = (p.perm x,y) := rfl

end Circuit

/-- A clean XOR target, with the inputs held in separate, read-only
registers. Both operations must be correct on every target. -/
structure Words (d : ℕ) where
  add : Residue d → Residue d → Residue d → Residue d
  mul : Residue d → Residue d → Residue d → Residue d
  add_eq : ∀ x y z, add x y z = z ^^^ (x+y)
  mul_eq : ∀ x y z, mul x y z = z ^^^ (x*y)
  plus : ℕ
  times : ℕ
  temp : ℕ

abbrev Registers (d : ℕ) := Residue d × Residue d × Residue d
def blankRegs (d : ℕ) : Registers d := (0,0,0)

namespace Words

private theorem ofXor (x y : Residue d) :
    BitVec.ofFin (x ^^^ y) = BitVec.ofFin x ^^^ BitVec.ofFin y := by
  apply BitVec.toFin_inj.mp
  rw [BitVec.toFin_xor]

theorem cancel (x y : Residue d) : x ^^^ y ^^^ y = x := by
  have h : BitVec.ofFin (x ^^^ y ^^^ y) = BitVec.ofFin x := by
    rw [ofXor,ofXor,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  exact congrArg BitVec.toFin h

theorem zeroXor (x : Residue d) : 0 ^^^ x = x := by
  have h : BitVec.ofFin (0 ^^^ x) = BitVec.ofFin x := by
    rw [ofXor, show BitVec.ofFin (0 : Residue d) = 0#d from rfl, BitVec.zero_xor]
  exact congrArg BitVec.toFin h

private def invBits (x : Residue d) := (~~~(BitVec.ofFin x)).toFin

private theorem inv_xor (x y : Residue d) : invBits (x ^^^ y) = x ^^^ invBits y := by
  rw [invBits,ofXor,BitVec.not_xor_right,BitVec.toFin_xor]
  rfl

private theorem inv_sum (x y : Residue d) :
    invBits (invBits (x+y) + y) = x := by
  have h (a b : BitVec d) : ~~~(a+b) + b = ~~~a := by
    rw [BitVec.not_eq_neg_add, BitVec.neg_add, BitVec.sub_eq_add_neg _ (1#d),
      BitVec.add_assoc, BitVec.add_comm _ b, ← BitVec.add_assoc,
      BitVec.sub_add_cancel, ← BitVec.sub_eq_add_neg, ← BitVec.not_eq_neg_add]
  change (~~~(~~~(BitVec.ofFin x + BitVec.ofFin y) + BitVec.ofFin y)).toFin = x
  rw [h, BitVec.not_not]

variable (w : Words d)

/-- Complement the first input around an addition, restore it, and
complement the target. This uses three banks of X gates. -/
private def erase (a b z : Residue d) := invBits (w.add (invBits a) b z)

private theorem erase_eq (a b z : Residue d) :
    w.erase a b z = z ^^^ invBits (invBits a + b) := by
  rw [erase, w.add_eq, inv_xor]

/-- Exchange the roles of the accumulator and its alternate by static
wire renaming. No copy of the previous accumulator survives a clean step. -/
def inc (b : Residue d) : Circuit (Registers d) :=
  let f : Registers d → Registers d := fun (a,z,t) =>
    let s := w.add a b z
    (s, w.erase s b a, t)
  let g : Registers d → Registers d := fun (s,z,t) =>
    let a := w.erase s b z
    (a, w.add a b s, t)
  ⟨⟨f,g,by rintro ⟨a,z,t⟩; simp only [g, f, erase_eq, w.add_eq, cancel],
         by rintro ⟨s,z,t⟩; simp only [g, f, erase_eq, w.add_eq, cancel]⟩,
   2*w.plus + 3*d, w.temp⟩

theorem inc_apply (a b t : Residue d) :
    (w.inc b).perm (a,0,t) = (a+b,0,t) := by
  change (w.add a b 0, w.erase (w.add a b 0) b a, t) = _
  have hz : a ^^^ a = 0 := by simpa only [zeroXor] using cancel 0 a
  rw [w.add_eq, zeroXor, erase_eq, inv_sum, hz]

private def load (x y : Residue d) : Circuit (Registers d) :=
  let f : Registers d → Registers d := fun (a,z,t) => (a,z,w.mul x y t)
  ⟨Function.Involutive.toPerm f
    (by rintro ⟨a,z,t⟩; simp only [f,w.mul_eq,cancel]), w.times, w.temp⟩

private def addProduct : Circuit (Registers d) :=
  let f : Registers d → Registers d := fun r => (w.inc r.2.2).perm r
  let g : Registers d → Registers d := fun r => (w.inc r.2.2).perm.symm r
  ⟨⟨f,g,
    by
      rintro ⟨a,z,t⟩
      exact (w.inc t).perm.symm_apply_apply _
    ,by
      rintro ⟨a,z,t⟩
      exact (w.inc t).perm.apply_symm_apply _⟩,
   (w.inc 0).gates, (w.inc 0).aux⟩

def mac (x y : Residue d) :=
  ((w.load x y).seq w.addProduct).seq (w.load x y)

theorem mac_apply (a x y : Residue d) :
    (w.mac x y).perm (a,0,0) = (a+x*y,0,0) := by
  have load_eq (v t : Residue d) :
      (w.load x y).perm (v,0,t) = (v,0,t ^^^ (x*y)) := by
    change (v,0,w.mul x y t) = _
    rw [w.mul_eq]
  have eq : w.addProduct.perm (a,0,x*y) = (a+x*y,0,x*y) := w.inc_apply _ _ _
  have hz : (x*y) ^^^ (x*y) = 0 := by simpa only [zeroXor] using cancel 0 (x*y)
  rw [mac,Circuit.seq_apply,Circuit.seq_apply,load_eq,zeroXor,eq,load_eq,hz]

end Words
end Frodo.Security.SeedOnly.UniformGate.Arithmetic
