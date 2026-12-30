import AlgebraicFrodoKEM
import Mathlib.Tactic.Ring

/-! Reversible ripple addition over binary words. Each row receives two
fresh targets, one for its sum bit and one for the carry into the next row.
Read-only controls are projections of the inputs and the preceding carry.
Only CNOT and Toffoli write a target. We count a slot even when an absent
control (a static zero) lets the compiler omit the gate. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo.Algebraic
variable {d : ℕ}

theorem resXor_zero (x : Residue d) : 0 ^^^ x = x := by
  apply Fin.ext
  simp

theorem resXor_cancel (x y : Residue d) : x ^^^ y ^^^ y = x := by
  have h : BitVec.ofFin x ^^^ BitVec.ofFin y ^^^ BitVec.ofFin y = BitVec.ofFin x := by
    rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  simpa only [BitVec.toFin_xor,BitVec.toFin_ofFin] using congrArg BitVec.toFin h

namespace Word

/-- A gate on a single target. The arguments are the values on disjoint
control wires. The same wire is never used as both target and control. -/
inductive Pulse
  | cx (a : Bool)
  | ccx (a b : Bool)

def fire (z : Bool) : Pulse → Bool
  | .cx a => z ^^ a
  | .ccx a b => z ^^ (a && b)

theorem undo (z : Bool) (g : Pulse) : fire (fire z g) g = z := by
  cases g <;> simp [fire]

def bank (gs : List Pulse) (z : Bool) : Bool × ℕ :=
  (gs.foldl fire z,gs.length)

theorem unbank (gs : List Pulse) (z : Bool) :
    bank gs.reverse (bank gs z).1 = (z,gs.length) := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
    have h := congrArg Prod.fst (ih (fire z g))
    simp only [bank] at h
    simp [bank,List.foldl_append,h,undo]

/-- One slot per destination bit. Each control offset is determined by
the bit position and public dimensions. -/
def layer (g : Fin d → Pulse) (z : BitVec d) : BitVec d × ℕ :=
  let ops := List.ofFn fun i : Fin d => (g i,z.getLsbD i.val)
  let bits := ops.map fun a => fire a.2 a.1
  ((BitVec.ofBoolListLE bits).cast (by simp [bits,ops]),ops.length)

theorem layer_bit (g : Fin d → Pulse) (z : BitVec d) {i : ℕ} (h : i < d) :
    (layer g z).1.getLsbD i = fire (z.getLsbD i) (g ⟨i,h⟩) := by
  simp only [layer,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [h]

@[simp] theorem layer_cost (g : Fin d → Pulse) (z : BitVec d) : (layer g z).2 = d := by
  simp [layer]

theorem unlayer (g : Fin d → Pulse) (z : BitVec d) : layer g (layer g z).1 = (z,d) := by
  apply Prod.ext _ (layer_cost ..)
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [layer_bit _ _ h,layer_bit _ _ h,undo]

def copy (x z : BitVec d) := layer (fun i => .cx (x.getLsbD i.val)) z

theorem copy_eq (x z : BitVec d) : copy x z = (z ^^^ x,d) := by
  unfold copy
  apply Prod.ext _ (layer_cost ..)
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [layer_bit _ _ h,BitVec.getLsbD_xor]
  rfl

def parity (a b c : Bool) : List Pulse := [.cx a,.cx b,.cx c]
def majority (a b c : Bool) : List Pulse := [.ccx a b,.ccx a c,.ccx b c]

theorem parity_eq (a b c : Bool) : bank (parity a b c) false = (a ^^ (b ^^ c),3) := by
  simp [bank,parity,fire]

theorem majority_eq (a b c : Bool) :
    bank (majority a b c) false = (Bool.atLeastTwo a b c,3) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The scratch type records exactly two additional bits per row. -/
def Chain : ℕ → Type
  | 0 => Unit
  | n+1 => Chain n × Bool × Bool

def clear : (n : ℕ) → Chain n
  | 0 => ()
  | n+1 => (clear n,false,false)

def carry : (n : ℕ) → Chain n → Bool
  | 0,_ => false
  | _+1,s => s.2.2

def result : (n : ℕ) → Chain n → BitVec n
  | 0,_ => 0
  | n+1,s => (BitVec.ofBool s.2.1 ++ result n s.1).cast (Nat.add_comm ..)

def forward (x y : BitVec d) : (n : ℕ) → Chain n → Chain n × ℕ
  | 0,s => (s,0)
  | n+1,s =>
    let p := forward x y n s.1
    let z := bank (parity (x.getLsbD n) (y.getLsbD n) (carry n p.1)) s.2.1
    let c := bank (majority (x.getLsbD n) (y.getLsbD n) (carry n p.1)) s.2.2
    ((p.1,z.1,c.1),p.2+z.2+c.2)

def backward (x y : BitVec d) : (n : ℕ) → Chain n → Chain n × ℕ
  | 0,s => (s,0)
  | n+1,s =>
    let c := bank (majority (x.getLsbD n) (y.getLsbD n) (carry n s.1)).reverse s.2.2
    let z := bank (parity (x.getLsbD n) (y.getLsbD n) (carry n s.1)).reverse s.2.1
    let p := backward x y n s.1
    ((p.1,z.1,c.1),p.2+z.2+c.2)

theorem forward_cost (x y : BitVec d) (n : ℕ) (s : Chain n) :
    (forward x y n s).2 = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forward]
    change (forward x y n s.1).2+3+3 = _
    rw [ih]; omega

theorem restore (x y : BitVec d) (n : ℕ) (s : Chain n) :
    backward x y n (forward x y n s).1 = (s,6*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Chain n × Bool × Bool at s
    simp only [forward,backward,unbank,ih]
    apply Prod.ext rfl
    change 6*n+3+3 = 6*(n+1)
    omega

theorem forward_carry (x y : BitVec d) (n : ℕ) :
    carry n (forward x y n (clear n)).1 = BitVec.carry n x y false := by
  induction n with
  | zero => rw [BitVec.carry_zero]; rfl
  | succ n ih => rw [carry,BitVec.carry_succ]; simp only [clear,forward,majority_eq,ih]

theorem forward_bit (x y : BitVec d) (n i : ℕ) (h : i < n) (hn : n ≤ d) :
    (result n (forward x y n (clear n)).1).getLsbD i = (x+y).getLsbD i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [result,BitVec.getLsbD_cast,BitVec.getLsbD_append]
    simp only [clear,forward]
    split
    · exact ih (by omega) (by omega)
    · obtain rfl : i = n := by omega
      rw [BitVec.getLsbD_ofBool, BitVec.getLsbD_add (by omega)]
      simp only [parity_eq,forward_carry,Nat.sub_self,decide_true,Bool.true_and]

theorem forward_eq (x y : BitVec d) :
    result d (forward x y d (clear d)).1 = x + y :=
  BitVec.eq_of_getLsbD_eq fun i h => forward_bit x y d i h le_rfl

def ripple (x y z : BitVec d) (s : Chain d) :=
  let a := forward x y d s
  let out := copy (result d a.1) z
  let b := backward x y d a.1
  (out.1,b.1,a.2+out.2+b.2)

theorem ripple_eq (x y z : BitVec d) :
    ripple x y z (clear d) = (z ^^^ (x+y),clear d,13*d) := by
  simp only [ripple,copy_eq,forward_eq,restore,forward_cost]
  rw [show 6*d+d+6*d = 13*d by omega]

def chainBits : ℕ → ℕ
  | 0 => 0
  | n+1 => chainBits n + 2

theorem chainBits_eq (n : ℕ) : chainBits n = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chainBits,ih,Nat.mul_succ]

end Word
open Word

def addXor (x y z : Residue d) : Residue d :=
  (ripple (.ofFin x) (.ofFin y) (.ofFin z) (clear d)).1.toFin

def addGates (d : ℕ) := (ripple 0 0 0 (clear d)).2.2
def addScratch (d : ℕ) := chainBits d

theorem addXor_eq (x y z : Residue d) : addXor x y z = z ^^^ (x+y) := by
  rw [addXor,ripple_eq]
  simp only [BitVec.toFin_xor,BitVec.toFin_add]

theorem addXor_inv (x y z : Residue d) : addXor x y (addXor x y z) = z := by
  rw [addXor_eq,addXor_eq,resXor_cancel]

theorem addGates_eq (d : ℕ) : addGates d = 13*d := by rw [addGates,ripple_eq]

theorem addScratch_eq (d : ℕ) : addScratch d = 2*d := chainBits_eq d

end Frodo.Security.SeedOnly.UniformGate.Arithmetic
