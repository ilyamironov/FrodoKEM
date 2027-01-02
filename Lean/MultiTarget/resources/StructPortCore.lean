import StructPortLinear
import StructPortSwap

/-! Two unconditional queries suffice for an in-place controlled XOR.
The disabled branch performs the same XOR twice. The enabled branch
conjugates those calls by two different response permutations. No
ancilla is needed. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind QROM
open Frodo.KEM (Profile)
open PrivateCoins Assembly MatrixOracle.Fetch
open scoped Classical
noncomputable section
set_option maxHeartbeats 440000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n : ℕ} {h : Tape p} {T : Table p} {A : Type}
    (e : Header p ≃ A × Bits n) (wide : 2 ≤ n) (c : Fin w) (op : Op p w)

def recode (side : Bool) : Equiv.Perm (Header p) :=
  (e.trans ((Equiv.refl A).prodCongr (response wide side))).trans e.symm

def pass (side : Bool) :=
  route c (recode e wide side).symm ++ [op] ++ route c (recode e wide side)

def controlled := pass e wide c op false ++ pass e wide c op true

def Reads (h : Tape p) (T : Table p) (q : A → Bits n) : Prop :=
  ∀ a y u, Pull h T [op] (e.symm (a,y),u) (e.symm (a,wordXor y (q a)),u)

variable {q : A → Bits n}

theorem pass_ok (ask : Reads e op h T q) (side : Bool) (a : A) (y : Bits n) (u : Bits w) :
    Pull h T (pass e wide c op side) (e.symm (a,y),u)
      (e.symm (a,wordXor y (if u c then response wide side (q a) else q a)),u) := by
  let r := recode e wide side
  have start := route_ok (h:=h) (T:=T) c r.symm (e.symm (a,y)) u
  by_cases b : u c = true
  · have fwd (z : Bits n) : r (e.symm (a,z)) = e.symm (a,response wide side z) := by
      simp [r,recode]
    have bwd : r.symm (e.symm (a,y)) = e.symm (a,(response wide side).symm y) := by
      apply r.injective
      rw [Equiv.apply_symm_apply,fwd,Equiv.apply_symm_apply]
    rw [ite_eq_left b,bwd] at start
    have done := (start.next (ask a _ u)).next (route_ok c r _ u)
    rw [ite_eq_left b,fwd,response_xor,Equiv.apply_symm_apply] at done
    rw [ite_eq_left b]
    exact done
  · rw [ite_eq_right b] at start
    have done := (start.next (ask a _ u)).next (route_ok c r _ u)
    rw [ite_eq_right b] at done ⊢
    exact done

theorem controlled_ok (ask : Reads e op h T q) (a : A) (y : Bits n) (u : Bits w) :
    Pull h T (controlled e wide c op) (e.symm (a,y),u)
      (e.symm (a,if u c then wordXor y (q a) else y),u) := by
  have both := (pass_ok e wide c op ask false a y u).next (pass_ok e wide c op ask true a _ u)
  cases b : u c <;> simpa only [b,Bool.false_eq_true,ite_false,ite_true,
    response_sum,wordXor_cancel,controlled] using both

theorem controlled_length :
    (controlled e wide c op).length = 4 * Fintype.card (Header p) + 2 := by
  simp only [controlled,pass,List.length_append,List.length_cons,List.length_nil,route_length]
  omega

theorem controlled_work (v x y : ℕ) :
    (block (controlled e wide c op)).weighted v x y =
      (4 * Fintype.card (Header p) + 1)*y + 2*op.lower.weighted v x y := by
  have one (s : Bool) : (block (pass e wide c op s)).weighted v x y =
      (2 * Fintype.card (Header p) + 1)*y + op.lower.weighted v x y := by
    let r := recode e wide s
    have a := join_work (route c r.symm) [op] v x y
    have b := join_work (route c r.symm ++ [op]) (route c r) v x y
    rw [route_work,show (block [op]).weighted v x y = op.lower.weighted v x y + y from rfl] at a
    rw [route_work] at b
    unfold pass
    unfold r at a b
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  have d := join_work (pass e wide c op false) (pass e wide c op true) v x y
  rw [one,one,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at d
  unfold controlled
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.StructPort
