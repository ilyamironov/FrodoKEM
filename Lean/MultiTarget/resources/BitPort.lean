import BitLinear
import StructPortCore
import UniformTariff

/-! In-place controlled queries on the existing two ports. Only
response wires are recoded. No observations or clean answer assumptions.
Each cross-coordinate XOR is a Toffoli with the work enable as one control. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind QROM
open Frodo.KEM (Profile)
open PrivateCoins Assembly MatrixOracle.Fetch
open scoped Classical
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7600
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n : ℕ} {h : Tape p} {T : Table p} {A : Type}

structure Router (e : Header p ≃ A × Bits n) where
  pin : Fin n ↪ ReplyPin p
  read : ∀ a y i, ReplyPin.get (e.symm (a,y)) (pin i) = y i
  flip : ∀ a y i, ReplyPin.toggle (pin i) (e.symm (a,y)) = e.symm (a,Local.flip i y)

namespace Router
open BitLinear
variable {e : Header p ≃ A × Bits n} (f : Router e) (c : Fin w) (op : Op p w)
variable {q : A → Bits n}

def circuit (l : Path n) : List (Op p w) :=
  l.map fun x => .drive (some (f.pin x.1)) (f.pin x.2) c

theorem step (s : Step n) (a : A) (y : Bits n) (u : Bits w) :
    Pull h T (f.circuit c [s]) (e.symm (a,y),u)
      (e.symm (a,if u c then act s y else y),u) := by
  let src := some (f.pin s.1)
  let dst := f.pin s.2
  have changeRow : ReplyPin.drive src dst (e.symm (a,y)) (u c) =
      e.symm (a,if u c then act s y else y) := by
    have row : act s y =
        if s.1 ≠ s.2 ∧ y s.1 = true then Local.flip s.2 y else y := by
      funext j
      by_cases ne : s.1 ≠ s.2
      · cases v : y s.1 <;> by_cases eq : j = s.2 <;>
          simp [Local.flip,act,ne,eq,v]
      · simp [act,ne]
    rw [ReplyPin.drive,ReplyPin.fire,row]
    by_cases b : u c = true <;> by_cases hj : s.1 = s.2 <;> cases he : y s.1 <;>
      simp [src,dst,b,f.pin.injective.eq_iff,f.read,f.flip,hj,he]
  rw [← changeRow]
  intro ψ
  change ψ (ReplyPin.drive src dst (ReplyPin.drive src dst _ (u c)) (u c),u) = _
  rw [ReplyPin.drive_twice]

theorem circuit_ok (l : Path n) (a : A) (y : Bits n) (u : Bits w) :
    Pull h T (f.circuit c l) (e.symm (a,y),u)
      (e.symm (a,if u c then BitLinear.run l y else y),u) := by
  induction l generalizing y with
  | nil => rw [run_nil,ite_self]; intro ψ; rfl
  | cons s l ih =>
    have r := (step (h:=h) (T:=T) f c s a y u).next (ih _)
    cases b : u c <;> simpa only [b,Bool.false_eq_true,ite_false,ite_true,run_cons,circuit,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append] using r

def sweep (l : Path n) := f.circuit c l.reverse ++ [op] ++ f.circuit c l

def controlled := f.sweep c op (network false n) ++ f.sweep c op (network true n)

theorem sweep_ok (ask : Reads e op h T q) (l : Path n) (a : A) (y : Bits n) (u : Bits w) :
    Pull h T (f.sweep c op l) (e.symm (a,y),u)
      (e.symm (a,wordXor y (if u c then BitLinear.run l (q a) else q a)),u) := by
  have done := ((f.circuit_ok (h:=h) (T:=T) c l.reverse a y u).next
    (ask a _ u)).next (f.circuit_ok c l a _ u)
  have back : BitLinear.run l (BitLinear.run l.reverse y) = y := by
    simpa only [List.reverse_reverse] using BitLinear.reverse l.reverse y
  have lin (x z : Bits n) : BitLinear.run l (wordXor x z) =
      wordXor (BitLinear.run l x) (BitLinear.run l z) := linear l x z
  cases b : u c <;> simpa only [sweep,b,Bool.false_eq_true,ite_false,ite_true,lin,back] using done

theorem checked (wide : 2 ≤ n) (ask : Reads e op h T q) (a : A) (y : Bits n) (u : Bits w) :
    Pull h T (f.controlled c op) (e.symm (a,y),u)
      (e.symm (a,if u c then wordXor y (q a) else y),u) := by
  have done := (f.sweep_ok c op ask (network false n) a y u).next
    (f.sweep_ok c op ask (network true n) a _ u)
  have sum : wordXor (wordXor y (BitLinear.run (network false n) (q a)))
      (BitLinear.run (network true n) (q a)) = wordXor y (q a) := by
    funext j
    have hj := congrFun (good n wide (q a)) j
    change (_ ^^ _) = q a j at hj
    simp only [wordXor,Bool.xor_assoc,hj]
  cases b : u c <;> simpa only [controlled,b,Bool.false_eq_true,ite_false,ite_true,
    sum,wordXor_cancel] using done

theorem parsed (wide : 2 ≤ n) (ask : Reads e op h T q)
    (ψ : State (Register p w)) (r : Header p) (u : Bits w) :
    gate h T (block (f.controlled c op)) ψ (r,u) =
      if u c then gate h T op.lower ψ (r,u) else ψ (r,u) := by
  obtain ⟨⟨a,y⟩,rfl⟩ := e.symm.surjective r
  by_cases b : u c = true
  · have both := f.checked c op wide ask a (wordXor y (q a)) u ψ
    have ref := ask a (wordXor y (q a)) u ψ
    rw [ite_eq_left b,wordXor_cancel] at both
    rw [wordXor_cancel] at ref
    rw [ite_eq_left b]
    exact both.trans ref.symm
  · have both := f.checked c op wide ask a y u ψ
    rw [ite_eq_right b] at both ⊢
    exact both

theorem length (wide : 2 ≤ n) :
    (f.controlled c op).length = BitLinear.gates n + 2 := by
  simp only [controlled,sweep,circuit,List.length_append,List.length_map,List.length_reverse,
    List.length_singleton]
  have b := BitLinear.count n wide
  omega

theorem physical (wide : 2 ≤ n) (q : ℕ) :
    blockPhysical q (f.controlled c op) = BitLinear.gates n + 2 * op.physical q + 1 := by
  have row (l : Path n) : ((f.circuit c l).map (Op.physical q)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      change 1 + ((f.circuit c l).map (Op.physical q)).sum = _
      rw [ih,List.length_cons,Nat.add_comm]
  simp only [blockPhysical,controlled,sweep,List.map_append,List.sum_append,row,
    List.length_reverse,List.map_singleton,List.sum_singleton]
  have b := BitLinear.count n wide
  omega

theorem charge (wide : 2 ≤ n) (v x y : ℕ) :
    (block (f.controlled c op)).weighted v x y =
      (BitLinear.gates n + 1)*y + 2*op.lower.weighted v x y := by
  have row (l : Path n) : (block (f.circuit c l)).weighted v x y = l.length*y+y := by
    induction l with
    | nil => simp; rfl
    | cons s l ih =>
      change y + (block (f.circuit c l)).weighted v x y = _
      rw [ih,List.length_cons,Nat.succ_mul]; ring
  have rate (l : Path n) : (block (f.sweep c op l)).weighted v x y =
      (2*l.length+1)*y + op.lower.weighted v x y := by
    have a := join_work (f.circuit c l.reverse) [op] v x y
    have b := join_work (f.circuit c l.reverse ++ [op]) (f.circuit c l) v x y
    rw [row,List.length_reverse,show (block [op]).weighted v x y =
      op.lower.weighted v x y + y from rfl] at a
    rw [row] at b
    unfold sweep
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  have j := join_work (f.sweep c op (network false n)) (f.sweep c op (network true n)) v x y
  rw [rate,rate] at j
  unfold controlled
  rw [← BitLinear.count n wide]
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at j ⊢
  omega

end Router
end
end Frodo.Security.SeedOnly.UniformGate.StructPort
