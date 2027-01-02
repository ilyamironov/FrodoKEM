import BitPrefixCopy
import Batteries.Tactic.OpenPrivate

/-! A positive user count even at unary index zero. Prime the work tape
with one mark, then run the same prefix copier with no further changes. -/
namespace Frodo.Security.Simulation.UniformCircuit.PrefixCopy.Succ
open private PrefixCopy.ready PrefixCopy.skip PrefixCopy.rows PrefixCopy.write from BitPrefixCopy

private def prime (m : Machine Bool) : Machine Bool where
  states := m.states+1
  start := 0
  delta q b c :=
    Fin.cases ⟨some m.start.succ,.stay,.right,some true,none⟩ (fun i =>
      let a := m.delta i b c
      ⟨a.next.map Fin.succ,a.input,a.work,a.write,a.emit⟩) q

private def lifted (m : Machine Bool) (x : Config m.states Bool) :
    Config (prime m).states Bool :=
  ⟨x.state.map Fin.succ,x.input,x.work,x.rev⟩

private theorem step (m : Machine Bool) (x : Config m.states Bool) :
    (prime m).step (lifted m x) = lifted m (m.step x) := by
  rcases x with ⟨_|q,t,w,r⟩ <;> simp [Machine.step,lifted,prime]

private theorem run (m : Machine Bool) (x : Config m.states Bool) (t : ℕ) :
    (prime m).fromConfig t (lifted m x) = lifted m (m.fromConfig t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Machine.fromConfig,Machine.fromConfig,step,ih]

variable (k : ℕ) (ys : List Bool)
def machine := prime (PrefixCopy.machine k ys)
def time (n : ℕ) := PrefixCopy.time k ys (n+1)

theorem states : (machine k ys).states = k+ys.length+4 := rfl

theorem time_poly : Poly (time k ys) :=
  (((Poly.const _).mul (Poly.size.add (Poly.const 1))).add (Poly.const _)).add (Poly.const _)

theorem space (n a : ℕ) :
    (machine k ys).space n a (time k ys n) =
      (3*n + 3*a + k + ys.length + 14) + 8*time k ys n := by
  unfold Machine.space symbolWidth
  rw [states,Fintype.card_bool,show Nat.clog 2 2 = 1 by decide]
  omega

theorem emits (n : ℕ) (xs rest : List Bool) (len : xs.length = (n+1)*k) :
    (machine k ys).emits n (xs ++ rest) (time k ys n) (xs ++ ys) := by
  let m := PrefixCopy.machine k ys
  have init : (prime m).step ((prime m).init n (xs ++ rest)) =
      lifted m (PrefixCopy.ready k ys n 1 (xs ++ rest) []) := by
    cases n <;> rfl
  obtain ⟨l,h⟩ := PrefixCopy.skip k ys n 1 (xs ++ rest) []
  rw [Nat.add_comm 1 n] at h
  obtain ⟨t,w,hr⟩ := PrefixCopy.rows k ys (n+1) xs rest l [] [] len
  have hw := PrefixCopy.write k ys [] ys rfl t w (xs.reverse ++ [])
  rw [List.length_nil] at hw
  have clk : time k ys n = (n+1 + ((n+1)*(k+1)+1) + (ys.length+1))+1 := by
    unfold time PrefixCopy.time
    rw [Nat.mul_comm (k+2),Nat.mul_add (n+1) k 2,Nat.mul_add (n+1) k 1]; omega
  change (prime m).emits _ _ _ _
  rw [Machine.emits,Machine.run,clk,Machine.fromConfig,init,run,Machine.from_add,
    m.from_add _ (n+1) ((n+1)*(k+1)+1)]
  unfold m
  rw [h,hr,hw]
  simp [lifted,Config.output]
  rfl

end Frodo.Security.Simulation.UniformCircuit.PrefixCopy.Succ
