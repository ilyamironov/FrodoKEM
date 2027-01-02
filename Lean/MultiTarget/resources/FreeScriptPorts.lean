import FreeScript
import SynthIndexed
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical.HeaderGate
open Coherent.Synth (Hardware dummy)
variable {p : Profile} {R I K : Type} [Fintype R] [Fintype I] [Fintype K]

namespace Indexed
variable {n m : ℕ}

/-- Split off the excess public work bits. All instances of a source
family can now use the same selector register, even where the live
history depth is computed from the supplied packet. -/
def cut (m n : ℕ) (h : n ≤ m) : Bits m ≃ Bits n × Bits (m-n) :=
  (Equiv.cast (congrArg Bits (Nat.add_sub_of_le h).symm)).trans UniformGate.concat.symm

theorem cut_zero (m n : ℕ) (h : n ≤ m) :
    cut m n h (fun _ => false) = (fun _ => false,fun _ => false) := by
  have eq : ∀ a b : ℕ, ∀ e : a = b,
      Equiv.cast (congrArg Bits e) (fun _ => false) = (fun _ => false) := by
    rintro _ _ rfl
    rfl
  rw [cut,Equiv.trans_apply,eq _ _ (Nat.add_sub_of_le h).symm]
  rfl

def route (p : Profile) (R I : Type) (h : n ≤ m) :
    Register p m × R × FreeDetect.Port p × I ≃
    Bits (m-n) × R × FreeDetect.Port p × Register p n × I where
  toFun
    | ((a,b),r,t,i) => let d := cut m n h b
                       (d.2,r,t,(a,d.1),i)
  invFun
    | (w,r,t,(a,b),i) => ((a,(cut m n h).symm (b,w)),r,t,i)
  left_inv := by rintro ⟨⟨a,b⟩,r,t,i⟩; simp
  right_inv := by rintro ⟨w,r,t,⟨a,b⟩,i⟩; simp

def lift (R : Type) [Fintype R] (h : n ≤ m) (V : Unitary (Register p n × I)) :
    Unitary (Register p m × R × FreeDetect.Port p × I) :=
  SynthReader.Ports.wrap (route p R I h) (act fun _ => act fun _ => act fun _ => V)

theorem lift_ok (R : Type) [Fintype R] (h : n ≤ m)
    {U : Unitary I} {V : Unitary (Register p n × I)}
    (ok : Along (Prod.mk (initial p n)) U V) :
    Along (Prod.mk (initial p m)) (act fun _ : R => act fun _ : FreeDetect.Port p => U)
      (lift R h V) := by
  apply SynthReader.Ports.relocate
  have eq : (fun x : R × FreeDetect.Port p × I => route p R I h (initial p m,x)) =
      fun x => ((fun _ : Fin (m-n) => false),x.1,x.2.1,initial p n,x.2.2) := by
    funext x
    simp only [route,Equiv.coe_fn_mk,initial,cut_zero]
  rw [eq]
  exact chain (SynthReader.Ports.blocked (SynthReader.Ports.blocked ok (FreeDetect.Port p)) R)
    (passive _ _)

structure Same (e : I → K) (a : Program p I) (b : Program p K) : Prop where
  weight : ∀ v x y, b.weighted v x y = a.weighted v x y
  link : ∀ h T, Along e (Assembly.gate h T a) (Assembly.gate h T b)

variable {e : I → K}

theorem Same.pair {a c : Program p I} {b d : Program p K} (s : Same e a b) (r : Same e c d) :
    Same e (.seq a c) (.seq b d) :=
  ⟨fun v x y => congrArg₂ Nat.add (s.weight v x y) (r.weight v x y),
    fun h T => (s.link h T).then_gate (r.link h T)⟩

theorem Same.reserve (a : Program p I) (r : R) :
    Same (Prod.mk r) a (a.reserve R) :=
  ⟨a.weighted_reserve R,extra_ok a r⟩

theorem Same.lifted (R : Type) [Fintype R] (h : n ≤ m)
    {U : Unitary I} {V : Unitary (Register p n × I)}
    (ok : Along (Prod.mk (initial p n)) U V) :
    Same (Prod.mk (initial p m)) (publicPart R (.fixed U)) (.block (.fixed (lift R h V))) :=
  ⟨fun _ _ _ => rfl,fun _ _ => lift_ok R h ok⟩

theorem Same.pass (f : ℕ → Program p I) (g : ℕ → Program p K) (n : ℕ)
    (ok : ∀ i, i < n → Same e (f i) (g i)) : Same e (cascade f n) (cascade g n) := by
  induction n generalizing f g with
  | zero => exact ⟨fun _ _ _ => rfl,fun _ _ _ _ eq => eq⟩
  | succ n ih =>
    exact (ok 0 (Nat.zero_lt_succ _)).pair (ih _ _ (fun i hi => ok (i+1) (Nat.succ_lt_succ hi)))

end Indexed
end
end Frodo.Security.SeedOnly.UniformGate.Free
