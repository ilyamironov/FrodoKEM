import SynthTransportBasis
import SynthPorts
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]

/-- Changing the layout renames the ports. It does not lower a query to
an opaque local operation or require a single table entry. -/
def moveShared (e : I ≃ K) : Shared.Circuit p I → Shared.Circuit p K
  | .fixed V => .fixed (SynthReader.Ports.wrap e.symm V)
  | @Shared.Circuit.lookup _ _ _ Z _ b a c => .lookup (H:=Z) (b:=b) (e.symm.trans a) c
  | .seq a b => .seq (moveShared e a) (moveShared e b)
  | .inverse a => .inverse (moveShared e a)

def move (e : I ≃ K) : Program p I → Program p K
  | .block a => .block (moveShared e a)
  | @Program.lookup _ _ _ Z _ b a c => .lookup (R:=Z) (w:=b) (e.symm.trans a) c
  | .seq a b => .seq (move e a) (move e b)
  | .inverse a => .inverse (move e a)

theorem moveShared_ok (e : I ≃ K) (a : Shared.Circuit p I) (T : Table p) :
    Along e (a.run T) ((moveShared e a).run T) := by
  induction a with
  | fixed V =>
    exact SynthReader.Ports.relocate e e.symm V V (by
      intro s t he i
      simp only [Equiv.symm_apply_apply] at he
      rw [show t = s by ext j; exact he j]; simp)
  | lookup a c =>
    intro s t he i
    obtain ⟨⟨x,y,r⟩,rfl⟩ := a.symm.surjective i
    exact (Shared.query_apply (e.symm.trans a) c T t x y r).trans
      ((he _).trans (Shared.query_apply a c T s x y r).symm)
  | seq a b ha hb => exact ha.then_gate hb
  | inverse a ha => exact SynthTransport.adjoint ha

theorem move_ok (e : I ≃ K) (a : Program p I) (h : Tape p) (T : Table p) :
    Along e (gate h T a) (gate h T (move e a)) := by
  induction a with
  | block a => exact moveShared_ok e a T
  | lookup a c =>
    intro s t he i
    obtain ⟨⟨x,y,r⟩,rfl⟩ := a.symm.surjective i
    exact (Program.xor_apply (e.symm.trans a) c h t x y r).trans
      ((he _).trans (Program.xor_apply a c h s x y r).symm)
  | seq a b ha hb => exact ha.then_gate hb
  | inverse a ha => exact SynthTransport.adjoint ha

theorem move_calls (e : I ≃ K) (a : Program p I) : (move e a).calls = a.calls := by
  induction a with
  | block | lookup => rfl
  | seq a b ha hb => rw [move,Program.calls,Program.calls,ha,hb]
  | inverse a ha => exact ha

theorem moveShared_cost (e : I ≃ K) (a : Shared.Circuit p I) (x y : ℕ) :
    (moveShared e a).charge x y = a.charge x y := by
  induction a with
  | fixed | lookup => rfl
  | seq a b ha hb => rw [moveShared,Shared.Circuit.charge,Shared.Circuit.charge,ha,hb]
  | inverse a ha => exact ha

theorem chain {i : I → K} {j : K → R} {A : Unitary I} {B : Unitary K} {C : Unitary R}
    (a : Along i A B) (b : Along j B C) : Along (j ∘ i) A C := by
  intro s t he x
  let v : State K := WithLp.toLp 2 fun k => t (j k)
  exact (b v t (fun _ => rfl) (i x)).trans (a s v he x)

variable (Y : Type) [Fintype Y]

def outerSwap (R Y I : Type) : Y × R × I ≃ R × Y × I where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def keep (a : Program p (R × I)) : Program p (R × Y × I) :=
  move (outerSwap R Y I) (a.reserve Y)

theorem keep_ok (a : Program p (R × I)) (h : Tape p) (T : Table p)
    (r : R) (U : Unitary I) (ok : Along (Prod.mk r) U (gate h T a)) :
    Along (Prod.mk r) (act (fun _ : Y => U)) (gate h T (keep Y a)) := by
  have h₁ : Along (fun i : Y × I => (i.1,r,i.2)) (act fun _ => U)
      (gate h T (a.reserve Y)) := by
    rw [Assembly.gate,Program.lower_reserve,Shared.Circuit.reserve_run]
    exact SynthReader.Ports.blocked ok Y
  exact chain (i:=fun x : Y × I => (x.1,r,x.2)) (j:=outerSwap R Y I) h₁ (move_ok (outerSwap R Y I) (a.reserve Y) h T)

theorem keep_calls (a : Program p (R × I)) : (keep Y a).calls = a.calls := by
  rw [keep,move_calls,Program.reserve_calls]

theorem passive (r : R) (U : Unitary I) : Along (Prod.mk r) U (act fun _ : R => U) := by
  intro s t eq x
  change U (WithLp.toLp 2 fun i => t (r,i)) x = U s x
  exact congrArg (fun v => U v x) (by ext i; exact eq i)

theorem spectator (r : R) (a : Shared.Circuit p I) (T : Table p) :
    Along (Prod.mk r) (a.run T) ((a.reserve R).run T) := by
  rw [Shared.Circuit.reserve_run]
  exact passive _ _

end
end Frodo.Security.SeedOnly.UniformGate.Free
