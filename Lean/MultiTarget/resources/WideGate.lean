import WideLocal
import UniformAdjoint

/-! Work-wire translation with a fixed clean suffix. Ordinary gates
keep their original arity. Literal tests and swaps use linear-size
circuits. The restriction of the adjoint is the adjoint restriction. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

def one : Local (Header p) n → Routed.Ops p (span p n)
  | .read v i => testGate v i
  | .swap u v i => swapGate u v i
  | g => [.localGate (Placement.wire (pin p n) g)]

variable (h : Tape p) (T : Table p)

theorem one_ok (g : Local (Header p) n) : Along store g.run (gate h T (block (one g))) := by
  cases g with
  | read => exact compare_ok h T _ _
  | swap => exact exchange_ok h T _ _ _
  | had | t | tdg => exact on_wire _ _
  | x => exact toggle _ (fun _ => true) (fun _ => true) (by intros; rfl) (by intros; rfl) (fun _ => rfl)
  | cx c i =>
    change Along store (Local.cx c i).run (Local.cx (pin p n c) (pin p n i)).run
    by_cases ok : c ≠ i
    · simp only [Local.run,dite_eq_left ok,dite_eq_left ((pin p n).injective.ne ok)]
      exact toggle _ _ _ _ _ (fun x => read x c)
    · simp only [show c = i by tauto,Local.run,ne_eq,not_true_eq_false]
      exact fun _ _ eq => eq
  | ccx a b i =>
    change Along store (Local.ccx a b i).run (Local.ccx (pin p n a) (pin p n b) (pin p n i)).run
    have apart : (pin p n a ≠ pin p n i ∧ pin p n b ≠ pin p n i ∧ pin p n a ≠ pin p n b) ↔
        (a ≠ i ∧ b ≠ i ∧ a ≠ b) := by simp only [ne_eq,(pin p n).injective.eq_iff]
    by_cases ok : a ≠ i ∧ b ≠ i ∧ a ≠ b
    · simp only [Local.run,dite_eq_left ok,dite_eq_left (apart.mpr ok)]
      apply toggle
      intro x
      simp only [read]
    · simp only [Local.run,dite_eq_right ok,dite_eq_right (mt apart.mp ok)]
      exact fun _ _ eq => eq

def localPart : Op p n → Routed.Ops p (span p n)
  | .localGate g => one g
  | g => [Placement.op (pin p n) g]

def emit (xs : List (Op p n)) := xs.flatMap localPart

def IsLocal (xs : List (Op p n)) := ∀ g ∈ xs, ∃ l, g = Op.localGate l

theorem along (xs : List (Op p n)) (ok : IsLocal xs) :
    Along store (gate h T (block xs)) (gate h T (block (emit xs))) := by
  induction xs with
  | nil => exact fun _ _ eq => eq
  | cons g xs ih =>
    obtain ⟨l,rfl⟩ := ok g List.mem_cons_self
    rw [emit,List.flatMap_cons,localPart,← emit,concat_gate]
    exact (one_ok h T l).then_gate (ih (fun g hg => ok g (List.mem_cons_of_mem _ hg)))

theorem inverse {I K : Type} [Fintype I] [Fintype K] {f : I → K} {U : Unitary I} {V : Unitary K}
    (ok : Along f U V) : Along f U.symm V.symm := by
  intro s t ht
  let r : State I := WithLp.toLp 2 (fun x => V.symm t (f x))
  have agree := ok r (V.symm t) (fun _ => rfl)
  rw [LinearIsometryEquiv.apply_symm_apply] at agree
  have e : s = U r := by ext i; exact (ht i).symm.trans (agree i)
  rw [e,LinearIsometryEquiv.symm_apply_apply]
  exact fun _ => rfl

theorem reverse (xs : List (Op p n)) (ok : IsLocal xs) :
    Along store (gate h T (block (daggerBlock xs))) (gate h T (block (daggerBlock (emit xs)))) := by
  rw [dagger_run,dagger_run]
  exact inverse (along h T xs ok)

end
end Frodo.Security.SeedOnly.UniformGate.Wide
