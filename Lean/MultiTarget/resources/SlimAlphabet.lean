import UniformMachine
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! A transition table has at most nine possible head readings per
state. Restrict the output alphabet to the letters of this table,
keeping the same transitions, tapes and stopping time. -/
namespace Frodo.Security.Simulation.UniformCircuit.Machine
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] (m : Machine α)

def Letter := {a : α // ∃ s i w, (m.delta s i w).emit = some a}

private abbrev Emitting :=
  {t : Fin m.states × Option Bool × Option Bool // (m.delta t.1 t.2.1 t.2.2).emit.isSome}

private def letterOf (t : m.Emitting) : m.Letter :=
  ⟨(m.delta t.val.1 t.val.2.1 t.val.2.2).emit.get t.property,
    t.val.1,t.val.2.1,t.val.2.2,(Option.some_get _).symm⟩

private theorem onto : Function.Surjective m.letterOf := by
  rintro ⟨a,s,i,w,h⟩
  have e : (m.delta s i w).emit.isSome := by rw [h]; rfl
  exact ⟨⟨(s,i,w),e⟩,Subtype.ext (Option.some.inj ((Option.some_get e).trans h))⟩

/-- Enumerate emitting transitions only, deduplicating their images. -/
instance : Fintype m.Letter := Fintype.ofSurjective m.letterOf m.onto

theorem card_letter : Fintype.card m.Letter ≤ 9*m.states := by
  refine (Fintype.card_le_of_surjective m.letterOf m.onto).trans ?_
  refine (Fintype.card_le_of_injective (fun t : m.Emitting => t.val) Subtype.val_injective).trans ?_
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_bool]
  exact (Nat.mul_comm _ _).le

private def letterAt (s : Fin m.states) (i w : Option Bool) : Option m.Letter :=
  match h : (m.delta s i w).emit with
  | none => none
  | some a => some ⟨a,s,i,w,h⟩

private theorem letterAt_map (s : Fin m.states) (i w : Option Bool) :
    (m.letterAt s i w).toList.map Subtype.val = (m.delta s i w).emit.toList := by
  unfold letterAt
  split <;> rename_i h <;> exact congrArg Option.toList h.symm

def slim : Machine m.Letter where
  states := m.states
  start := m.start
  delta s i w :=
    let a := m.delta s i w
    ⟨a.next,a.input,a.work,a.write,m.letterAt s i w⟩

@[simp] theorem slim_states : m.slim.states = m.states := rfl

def restore (c : Config m.slim.states m.Letter) : Config m.states α :=
  ⟨c.state,c.input,c.work,c.rev.map Subtype.val⟩

theorem restore_step (c : Config m.slim.states m.Letter) :
    m.restore (m.slim.step c) = m.step (m.restore c) := by
  rcases c with ⟨s,i,w,r⟩
  cases s <;> simp only [restore,step,slim]
  erw [List.map_append,m.letterAt_map]

theorem restore_fromConfig (t : ℕ) (c : Config m.slim.states m.Letter) :
    m.restore (m.slim.fromConfig t c) = m.fromConfig t (m.restore c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => rw [fromConfig,ih,restore_step,fromConfig]

theorem restore_run (n : ℕ) (input : List Bool) (t : ℕ) :
    m.restore (m.slim.run n input t) = m.run n input t := by
  rw [run,restore_fromConfig]
  rfl

theorem slim_state (n : ℕ) (input : List Bool) (t : ℕ) :
    (m.slim.run n input t).state = (m.run n input t).state :=
  congrArg Config.state (m.restore_run n input t)

theorem slim_output (n : ℕ) (input : List Bool) (t : ℕ) :
    (m.slim.run n input t).output.map Subtype.val = (m.run n input t).output := by
  rw [← m.restore_run n input t]
  exact List.map_reverse ..

theorem slim_length (n : ℕ) (input : List Bool) (t : ℕ) :
    (m.slim.run n input t).output.length = (m.run n input t).output.length := by
  rw [← m.slim_output n input t]
  exact (List.length_map Subtype.val).symm

theorem slim_emits {n t : ℕ} {input : List Bool} {xs : List α} (h : m.emits n input t xs) :
    ∃ ys, m.slim.emits n input t ys ∧ ys.map Subtype.val = xs :=
  ⟨_,⟨(m.slim_state n input t).trans h.1,rfl⟩,(m.slim_output n input t).trans h.2⟩

theorem slim_width : symbolWidth m.Letter ≤ symbolWidth α := by
  apply Nat.clog_le_of_le_pow
  exact (Fintype.card_le_of_injective (fun a : m.Letter => a.val)
    (fun _ _ h => Subtype.ext h)).trans (symbol_capacity α)

theorem slim_space (n size t : ℕ) : m.slim.space n size t ≤ m.space n size t :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ m.slim_width)) _

theorem slim_run_space (n : ℕ) (input : List Bool) (t : ℕ) :
    (m.slim.run n input t).space ≤ (m.run n input t).space := by
  rw [← m.restore_run n input t]
  unfold Config.space restore
  dsimp only
  erw [List.length_map]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ m.slim_width)) _

end
end Frodo.Security.Simulation.UniformCircuit.Machine
