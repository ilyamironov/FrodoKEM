import UniformTranslate
namespace Frodo.Security.SeedOnly.UniformGate.Source
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w : ℕ}

namespace Translate
open PrivateCoins Assembly

variable [NeZero u]

/-- Decode only the straight-line language. Other operations reject,
so the compiler cannot silently erase an interactive operation. -/
def next (r : Cursors p w u) : Opcode p → Option (Option (Command w) × Cursors p w u)
  | .home => some (none,{r with target := 0, left := 0, right := 0, user := 0})
  | .target => some (none,{r with target := r.target + 1})
  | .left => some (none,{r with left := r.left + 1})
  | .right => some (none,{r with right := r.right + 1})
  | .user => some (none,{r with user := r.user + 1})
  | .x => some (some (.action (.flip r.target)),r)
  | .cx => some (some (.action (.cx r.left r.target)),r)
  | .ccx => some (some (.action (.ccx r.left r.right r.target)),r)
  | .had => some (some (.action (.had r.target)),r)
  | .t => some (some (.action (.t r.target)),r)
  | .tdg => some (some (.action (.tdg r.target)),r)
  | .expand => some (some .expand,r)
  | .flipBit pos => some (none,{r with latch := Function.update r.latch pos (!(r.latch pos))})
  | .clear => some (none,{r with latch := fun _ => false})
  | .load i => if r.reply i then some (some (.action (.flip r.target)),r) else some (none,r)
  | _ => none

def prepend (T : Table p) (a : Option (Command w)) (k : Act p w u) : Act p w u :=
  match a with
  | none => k
  | some g => .gate (meaning T g) k

theorem step_ok (T : Table p) (k : Cursors p w u → Act p w u)
    (r s : Cursors p w u) (op : Opcode p) (a : Option (Command w))
    (h : next r op = some (a,s)) :
    step T r k op = prepend T a (k s) := by
  cases op <;> simp only [next,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
  all_goals try (obtain ⟨rfl,rfl⟩ := h; rfl)
  split at h <;> rename_i hbit <;> simp only [Option.some.injEq,Prod.mk.injEq] at h <;> obtain ⟨rfl,rfl⟩ := h
  · rw [step,ite_eq_left hbit]
    rfl
  · rw [step,ite_eq_right hbit]
    rfl

def decode : List (Opcode p) → Cursors p w u → Option (List (Command w) × Fin (w+1))
  | [], r => some ([],r.target)
  | op :: xs, r =>
    if r.skip then decode xs {r with skip := false}
    else do
      let (a,s) ← next r op
      let (ys,i) ← decode xs s
      return (a.toList ++ ys,i)

def transcript (T : Table p) (i : Fin (w+1)) : List (Command w) → Act p w u
  | [] => .done (Finset.univ.filter fun z => z.2.2.2 i)
  | a :: ys => .gate (meaning T a) (transcript T i ys)

theorem decode_ok (T : Table p) (xs : List (Opcode p)) (r : Cursors p w u)
    (ys : List (Command w)) (i : Fin (w+1)) (h : decode xs r = some (ys,i)) :
    run T xs r = transcript T i ys ∧ ys.length ≤ xs.length := by
  induction xs generalizing r ys i with
  | nil =>
    simp only [decode,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,le_rfl⟩
  | cons op xs ih =>
    rw [run]
    rw [decode] at h
    split
    · rename_i skip
      rw [ite_eq_left skip] at h
      exact ⟨(ih _ _ _ h).1, Nat.le_succ_of_le (ih _ _ _ h).2⟩
    · rename_i skip
      rw [ite_eq_right skip] at h
      cases hn : next r op with
      | none => simp [hn] at h
      | some pair =>
        obtain ⟨a,s⟩ := pair
        rw [step_ok T _ _ _ _ _ hn]
        cases hd : decode xs s with
        | none => simp [hn,hd] at h
        | some pair =>
          obtain ⟨tail,z⟩ := pair
          simp [hn,hd] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨hr,hlen⟩ := ih _ _ _ hd
          rw [hr]
          cases a
          · exact ⟨rfl,Nat.le_succ_of_le hlen⟩
          · exact ⟨rfl,Nat.succ_le_succ hlen⟩

theorem decoded (T : Table p) (h : Tape p) (xs : List (Opcode p)) (r : Cursors p w u)
    (ys : List (Command w)) (i : Fin (w+1)) (d : decode xs r = some (ys,i)) :
    run T xs r = transcript T i ys ∧
    BasisGate (layout (reorder p w)) (eval T ys) (gate h T (block (ys.map (emit p)))) ∧
    (block (ys.map (emit p))).leaves ≤ xs.length + 1 ∧
    (∀ x, reorder p w x ∈ probeBit p (Fin.natAdd (spill p) i) ↔ x.2.2.2 i = true) := by
  have a := decode_ok T xs r ys i d
  refine ⟨a.1,compile h T ys,?_,probe i⟩
  rw [block_size,List.length_map]
  exact Nat.succ_le_succ a.2
end Translate
end
end Frodo.Security.SeedOnly.UniformGate.Source
