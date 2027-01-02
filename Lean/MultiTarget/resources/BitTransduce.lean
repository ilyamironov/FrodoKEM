import UniformMachine
import Mathlib.Logic.Equiv.Fin.Basic

/-! Uniform binary output for any fixed-width encoding. Keep both heads
on the original cells while the counter selects an output bit. Then
perform the source transition once. Only its state and the bit counter
are stored in the finite control. The output symbol is never latched. -/
namespace Frodo.Security.Simulation.UniformCircuit.Serial.Expand

variable {α : Type} [Fintype α] (width : ℕ) (enc : α → List Bool)
    (length : ∀ x, (enc x).length = width) (m : Machine α)

def digits (a : Action m.states α) : List Bool := a.emit.toList.flatMap enc

def delta (z : Fin m.states × Fin (width+1)) (b c : Option Bool) :
    Action (m.states * (width+1)) Bool :=
  let a := m.delta z.1 b c
  if h : z.2.val < width then
    ⟨some (finProdFinEquiv (z.1,⟨z.2.val+1,Nat.succ_lt_succ h⟩)), .stay, .stay, c,
      (digits enc m a)[z.2.val]?⟩
  else
    ⟨a.next.map (fun q => finProdFinEquiv (q,0)),a.input,a.work,a.write,none⟩

def machine : Machine Bool where
  states := m.states * (width+1)
  start := finProdFinEquiv (m.start,0)
  delta q := delta width enc m (finProdFinEquiv.symm q)

def align (x : Config m.states α) : Config (machine width enc m).states Bool :=
  ⟨x.state.map (fun q => finProdFinEquiv (q,0)),x.input,x.work,
    x.rev.flatMap (List.reverse ∘ enc)⟩

private def phase (q : Fin m.states) (x y : Tape) (r : List α) (i : Fin (width+1)) :
    Config (machine width enc m).states Bool :=
  ⟨some (finProdFinEquiv (q,i)),x,y,
    ((digits enc m (m.delta q x.head y.head)).take i.val).reverse ++
      r.flatMap (List.reverse ∘ enc)⟩

private theorem prefix_step (ds bs : List Bool) (i : ℕ) :
    ds[i]?.toList ++ ((ds.take i).reverse ++ bs) =
    (ds.take (i+1)).reverse ++ bs := by
  by_cases h : i < ds.length
  · rw [List.take_succ_eq_append_getElem h,List.getElem?_eq_getElem h]
    rw [List.reverse_append,List.reverse_singleton,List.append_assoc]
    rfl
  · rw [List.take_of_length_le (by omega : ds.length ≤ i+1),
      List.take_of_length_le (by omega : ds.length ≤ i),List.getElem?_eq_none (by omega)]
    rfl

private theorem advance (q : Fin m.states) (x y : Tape) (r : List α)
    (i : ℕ) (h : i < width) :
    (machine width enc m).step (phase width enc m q x y r ⟨i,by omega⟩) =
      phase width enc m q x y r ⟨i+1,Nat.succ_lt_succ h⟩ := by
  simp only [Machine.step,phase,machine,Equiv.symm_apply_apply,delta,dite_eq_left h,
    Tape.move,prefix_step]

private theorem through (q : Fin m.states) (x y : Tape) (r : List α)
    (i : ℕ) (h : i ≤ width) :
    (machine width enc m).fromConfig i
      (align width enc m ⟨some q,x,y,r⟩) =
      phase width enc m q x y r ⟨i,Nat.lt_succ_of_le h⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Machine.from_add,ih (by omega)]
    exact advance width enc m q x y r i h

include length in
private theorem last_output (a : Action m.states α) (r : List α) :
    ((digits enc m a).take width).reverse ++ r.flatMap (List.reverse ∘ enc) =
      (a.emit.toList ++ r).flatMap (List.reverse ∘ enc) := by
  unfold digits
  cases a.emit <;> simp [length]

include length in
private theorem finish (q : Fin m.states) (x y : Tape) (r : List α) :
    (machine width enc m).step
        (phase width enc m q x y r ⟨width,Nat.lt_succ_self _⟩) =
      align width enc m (m.step ⟨some q,x,y,r⟩) := by
  simp only [Machine.step,phase,align,machine,Equiv.symm_apply_apply,delta,
    dite_eq_right (Nat.lt_irrefl width),Option.toList_none,List.nil_append,
    last_output width enc length m]

include length in
theorem transition (x : Config m.states α) :
    (machine width enc m).fromConfig (width+1) (align width enc m x) =
      align width enc m (m.step x) := by
  rcases x with ⟨_|q,a,b,r⟩
  · exact Machine.halted _ rfl _
  rw [Machine.from_add,through width enc m q a b r width le_rfl]
  exact finish width enc length m q a b r

include length in
theorem from_config (k : ℕ) (x : Config m.states α) :
    (machine width enc m).fromConfig ((width+1)*k) (align width enc m x) =
      align width enc m (m.fromConfig k x) := by
  induction k generalizing x with
  | zero => simp [Machine.fromConfig]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,Machine.from_add,transition width enc length,
      ih,Machine.fromConfig]

include length in
theorem run (n : ℕ) (xs : List Bool) (k : ℕ) :
    (machine width enc m).run n xs ((width+1)*k) =
      align width enc m (m.run n xs k) :=
  from_config width enc length m _ (m.init n xs)

theorem aligned_output (x : Config m.states α) :
    (align width enc m x).output = x.output.flatMap enc := by
  simp only [align,Config.output,List.reverse_flatMap,Function.comp_def,List.reverse_reverse]

include length in
theorem emits (n : ℕ) (xs : List Bool) (k : ℕ) (ys : List α) (h : m.emits n xs k ys) :
    (machine width enc m).emits n xs ((width+1)*k) (ys.flatMap enc) := by
  rw [Machine.emits,run width enc length,aligned_output,h.2]
  exact ⟨by simp [align,h.1]; rfl,rfl⟩

variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {output : ∀ n, X n → List α}

def uniform (u : Uniform input output) :
    Uniform input (fun n z => (output n z).flatMap enc) where
  machine := machine width enc u.machine
  time n := (width+1)*u.time n
  polynomial := (Poly.const _).mul u.polynomial
  generates n z := emits width enc length u.machine _ _ _ _ (u.generates n z)

theorem uniform_states (u : Uniform input output) :
    (uniform width enc length u).machine.states = u.machine.states*(width+1) := rfl

end Frodo.Security.Simulation.UniformCircuit.Serial.Expand
