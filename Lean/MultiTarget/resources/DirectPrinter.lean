import RoutePrintClock

/-! Indexed routines preserve a stack of enclosing loop counters in
addition to the read-only public input. The counter stack affects exact
runtime. Its polynomial majorant is independent of all counter values. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Indexed
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
set_option maxRecDepth 4800
variable {d n : ℕ} {α : Type}

abbrev Ctx (d n : ℕ) := Fin d → Fin n
abbrev Output (d : ℕ) (α : Type) := ∀ n, List Bool → Ctx d n → List α

def frame (i : ℕ) (st : List Bool) := List.replicate i true ++ false :: st

def store : {d : ℕ} → Ctx d n → List Bool → List Bool
  | 0, _, st => st
  | _+1, c, st => frame (c 0).val (store (fun i => c i.succ) st)

@[simp] theorem store_cons (i : Fin n) (c : Ctx d n) (st : List Bool) :
    store (Fin.cons i c) st = frame i.val (store c st) := by
  simp [store]

structure Writer (x : Output d α) where
  State : Type
  finite : Fintype State
  code : Code State α
  start : State
  time : ∀ n, ℕ → Ctx d n → ℕ
  bound : ℕ → ℕ → ℕ
  le : ∀ n k c, time n k c ≤ bound n k
  poly : ∀ {size : ℕ → ℕ}, Poly size → Poly (fun n => bound n (size n))
  correct : ∀ n bs c st, Run code (some start) (home n bs) (stack (store c st))
    none (home n bs) (stack (store c st)) (x n bs c) (time n bs.length c)

namespace Writer
variable {x y : Output d α} (a : Writer x) (b : Writer y)

def congr (h : ∀ n bs c, x n bs c = y n bs c) : Writer y :=
  { a with correct := fun n bs c st => by rw [← h]; exact a.correct n bs c st }

def lift {v : Stream α} (g : Gen v) : Writer (d:=d) (fun n bs _ => v n bs) where
  State := g.State
  finite := g.finite
  code := g.code
  start := g.start
  time n k _ := g.cost n k
  bound := g.cost
  le _ _ _ := le_rfl
  poly h := g.poly h
  correct n bs c st := g.correct n bs (store c st)

def fixed (l : List α) : Writer (d:=d) (fun _ _ _ => l) := lift (Gen.fixed l)

def join : Code (a.State ⊕ b.State) α
  | .inl z => a.code.lift Sum.inl (some (.inr b.start)) z
  | .inr z => b.code.lift Sum.inr none z

def append : Writer (fun n bs c => x n bs c ++ y n bs c) where
  State := a.State ⊕ b.State
  finite := by
    letI := a.finite
    letI := b.finite
    exact inferInstance
  code := join a b
  start := .inl a.start
  time n k c := a.time n k c + b.time n k c
  bound n k := a.bound n k + b.bound n k
  le n k c := Nat.add_le_add (a.le n k c) (b.le n k c)
  poly h := (a.poly h).add (b.poly h)
  correct n bs c st := by
    have hl := (a.correct n bs c st).lift (join a b) Sum.inl (some (.inr b.start)) (fun _ => rfl)
    have hr := (b.correct n bs c st).lift (join a b) Sum.inr none (fun _ => rfl)
    exact hl.trans hr

def close {z : Output 0 α} (g : Writer z) : Gen (fun n bs => z n bs Fin.elim0) where
  State := g.State
  finite := g.finite
  code := g.code
  start := g.start
  cost n k := g.time n k Fin.elim0
  poly h := (g.poly h).of_le (fun n => g.le n _ _)
  correct n bs st := g.correct n bs Fin.elim0 st

end Writer
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Indexed
