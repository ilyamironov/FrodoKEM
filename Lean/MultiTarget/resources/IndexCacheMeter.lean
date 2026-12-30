import IndexCache

/-! Run the same adaptive source with the dictionary counters attached to
its returned bit. The path field is a proof and disappears at runtime.
Private sampling and challenge handling use the same oracle interface. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Games OracleComp Figure5ResidualCPA
open scoped Classical
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 640000
open private Figure5ResidualCPA.sample Figure5ResidualCPA.ask from SecurityProofs.Figure5.ResidualCPA
variable {O M C : Type} {u : ℕ}

structure Counted (a : Lazy.Tree O u M C) (t : Trie O) where
  value : Bool
  steps : ℕ
  bits : ℕ
  fresh : ℕ
  work : ℕ
  allocations : ℕ
  path : Path a t steps bits fresh work allocations

def metered [Fintype O] [Nonempty O] :
    (a : Lazy.Tree O u M C) → (t : Trie O) → Result u M C (Counted a t)
  | .done v, t => pure ⟨v,0,0,0,1,0,.done v t⟩
  | @Lazy.Tree.draw _ _ _ _ X _ _ k, t =>
      Figure5ResidualCPA.sample (Games.uniform X) >>= fun z =>
        (fun r => ⟨r.value,r.steps+1,r.bits,r.fresh,r.work+1,r.allocations,.draw z r.path⟩) <$>
          metered (k z) t
  | .challenge i m n k, t =>
      Figure5ResidualCPA.ask i m n >>= fun c =>
        (fun r => ⟨r.value,r.steps+1,r.bits,r.fresh,r.work+1,r.allocations,
          .challenge i m n c r.path⟩) <$> metered (k c) t
  | .read x k, t =>
    match e : (t.fetch x).1 with
    | some y =>
      (fun r => ⟨r.value,r.steps+1,r.bits+x.length,r.fresh,r.work+1+(t.fetch x).2,r.allocations,
        .hit x y e r.path⟩) <$> metered (k y) t
    | none => Figure5ResidualCPA.sample (Games.uniform O) >>= fun y =>
      (fun r => ⟨r.value,r.steps+1,r.bits+x.length,r.fresh+1,r.work+1+(t.fetch x).2+(t.insert x y).2,
        r.allocations+(x.length+1),.miss x y e r.path⟩) <$> metered (k y) (t.insert x y).1

theorem erase_metered [Fintype O] [Nonempty O] (a : Lazy.Tree O u M C) (t : Trie O) :
    Counted.value <$> metered a t = run a t := by
  induction a generalizing t with
  | done => simp [metered,run]
  | draw X k ih | challenge _ _ _ k ih =>
    simp only [metered,run,map_bind,Functor.map_map,ih]
  | read x k ih =>
    rw [metered,run]
    split <;> simp_all only [map_bind,Functor.map_map]

theorem Counted.bound [Fintype O] [Fintype C] {a : Lazy.Tree O u M C} {t : Trie O}
    (r : Counted a t) {n : ℕ} (h : Lazy.Bound a n) :
    r.steps ≤ n ∧ r.bits ≤ keyWidth a*n ∧ r.fresh ≤ n ∧
    r.work ≤ (3*keyWidth a+3)*n+1 ∧ r.allocations ≤ (keyWidth a+1)*n :=
  checked a t n (keyWidth a) h (fun _ hx => Finset.le_sup hx) _ _ _ _ _ r.path

theorem metered_run [Fintype O] [Nonempty O] [Fintype C] (a : Lazy.Tree O u M C)
    {n : ℕ} (h : Lazy.Bound a n) :
    (Counted.value <$> metered a .empty) = Lazy.run a [] ∧
    ∀ r : Counted a .empty, r.steps ≤ n ∧ r.bits ≤ keyWidth a*n ∧ r.fresh ≤ n ∧
      r.work ≤ (3*keyWidth a+3)*n+1 ∧ r.allocations ≤ (keyWidth a+1)*n :=
  ⟨(erase_metered a .empty).trans (run_eq a), fun r => r.bound h⟩

end
end Frodo.Security.Figure5Matching.Resources.Indexed
