import DirectPrinterIterator

/-! Nested loops preserve direct references to outer indices. Their
calculated addresses can include products with any loop bound. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Indexed
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
set_option maxRecDepth 4800
variable {d n : ℕ} {α : Type}


variable {f g : ℕ → ℕ} {v : Value d}

def Count.scale (a : Count v) (b : Iterator f) : Count (fun n c => v n c * f n) where
  write {r} ρ {_} t := by
    apply (b.repeatList (y:=fun n _ (c : Ctx r n) => List.replicate (v n (c ∘ ρ)) t)
      (fun σ => a.write (σ ∘ ρ) t)).congr
    intro n _ c
    rw [← copies_single _ t,← copies_mul,mul_comm,copies_single]

def Iterator.repeater (a : Iterator f) : Repeater f where
  build {_} {x} g :=
    (a.repeatList (y:=fun n bs (_ : Ctx 0 n) => x n bs) fun _ => Writer.lift g).close

namespace Iterator

def linear {m n : ℕ} (i : Fin m) (j : Fin n) : Fin (m*n) :=
  ⟨i.val*n+j.val,(Nat.add_lt_add_left j.prop _).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.prop)⟩

theorem rowMajor {m n : ℕ} (x : Fin (m*n) → List α) :
    (List.ofFn fun i : Fin m => (List.ofFn fun j : Fin n => x (linear i j)).flatten).flatten =
      (List.ofFn x).flatten := by
  rw [List.ofFn_mul x, List.flatten_flatten,List.map_ofFn]
  rfl

def mul (a : Iterator f) (b : Iterator g) : Iterator (fun n => f n * g n) where
  loop {d} {α} {x} build := by
    let row : Body f d α := fun n bs c i =>
      (List.ofFn (fun j : Fin (g n) => x n bs c (linear i j))).flatten
    have part : ∀ {r} (ρ : Fin d → Fin r) (i : Index f r), Count (values i) →
        Writer (fun n bs (c : Ctx r n) => row n bs (c ∘ ρ) (i n c)) := by
      intro r ρ i h
      refine b.loop (x:=fun n bs (c : Ctx r n) j => x n bs (c ∘ ρ) (linear (i n c) j)) ?_
      intro l σ j k
      exact build (σ ∘ ρ) (fun n c => linear (i n (c ∘ σ)) (j n c)) (((h.rename σ).scale b).add k)
    exact (a.loop (x:=row) part).congr (fun n bs c => rowMajor (x n bs c))

def pow (a : Iterator f) : (k : ℕ) → Iterator (fun n => f n ^ k)
  | 0 => const 1
  | k+1 => (a.pow k).mul a

end Iterator
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Indexed
