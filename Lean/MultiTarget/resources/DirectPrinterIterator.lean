import DirectPrinterLoop
import DirectPrinterLookup

/-! Polynomial loop bounds. Each call receives both the logical index
and a routine for printing its value inside any deeper loop. Sum loops
run consecutively. Product loops use row-major mixed-radix indices. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Indexed
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
set_option maxRecDepth 4800
variable {d n : ℕ} {α : Type}

abbrev Value (d : ℕ) := ∀ n, Ctx d n → ℕ
abbrev Index (f : ℕ → ℕ) (d : ℕ) := ∀ n, Ctx d n → Fin (f n)
abbrev values {f : ℕ → ℕ} (i : Index f d) : Value d := fun n c => (i n c).val

structure Count (v : Value d) where
  write : ∀ {r} (ρ : Fin d → Fin r) {α : Type} (t : α),
    Writer (fun n _ (c : Ctx r n) => List.replicate (v n (c ∘ ρ)) t)

variable {f g : ℕ → ℕ} {r : ℕ} {v w : Value d}

namespace Count

def rename (a : Count v) (ρ : Fin d → Fin r) :
    Count (fun n (c : Ctx r n) => v n (c ∘ ρ)) :=
  ⟨fun {_} σ {_} t => a.write (σ ∘ ρ) t⟩

def print (a : Count v) (t : α) :
    Writer (fun n _ (c : Ctx d n) => List.replicate (v n c) t) := a.write id t

def const (k : ℕ) : Count (d:=d) (fun _ _ => k) := ⟨fun {_} _ {_} t => Writer.fixed (List.replicate k t)⟩

def add (a : Count v) (b : Count w) : Count (fun n c => v n c + w n c) :=
  ⟨fun {_} ρ {_} t => ((a.write ρ t).append (b.write ρ t)).congr fun _ _ _ => by rw [List.replicate_add]⟩

def raw (j : Fin d) : Count (fun _ (c : Ctx d _) => (c j).val) :=
  ⟨fun {_} ρ {_} t => Seek.writer false t (ρ j)⟩

def reverse (j : Fin d) : Count (fun _ (c : Ctx d _) => (c j).rev.val) :=
  ⟨fun {_} ρ {_} t => Seek.writer true t (ρ j)⟩

end Count

abbrev Body (f : ℕ → ℕ) (d : ℕ) (α : Type) := ∀ n, List Bool → Ctx d n → Fin (f n) → List α

structure Iterator (f : ℕ → ℕ) where
  loop : ∀ {d : ℕ} {α : Type} {x : Body f d α},
    (∀ {r} (ρ : Fin d → Fin r) (i : Index f r), Count (values i) →
      Writer (fun n bs (c : Ctx r n) => x n bs (c ∘ ρ) (i n c))) →
    Writer (fun n bs (c : Ctx d n) => (List.ofFn (x n bs c)).flatten)

namespace Iterator

def size : Iterator (fun n => n) where
  loop {d} {α} {x} build := by
    let b := build Fin.succ (fun _ c => (c 0).rev) (Count.reverse 0)
    apply b.descending.congr
    intro n bs c
    simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,Fin.cons_zero,Fin.cons_succ,Fin.rev_rev]

def zero : Iterator (fun _ => 0) where
  loop {d} {α} {x} _ := (Writer.fixed []).congr fun _ _ _ => by simp

def one : Iterator (fun _ => 1) where
  loop {d} {α} {x} build :=
    (build id (fun _ _ => 0) (Count.const 0)).congr fun _ _ _ => by simp

def repeatList (a : Iterator f) {y : Output d α} (b : ∀ {r} (ρ : Fin d → Fin r),
    Writer (fun n bs (c : Ctx r n) => y n bs (c ∘ ρ))) :
    Writer (fun n bs c => Gen.copies (f n) (y n bs c)) :=
  (a.loop (x:=fun n bs (c : Ctx d n) _ => y n bs c) (fun ρ _ _ => b ρ)).congr
    (fun _ _ _ => by rw [List.ofFn_const]; rfl)

def count (a : Iterator f) : Count (d:=d) (fun n _ => f n) where
  write {r} _ {_} t :=
    (a.repeatList (y:=fun _ _ (_ : Ctx r _) => [t]) fun _ => Writer.fixed [t]).congr
      fun _ _ _ => copies_single _ _

def add (a : Iterator f) (b : Iterator g) : Iterator (fun n => f n + g n) where
  loop {d} {α} {x} build := by
    let l := a.loop (x:=fun n bs (c : Ctx d n) i => x n bs c (Fin.castAdd (g n) i))
      (fun ρ i k => build ρ (fun n c => Fin.castAdd (g n) (i n c)) k)
    let t := b.loop (x:=fun n bs (c : Ctx d n) i => x n bs c (Fin.natAdd (f n) i))
      (fun ρ i k => build ρ (fun n c => Fin.natAdd (f n) (i n c)) (a.count.add k))
    apply (l.append t).congr
    intro n bs c
    rw [List.ofFn_add (f:=x n bs c),List.flatten_append]
    rfl

def const : (k : ℕ) → Iterator (fun _ => k)
  | 0 => zero
  | k+1 => (const k).add one

end Iterator
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Indexed
