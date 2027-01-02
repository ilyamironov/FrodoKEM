import ReaderFlatten

/-! A fixed finite board embedded into a growing circuit only needs one
unary address reader per board wire. A split at a fixed boundary sends
every index to a statically chosen subreader. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
set_option maxRecDepth 7500

structure Address {X : ℕ → Type} (input : ∀ n, X n → Bits) (d : ℕ)
    {m : ℕ} {M : ℕ → ℕ} (idx : ∀ n, Fin m ↪ Fin (M n)) where
  get : ∀ i : Fin m, Counter input d (fun n _ _ => (idx n i).val)

namespace Address
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d m r : ℕ}
    {M N : ℕ → ℕ} {x : ∀ n, Fin m ↪ Fin (M n)} {y : ∀ n, Fin r ↪ Fin (N n)}

def fixed (v : Fin m → ℕ) (h : ∀ n i, v i = (x n i).val) :
    Address input d x :=
  ⟨fun i => (Counter.const (v i)).congr (fun n _ _ _ => h n i)⟩

def add (a : Address input d x) {k : ℕ → ℕ}
    (offset : Counter input d (fun n _ _ => k n)) {z : ∀ n, Fin r ↪ Fin (N n)}
    (f : Fin r → Fin m) (e : ∀ n i, k n + (x n (f i)).val = (z n i).val) :
    Address input d z :=
  ⟨fun i => (offset.add (a.get (f i))).congr (fun n _ _ _ => e n i)⟩

def route (a : Address input d x) {z : ∀ n, Fin r ↪ Fin (N n)}
    (f : Fin r → Fin m) (e : ∀ n i, (x n (f i)).val = (z n i).val) :
    Address input d z :=
  ⟨fun i => (a.get (f i)).congr (fun n _ _ _ => e n i)⟩

def split (a : Address input d x) (b : Address input d y)
    {P : ℕ → ℕ} (z : ∀ n, Fin (m+r) ↪ Fin (P n)) {k : ℕ → ℕ}
    (offset : Counter input d (fun n _ _ => k n))
    (lo : ∀ n i, (x n i).val = (z n (Fin.castAdd r i)).val)
    (hi : ∀ n i, k n + (y n i).val = (z n (Fin.natAdd m i)).val) :
    Address input d z where
  get i := by
    refine Fin.addCases ?_ ?_ i
    · exact fun u => (a.get u).congr (fun n _ _ _ => lo n u)
    · exact fun u => (offset.add (b.get u)).congr (fun n _ _ _ => hi n u)

end Address
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
