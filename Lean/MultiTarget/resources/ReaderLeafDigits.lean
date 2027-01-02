import ReaderDigits

/-! Decompose a sum with growing operand sets. A fixed alphabet may be
returned directly in finite control. Wide wire and user addresses are
returned on the unary tape. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Radix
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
set_option maxRecDepth 7500
variable {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits} {d : ℕ}
    {A B : ℕ → Type} {a : ∀ n, Radix (A n)} {b : ∀ n, Radix (B n)}

namespace Digit

def present {v : ∀ n, X n → List ℕ → Option (A n)} (z : Digit input d a v) :
    Read input d (fun n x r => (v n x r).isSome) :=
  (Read.lt (Counter.const 0) z.counter).congr (by
    intro n x r _
    cases v n x r <;> simp [number])

def finite {T : Type} [Fintype T] (t : Radix T)
    {v : ∀ n, X n → List ℕ → Option T} (z : Digit input d (fun _ => t) v) :
    Read input d v :=
  let decode := fun j : Fin (t.size+1) => Fin.cases none (fun i => some (t.read i)) j
  ((Read.truncate t.size z.counter).map decode).congr (by
    intro n x r _
    cases v n x r with
    | none => rfl
    | some y =>
      have e : cap t.size (t.number (some y)) = (t.read.symm y).succ := by
        apply Fin.ext
        simp only [cap,min_eq_left (number_lt t (some y)),Fin.val_succ]
        rfl
      rw [e]
      simp [decode])

def value {N : ℕ → ℕ} {v : ∀ n, X n → List ℕ → Option (Fin (N n))}
    (z : Digit input d (fun n => fin (N n)) v) :
    Counter input d (fun n x r => ((v n x r).map Fin.val).getD 0) :=
  (z.counter.sub (Counter.const 1)).congr (by
    intro n x r _
    cases v n x r <;> rfl)

def unpack {v : ∀ n, X n → List ℕ → Option (Σ _ : A n, B n)}
    (z : Digit input d (fun n => operands (a n) (b n)) v) :
    Digit input d (fun n => product (a n) (b n))
      (fun n x r => (v n x r).map (fun t => (t.1,t.2))) :=
  ⟨z.counter.congr (by intro n x r _;cases v n x r <;> rfl)⟩

end Digit
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Radix
