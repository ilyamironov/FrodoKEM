import UniformFlag

/-! The coherent hit write is one Fredkin on two one-hot wires.
Here it is a pair of CNOTs around a Toffoli. -/
namespace Frodo.Security.SeedOnly.UniformGate
open QuantumPuncture QuantumPuncture.Rewind Simulation
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {J K : Type} [Fintype K] [Fintype J] {w : ℕ}

open private Flag.write Flag.write_apply from SecurityProofs.Quantum.RewindFlag
open private Rewind.phase_apply from SecurityProofs.Quantum.Rewind

/-- The two values distinguish a plain CNOT and an extra positive control. -/
inductive Stroke where
  | cross
  | controlled
  deriving DecidableEq

def toggle (b : Bool) (i : Option J) (r : Option J → Bool) : Option J → Bool :=
  fun k => if k = i then Bool.xor (r k) b else r k

def stroke (j : J) (b : Bool) (r : Option J → Bool) : Stroke → (Option J → Bool)
  | .cross => toggle (r none) (some j) r
  | .controlled => toggle (b && r (some j)) none r

def writeCode : List Stroke := [.cross, .controlled, .cross]

def update (j : J) (b : Bool) (r : Option J → Bool) :=
  writeCode.foldl (stroke j b) r

theorem write_count : writeCode.length = 3 := rfl

theorem update_self (j : J) (b : Bool) (r : Option J → Bool) (k : Option J) :
    update j b r k = if b then r (Equiv.swap none (some j) k) else r k := by
  by_cases n : k = none
  · subst k
    cases b <;> cases h : r none <;> cases g : r (some j) <;>
      simp [update,writeCode,stroke,toggle,h,g]
  by_cases s : k = some j
  · subst k
    cases b <;> cases h : r none <;> cases g : r (some j) <;>
      simp [update,writeCode,stroke,toggle,h,g]
  simp [update,writeCode,stroke,toggle,s,n,Equiv.swap_apply_of_ne_of_ne n s]

theorem update_twice (j : J) (b : Bool) (r : Option J → Bool) :
    update j b (update j b r) = r := by
  funext k
  cases b <;> simp [update_self]

theorem update_hot (j : J) (b : Bool) (a : Option J) :
    update j b (hot a) = hot (if b then Equiv.swap none (some j) a else a) := by
  funext k
  cases b
  · simp [update_self]
  simp only [update_self, ite_true, hot]
  exact decide_eq_decide.mpr (Equiv.swap none (some j)).eq_symm_apply.symm

def writeBank (j : J) (b : Option (Fin w)) (r : Bank w J) : Bank w J :=
  (update j (signal r.2.1 b) r.1, r.2)

theorem write_twice (j : J) (b : Option (Fin w)) (r : Bank w J) :
    writeBank j b (writeBank j b r) = r := by
  simp [writeBank,update_twice]

theorem write_placed (enc : K ↪ (Fin w → Bool)) (j : J)
    (b : Option (Fin w)) (a : Option J) (i : K) :
    writeBank j b (placed enc (a,i)) =
      placed enc ((if i ∈ event enc b then Equiv.swap none (some j) a else a), i) := by
  change (update j (signal (enc i) b) (hot a), enc i, fun _ : Fin w => false) =
    (hot (if i ∈ event enc b then Equiv.swap none (some j) a else a), enc i, fun _ : Fin w => false)
  simp only [update_hot,mem_event]

/-- Read the physical amplitudes at the encoded output coordinates.
Since the gate is an involution, the inverse routing uses the same code. -/
theorem write_exact (enc : K ↪ (Fin w → Bool)) (j : J) (b : Option (Fin w))
    (x : State (Flag.Joint J K)) (raw : Bank w J → ℂ)
    (agree : ∀ k, raw (placed enc k) = x k)
    (a : Option J) (i : K) :
    raw (writeBank j b (placed enc (a,i))) = Flag.write (event enc b) j x (a,i) := by
  rw [write_placed,agree]
  change _ = Flag.branch (Flag.write (event enc b) j x) a i
  rw [Flag.write_apply]
  by_cases H : i ∈ event enc b <;> simp only [H,ite_true,ite_false] <;> rfl

def zGate (polarity bit : Bool) (z : ℂ) : ℂ := if bit = polarity then -z else z

theorem zGate_twice (polarity bit : Bool) (z : ℂ) :
    zGate polarity bit (zGate polarity bit z) = z := by
  unfold zGate
  split <;> simp

theorem phase_exact (enc : K ↪ (Fin w → Bool)) (b : Option (Fin w))
    (x : State K) (i : K) :
    zGate true (signal (enc i) b) (x i) = phase (event enc b) x i := by
  simp [zGate,Rewind.phase_apply,mem_event]

/-- A hit is the negative control on the one-hot 'none' wire. -/
theorem hit_exact (x : State (Flag.Joint J K)) (a : Option J) (i : K) :
    zGate false (hot a none) (x (a,i)) = phase (Flag.hits J K) x (a,i) := by
  cases a <;> simp [zGate,hot,Flag.hits,Rewind.phase_apply]

theorem readout_exact (a : Option J) (i : K) :
    (a,i) ∈ Flag.hits J K ↔ hot a none = false := by
  cases a <;> simp [hot,Flag.hits]


end
end Frodo.Security.SeedOnly.UniformGate
