import PulseMux
import StreamOfFn
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}

/-! Number each alternative once. A loop over ordinal indices realizes
the serialized concatenation without a lookup of an entire pass. -/
variable (test : C → Pad p n) (body : C → List (Local (Header p) n))
    (e : I → Register p n) (sel : I → C) (U : C → Unitary I)
    (checked : ∀ c, Marks e (fun x => decide (sel x = c)) (test c))
    (valid : ∀ c, Along e (U c) (exec (body c)))
    (same : ∀ x (s t : State I), (∀ y, sel y = sel x → s y = t y) → U (sel x) s x = U (sel x) t x)

include checked valid same in
theorem mux_order (E : Fin r ≃ C) (V : Unitary I)
    (matchRow : ∀ (x : I) (s : State I), U (sel x) s x = V s x) :
    Along (fun x => extend (e x)) V (exec (circuit test body (List.ofFn E))) := by
  intro s t eq x
  have nd : (List.ofFn E).Nodup := List.nodup_ofFn.mpr E.injective
  have mem : sel x ∈ List.ofFn E := List.mem_ofFn.mpr (E.surjective (sel x))
  rw [row test body e sel U checked valid same _ nd s t eq,ite_eq_left mem,matchRow]

open Assembler (ins)
theorem serialize (E : Fin r ≃ C) :
    ins ((circuit test body (List.ofFn E)).map Op.localGate) =
    (List.ofFn (fun j : Fin r => ins ((guarded (test (E j)) (body (E j))).map
      Op.localGate))).flatten := by
  simp only [circuit,ins,List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def,
    List.flatten_flatten]

open Simulation.UniformCircuit.Routine.Streaming
variable {X : ℕ → Type} {α : Type} {input : ∀ n, X n → List Bool} {m : ℕ → ℕ}

def indexedLoop (gen : Box.Unary m)
    (part : ∀ n, X n → List ℕ → Fin (m n) → List α)
    (code : ∀ n, X n → List ℕ → List α)
    (run : Script input (d+2) code)
    (exactPart : ∀ n x ctx l (j : Fin (m n)), code n x (l::j.val::ctx) = part n x ctx j) :
    Script input d (fun n x ctx => (List.ofFn (part n x ctx)).flatten) :=
  (Script.forSize gen run).congr (fun n x ctx _ => by
    let f := fun j => if h : j < m n then part n x ctx ⟨j,h⟩ else []
    have go (i k : ℕ) (le : i+k ≤ m n) :
        Script.iterations (code n x) ctx i k =
          (List.ofFn (fun j : Fin k => f (i+j.val))).flatten := by
      induction k generalizing i with
      | zero => simp [Script.iterations]
      | succ k ih =>
        rw [Script.iterations,exactPart n x ctx k ⟨i,by omega⟩,ih _ (by omega),List.ofFn_succ,
          List.flatten_cons]
        have eq : ∀ j : Fin k, i+1+j.val = i+(j.val+1) := by intros;omega
        simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,eq]
        have h : f i = part n x ctx ⟨i,by omega⟩ := by simp only [f,dite_eq_left (show i < m n by omega)]
        rw [h]
    rw [go 0 _ (by omega)]
    simp only [f,Nat.zero_add,Fin.isLt,dite_true,Fin.eta])

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
