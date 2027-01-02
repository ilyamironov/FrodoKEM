import MatMux
import MonitorWork

/-! # Exact charges for one assembled pass with exhaustive loading

The unit of fixed work here is a block in the assembly language. A
direct sum of controlled unitary operators still costs one block. The
storage formula counts basis labels, including the fixed-address words
reserved by the loader and the flag register. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Loader
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Rewind PrivateCoins Assembly
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {X K : Type} [Fintype K] {q : ℕ}

theorem gather_weight (step : X → Program p K) (xs : List X) (v x y d : ℕ)
    (h : ∀ a, (step a).weighted v x y = d) :
    (gather step xs).weighted v x y = xs.length*d + y := by
  induction xs with
  | nil => simp [gather,Program.weighted,Shared.Circuit.charge]
  | cons a xs ih =>
    rw [gather, Program.weighted, h, ih, List.length_cons, Nat.succ_mul]
    omega

theorem load_weight (p : Profile) (K : Type) [Fintype K] (v x y : ℕ) :
    (load p K).weighted v x y = Fintype.card (Shared.Address p)*x +
      Fintype.card (Figure5QuantumCPA.Addr p)*v + 2*y := by
  rw [load,Program.weighted,gather_weight _ _ _ _ _ x (fun _ => rfl),
    gather_weight _ _ _ _ _ v (fun _ => rfl)]
  simp only [Finset.length_toList,Finset.card_univ]
  omega

theorem control_weight (V : Mem p → Unitary K) (v x y : ℕ) :
    (control V).weighted v x y = y := rfl

theorem cell_weight (V : Mem p → OpCell K) (v x y : ℕ) :
    (cell V).cost v x y = 4*y := by
  simp only [Cell.cost,cell,control_weight]
  omega

variable (k : K) (V : Mem p → LocalPlan K q)

private theorem cells_sum (v x y : ℕ) :
    ((script k V).cells.map (Cell.cost v x y)).sum = q*(4*y) := by
  let f := fun i : Fin q => cell (fun d => (V d).cells i)
  change ((List.ofFn f).map (Cell.cost v x y)).sum = _
  have eq : (List.ofFn f).map (Cell.cost v x y) = List.replicate q (4*y) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [f,cell_weight]
  rw [eq, List.sum_replicate, smul_eq_mul]

/-- Two sweeps of q cells, the middle test, loading and preparation. -/
theorem script_weight (v x y : ℕ) :
    ((script k V).compile q).program.weighted v x y =
      Fintype.card (Shared.Address p)*x + Fintype.card (Figure5QuantumCPA.Addr p)*v +
        (10*q + 9)*y := by
  rw [Script.compile_cost,cells_sum]
  simp only [script,Program.weighted,load_weight,control_weight,List.length_ofFn]
  ring

theorem script_calls :
    ((script k V).compile q).program.calls = Fintype.card (Figure5QuantumCPA.Addr p) := by
  rw [Program.weighted_calls,script_weight]
  simp

theorem script_queries (h : Tape p) :
    (((script k V).compile q).program.lower h).queries = Fintype.card (Shared.Address p) := by
  have eq := Program.weighted_lower ((script k V).compile q).program h 1 0
  rw [Shared.Circuit.price,script_weight] at eq
  simpa [Shared.classicalWork] using eq

theorem script_blocks :
    ((script k V).compile q).program.weighted 0 0 1 = 10*q+9 := by
  rw [script_weight]
  simp

theorem bank_size (X : Type) [Fintype X] [DecidableEq X] (b : ℕ) :
    Fintype.card (Bank X b) = (Fintype.card X * 2^b) ^ Fintype.card X := by
  simp [Bank,QROM.Word]

theorem mem_size (p : Profile) :
    Fintype.card (Mem p) =
      (Fintype.card (Shared.Address p) * 2^rowBits p) ^ Fintype.card (Shared.Address p) *
      (Fintype.card (Figure5QuantumCPA.Addr p) * 2^(p.secBytes*8)) ^
        Fintype.card (Figure5QuantumCPA.Addr p) := by
  rw [Fintype.card_prod,bank_size,bank_size]

theorem register_size (p : Profile) (K : Type) [Fintype K] (q : ℕ) :
    Fintype.card (Assembly.Joint q (Mem p × K)) =
      (2*q+2) * (Fintype.card (Mem p) * Fintype.card K) := by
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_prod]

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Loader
