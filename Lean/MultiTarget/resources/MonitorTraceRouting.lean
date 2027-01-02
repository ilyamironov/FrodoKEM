import MonitorTraceMask
import AddressWireCost

/-! Concrete, reversible routing around an indexed selector. In amplitude
notation the most recent instruction is applied to the argument first. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Routing
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle
open PublicGen
open AddressWire (Space Bus compile run_append compile_append)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 530000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {U W C : ℕ → ℕ} {t : ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    (i : ℕ)
local notation "X" => ofFamily a sz
local notation "N" => placeWidth a sz i
local notation "R" => Bits (N+1)

def copyBits : R → R :=
  Traces.transfer false ((history p).eval X i) (Expr.port.eval X i) (records.eval X i)

def swapBits : R → R :=
  Traces.transfer true (left.eval X i) ((right p).eval X i) (Expr.payload.eval X i)

def ports : Equiv.Perm R :=
  let b := fits a sz i
  let c := Traces.permutation false b.copyRight b.copyLeft (Or.inr b.copyApart)
  let d := Traces.permutation true b.swapLeft b.swapRight (Or.inl b.swapApart)
  c.trans d

theorem ports_apply (r : Bits (N+1)) : ports a sz i r = swapBits a sz i (copyBits a sz i r) := rfl

theorem ports_reverse (r : Bits (N+1)) :
    (ports a sz i).symm r = copyBits a sz i (swapBits a sz i r) := rfl

variable (h : Tape p) (T : Table p) (ψ : State (Space p (placeWidth a sz i+1))) (m : Bus p) (d : Header p)
    (r : Bits (placeWidth a sz i+1)) (coin : Coins p t)

theorem copy_at :
    Assembly.gate h T (AddressWire.run (copy a sz i)) ψ (m,d,r) = ψ (m,d,copyBits a sz i r) :=
  let b := fits a sz i
  Traces.bank_at h T ψ m d r false b.copyRight b.copyLeft (Or.inr b.copyApart)

theorem swap_at :
    Assembly.gate h T (AddressWire.run (swap a sz i)) ψ (m,d,r) = ψ (m,d,swapBits a sz i r) :=
  let b := fits a sz i
  Traces.bank_at h T ψ m d r true b.swapLeft b.swapRight (Or.inl b.swapApart)

theorem enter_at :
    Assembly.gate h T (AddressWire.run (enter a sz i)) ψ (m,d,r) = ψ (m,d,(ports a sz i).symm r) := by
  rw [enter,run_append,LinearIsometryEquiv.trans_apply,swap_at,copy_at,ports_reverse]

theorem leave_at :
    Assembly.gate h T (AddressWire.run (leave a sz i)) ψ (m,d,r) = ψ (m,d,ports a sz i r) := by
  rw [leave,run_append,LinearIsometryEquiv.trans_apply,copy_at,swap_at,ports_apply]

theorem enter_physical :
    (compile coin (enter a sz i)).run T ψ (m,d,r) = ψ (m,d,(ports a sz i).symm r) := by
  rw [enter,compile_append,copy,swap,Traces.bank_compile,Traces.bank_compile,← run_append]
  exact enter_at a sz i _ T ψ m d r

theorem leave_physical :
    (compile coin (leave a sz i)).run T ψ (m,d,r) = ψ (m,d,ports a sz i r) := by
  rw [leave,compile_append,copy,swap,Traces.bank_compile,Traces.bank_compile,← run_append]
  exact leave_at a sz i _ T ψ m d r

theorem restored :
    (compile coin (enter a sz i ++ leave a sz i)).run T ψ (m,d,r) = ψ (m,d,r) ∧
      Assembly.gate h T (AddressWire.run (enter a sz i ++ leave a sz i)) ψ (m,d,r) = ψ (m,d,r) := by
  rw [compile_append,run_append,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    leave_at,enter_at,leave_physical,enter_physical,Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Routing

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.Traces
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly
open AddressWire (Instr charge charge_append weighted_append)
set_option warn.classDefReducibility false
open scoped Classical
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
set_option synthInstance.maxSize 8500
noncomputable section
set_option maxHeartbeats 420000
variable {p : Profile} {n w : ℕ}

/-- The gate tariff of each transfer is one per X or CNOT. Neither
oracle is used, even in physical mode with a private seed. -/
structure LocalCost (xs : List (Instr p w)) : Prop where
  gates : ∀ t, charge t xs = xs.length
  weight : ∀ a b, (AddressWire.run xs).weighted a b 0 = 0

theorem LocalCost.append {xs ys : List (Instr p w)} (a : LocalCost xs) (b : LocalCost ys) :
    LocalCost (xs ++ ys) where
  gates t := by rw [charge_append,a.gates,b.gates,List.length_append]
  weight i j := by rw [weighted_append,a.weight,b.weight,Nat.add_zero]

theorem LocalCost.no_queries {xs : List (Instr p w)} (a : LocalCost xs) {t : ℕ} (c : Coins p t) :
    (AddressWire.run xs).calls = 0 ∧ (AddressWire.compile c xs).queries = 0 := by
  rw [Program.weighted_calls,AddressWire.queries]
  exact ⟨a.weight _ _,a.weight _ _⟩

theorem bank_cost (s : Bool) (p : Profile) (w x y n : ℕ) : LocalCost (bank s p w x y n) := by
  induction n generalizing x y with
  | zero => exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    rw [bank_cons]
    exact LocalCost.append (by cases s <;> exact ⟨fun _ => rfl,fun _ _ => rfl⟩) (ih _ _)

theorem start_cost (p : Profile) (w x : ℕ) (xs : List ℕ) : LocalCost (start p w x xs) := by
  induction xs with
  | nil => exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  | cons a xs ih =>
    rw [start,List.flatMap_cons,← start]
    exact LocalCost.append ⟨fun _ => rfl,fun _ _ => rfl⟩ ih

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.Traces

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Routing
open Frodo.KEM (Profile)
open Simulation UniformCircuit PrivateCoins MatrixOracle PublicGen
noncomputable section
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C) (i : ℕ)
local notation "X" => ofFamily a sz

theorem init_cost : Traces.LocalCost (init a sz i) := Traces.start_cost _ _ _ _
theorem enter_cost : Traces.LocalCost (enter a sz i) :=
  (Traces.bank_cost false _ _ _ _ _).append (Traces.bank_cost true _ _ _ _ _)
theorem leave_cost : Traces.LocalCost (leave a sz i) :=
  (Traces.bank_cost true _ _ _ _ _).append (Traces.bank_cost false _ _ _ _ _)

theorem charge (t : ℕ) :
    AddressWire.charge t (init a sz i) ≤ portWidth p ∧
    AddressWire.charge t (enter a sz i) = records.eval X i + 3*Expr.payload.eval X i ∧
    AddressWire.charge t (leave a sz i) = records.eval X i + 3*Expr.payload.eval X i := by
  rw [(init_cost a sz i).gates,(enter_cost a sz i).gates,(leave_cost a sz i).gates]
  exact ⟨init_length a sz i,lengths a sz i⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Routing
