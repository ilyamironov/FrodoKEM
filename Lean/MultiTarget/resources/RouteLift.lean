import RouteCircuit
import MonitorBoard

/-! Any instruction list for the original compact register can share
the extended register with the marker. Translate its work indices by
the prefix width and retain the original header and oracle buses. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open AddressWire (Instr)
open Physical.Suffix (low)
variable {p : Profile}

def shift (n k w : ℕ) : Fin (w+1) ↪ Fin (n+k+w+1) where
  toFun := boardAt n k
  inj' := fun i j eq => Fin.ext (Nat.add_left_cancel
    (show n+k+i.val = n+k+j.val from congrArg Fin.val eq))

private theorem shift_embed (n k w : ℕ) :
    extend (p:=p) (w:=w) k (fun _ : Fin n => false) =
    AddressWire.Install.embed (shift n k w) (fun _ => false) := by
  funext x
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext b
  refine Fin.addCases (m:=n+k) (n:=w+1) ?_ ?_ b
  · intro i
    have away (j : Fin (w+1)) : shift n k w j ≠ Fin.castAdd (w+1) i := by
      intro eq
      have h : n+k+j.val = i.val := congrArg Fin.val eq
      omega
    rw [AddressWire.Install.outside _ _ _ _ away]
    simp only [extend,low]
    refine Fin.addCases (m:=n) (n:=k) ?_ ?_ i
    · intro l; rw [low]
    · intro l; rw [Physical.Suffix.high]
  · intro i
    exact (read_board k (fun _ : Fin n => false) x i).trans
      (AddressWire.Install.bit (shift n k w) (fun _ => false) x i).symm

variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
local notation "D" => placeWidth a sz j
local notation "D₁" => width a sz j
local notation "N₀" => dataBits p (users j)
local notation "K₀" => pool p (users j)
local notation "f₀" => shift N₀ K₀ D

theorem pad_eq : pad a sz j = AddressWire.Install.embed f₀ (fun _ => false) :=
  shift_embed N₀ K₀ D

variable (xs : List (Instr p (placeWidth a sz j+1)))

def lift : List (Instr p (D₁+1)) := AddressWire.Install.code f₀ xs

theorem lift_logical (h : Tape p) (T : Table p) :
    Along (pad a sz j) (Assembly.gate h T (AddressWire.run xs))
      (Assembly.gate h T (AddressWire.run (lift a sz j xs))) := by
  rw [pad_eq]
  exact AddressWire.Install.logical _ _ _ _ _

theorem lift_seeded {t : ℕ} (coin : Coins p t) (T : Table p) :
    Along (pad a sz j) ((AddressWire.compile coin xs).run T)
      ((AddressWire.compile coin (lift a sz j xs)).run T) := by
  rw [pad_eq]
  exact AddressWire.Install.actual _ _ _ _ _

theorem lift_length : (lift a sz j xs).length = xs.length :=
  AddressWire.Install.length f₀ xs

theorem lift_charge (fee : ℕ) :
    AddressWire.charge fee (lift a sz j xs) = AddressWire.charge fee xs :=
  Nat.add_right_cancel (AddressWire.Install.cost f₀ xs fee)

theorem lift_queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run (lift a sz j xs)).calls = (AddressWire.run xs).calls ∧
    (AddressWire.compile coin (lift a sz j xs)).queries = (AddressWire.compile coin xs).queries :=
  ⟨AddressWire.Install.calls f₀ xs,AddressWire.Install.requests f₀ xs coin⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
