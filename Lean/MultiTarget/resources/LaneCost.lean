import LaneProgram
import LanePanelCost
import LaneClip

/-! The physical lane has a quadratic routing term in the number of used
rows, a fixed frame conversion, and two controlled private oracle calls,
each of which uses two unconditional queries. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9500
set_option maxHeartbeats 500000
set_option pp.maxSteps 460
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumSparseStorage.SlotGates
open Source.Translate (spill)
open Figure5LimitedEncoding (bits)
variable {p : Profile} {n m : ℕ} (L : Layout p m n)

def lengthBound (p : Profile) (m : ℕ) :=
  4*(Panel.bound p+2) + BitLinear.gates (p.secBytes*8)+2 +
  15*(156*routeBudget (m+2) (addressWidth p) (spill p) +
    69*spill p + BitLinear.gates (p.secBytes*8) + 6)

theorem Layout.weighted (v x : ℕ) :
    (AddressWire.run L.code).weighted v x 0 = 4*v := by
  rw [Layout.code, AddressWire.legacy_run, Program.weighted_reserve, Layout.program,
    UniformGate.Placement.cat_calls, UniformGate.Placement.cat_calls, UniformGate.Placement.cat_calls]
  unfold Layout.front Layout.middle Layout.back Layout.finalStep
  repeat rw [UniformGate.Placement.weighted_lift]
  rw [Panel.dagger_weight, Panel.prepare_weighted, Bank.weighted, Panel.finish_weighted]
  omega

theorem Layout.queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run L.code).calls = 4 ∧ (AddressWire.compile coin L.code).queries = 0 := by
  rw [Program.weighted_calls,AddressWire.queries,L.weighted,L.weighted]
  exact ⟨rfl,rfl⟩

theorem Layout.length_le : L.code.length ≤ lengthBound p m := by
  have first := (Panel.prepare_cost p 0).1
  have last := (Panel.finish_cost p 0).1
  have bank := Bank.length_le p m (addressWidth p) (spill p)
  simp only [Layout.code,List.length_map,Layout.program,List.length_append,Layout.front,
    Layout.middle,Layout.back,Layout.finalStep,UniformGate.Placement.length_lift,daggerBlock,
    List.length_reverse,lengthBound]
  omega

theorem Layout.charge_le (t : ℕ) :
    AddressWire.charge t L.code ≤ lengthBound p m * AddressWire.rate p t :=
  (Nat.le_of_succ_le_succ (AddressWire.bill_bound L.code t)).trans
    (Nat.mul_le_mul_right _ L.length_le)

theorem length_poly (p : Profile) {q : ℕ → ℕ} (hq : Poly q) :
    Poly (fun i => lengthBound p (count p (q i))) := by
  have m : Poly (fun i => count p (q i)) :=
    ((Poly.const 2).mul (hq.add hq)).of_le (fun i => count_le p (q i))
  have r := Simulation.routing (m.add (Poly.const 2)) (Poly.const (addressWidth p)) (Poly.const (spill p))
  exact (Poly.const (4*(Panel.bound p+2) + BitLinear.gates (p.secBytes*8)+2)).add
    ((Poly.const 15).mul (((((Poly.const 156).mul r).add
      (Poly.const (69*spill p))).add (Poly.const (BitLinear.gates (p.secBytes*8)))).add (Poly.const 6)))

theorem charge_poly (p : Profile) {q t : ℕ → ℕ} (hq : Poly q) (ht : Poly t) :
    Poly (fun i => lengthBound p (count p (q i)) * AddressWire.rate p (t i)) :=
  (length_poly p hq).mul ((Poly.const (localRate (portWidth p) + (6*(8*p.seedSEBytes)+1))).add
    (finite_coins ht (Poly.const (bits p))).1)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
