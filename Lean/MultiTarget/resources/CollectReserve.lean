import SelectCostBound

/-! A single coefficient array and multiplication tensor serve every
    private query. Reuse the Horner workspace between evaluations. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section

def reserve (p : Profile) (t : ℕ) :=
  seedBits t (bits p) + ((bits p)^3+1) + queryWork t (bits p)

theorem reserve_le (p : Profile) (t : ℕ) :
    Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t) ≤ reserve p t := by
  have coeff : Storage.bits (Coins p t) ≤ seedBits t (bits p) :=
    (Storage.encoding _ _).mp ⟨(SelectCost.seed p t).symm.toEmbedding⟩
  have tmp : Horner.scratch p (2*t) ≤ queryWork t (bits p) := by
    refine (Horner.scratch_bound _ _).trans ?_
    have cost := hash_cost p t
    omega
  exact Nat.add_le_add (Nat.add_le_add_right coeff _) tmp

theorem reserve_poly (p : Profile) {f : ℕ → ℕ} (hf : Poly f) :
    Poly (fun j => reserve p (f j)) ∧ Poly (fun j => Shadow.setup p (f j)) := by
  obtain ⟨work,coeff⟩ := finite_coins hf (Poly.const (bits p))
  have setup := coeff.add (Poly.const ((bits p)^3+1))
  exact ⟨setup.add work,setup⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
