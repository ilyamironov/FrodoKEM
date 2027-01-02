import PublicOpcodeCost

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates)
open Source.Adaptive
open Source.Adaptive.Readout (Rank)
open Source (Cipher)
open Source.Adaptive.Readout.Hardware (Device)
open Source.Adaptive.Readout.Packed (WireBit TagPin register_size registerWidth prime rows)
open Formula (Item)
variable {p : Profile} {w u c k q : ℕ}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time

/-- Include every public phase and tick address, with both traversal
directions. For space we allow even the simultaneous retention of the
separately generated descriptions and their workspaces. -/
def totalTime (i : ℕ) := SynthReader.Selector.count (Q i) * pairTime a sz i
def totalSpace (i : ℕ) := SynthReader.Selector.count (Q i) * pairSpace a sz i

variable (i : ℕ) (z : Packet p (U i) (C i))

def spent (tariff : ℕ) := ∑ j : Point (Q i), spentPair a sz i z j tariff
def live := ∑ j : Point (Q i), livePair a sz i z j

private theorem sum_le {b : ℕ} (f : Point q → ℕ) (h : ∀ j, f j ≤ b) :
    ∑ j : Point q, f j ≤ SynthReader.Selector.count q * b := by
  refine (Finset.sum_le_sum (s:=Finset.univ) fun j _ => h j).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_congr (SynthReader.Selector.address q),
      Fintype.card_fin,smul_eq_mul]

theorem charged (tariff : ℕ) :
    spent a sz i z tariff ≤ totalTime a sz i ∧ live a sz i z ≤ totalSpace a sz i :=
  ⟨sum_le _ (fun j => spentPair_le a sz i z j tariff),sum_le _ (livePair_le a sz i z)⟩

theorem total_poly : Poly (totalTime a sz) ∧ Poly (totalSpace a sz) := by
  have c : Poly (fun i => SynthReader.Selector.count (Q i)) := (Expr.passes.good (fixed_input (ofFamily a sz))).value
  obtain ⟨t,s⟩ := polynomial a sz
  exact ⟨c.mul t,c.mul s⟩

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
