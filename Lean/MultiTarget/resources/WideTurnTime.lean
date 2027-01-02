import WidePortTurnStep

/-! Polynomiality for varying command lists and primitive charges. The
choice to query may vary arbitrarily with the family index. -/
namespace Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Turn
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open Physical.RoutedGate Control.Structural Simulation RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Figure5LimitedEncoding (bits)
open MatrixOracle BitSparse BitSparse.Packed
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8500
set_option linter.unusedSectionVars false

def upper (seed field salt row addr work clock actions calls tariff : ℕ) (query : Bool) :=
  sizeBound seed field salt row addr work clock actions query *
    (Full.rate (portBits seed field row addr) addr seed calls + tariff) + 2 +
    if query then 2*fixedCost seed field (field+(field+salt)) else 0

theorem poly_upper {seed field salt row addr work clock actions calls tariff : ℕ → ℕ}
    (hs : Poly seed) (hf : Poly field) (hz : Poly salt) (hr : Poly row) (ha : Poly addr)
    (hw : Poly work) (hq : Poly clock) (hg : Poly actions) (hc : Poly calls) (ht : Poly tariff)
    (query : ℕ → Bool) :
    Poly (fun i => sizeBound (seed i) (field i) (salt i) (row i) (addr i) (work i)
      (clock i) (actions i) (query i)) ∧
    Poly (fun i => upper (seed i) (field i) (salt i) (row i) (addr i) (work i)
      (clock i) (actions i) (calls i) (tariff i) (query i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have three := Poly.const 3
  have hp := ((one.add (hs.add hs)).add hr).add (ha.add hf)
  have hk := hf.add (hf.add hz)
  have direct := hg.mul (BitSparse.direct_poly hs hf hz hr ha hw)
  have move := (BitSparse.Read.polynomial (two.mul (hq.add hq)) hk hs hf hp ha hc hw one one).2.1
  have n : Poly (fun i => sizeBound (seed i) (field i) (salt i) (row i) (addr i) (work i)
      (clock i) (actions i) (query i)) := by
    refine (direct.add move).of_le fun i => Nat.add_le_add_left ?_ _
    cases query i <;> first | exact le_rfl | exact Nat.zero_le _
  have fixed := two.mul (((three.mul ((two.mul hs).add hf)).add (Poly.const 6)).add (three.mul hk))
  have z := (Full.polynomial hp ha hs hw hc ht n).1
  refine ⟨n,((z.add one).add fixed).of_le fun i => Nat.add_le_add ?_ ?_⟩
  · exact le_rfl
  · cases query i <;> first | exact le_rfl | exact Nat.zero_le _

theorem varying_time {P : ℕ → Profile} {W Q K D B L : ℕ → ℕ}
    (le : ∀ i, D i ≤ 2*Q i)
    (c : ∀ i, Coins (P i) (B i)) (s : ∀ i, Step (P i) (W i) (D i))
    (hs : Poly fun i => 8*(P i).seedSEBytes) (hf : Poly fun i => 8*(P i).secBytes)
    (hz : Poly fun i => 8*(P i).saltBytes) (hr : Poly fun i => rowBits (P i))
    (ha : Poly fun i => bits (P i)) (hw : Poly W) (hq : Poly Q)
    (hg : Poly fun i => (s i).commands.length) (hc : Poly B) (ht : Poly L) :
    Poly (fun i => (plan (W i) (Q i) (K i) (le i) (c i) (s i)).queries) ∧
    Poly (fun i => charge (W i) (Q i) (K i) (le i) (c i) (s i) +
      (plan (W i) (Q i) (K i) (le i) (c i) (s i)).queries * L i) := by
  obtain ⟨calls,work⟩ := poly_upper hs hf hz hr ha hw hq hg hc ht (fun i => (s i).query)
  have bound := fun i => priced (W i) (Q i) (K i) (le i) (c i) (s i) (L i)
  exact ⟨calls.of_le fun i => (bound i).2.1,work.of_le fun i => (bound i).2.2⟩

end
end Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Turn
