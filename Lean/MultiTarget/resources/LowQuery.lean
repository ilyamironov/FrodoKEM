import CollectAsk

/-! The original board needs no translation of address or output positions.
Use the printers for the two placed oracle kernels, including their
initialization masks. Keep private calls separate from public queries. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open UniformCircuit.Routine.Streaming
open SelectScan.Price (privateWires sharedWires private_price shared_price)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "In" => packetInput p users caps true

def directPrint {d : ℕ} : Script In d
    (fun j z _ => AddressWire.Binary.encode (directFragment a sz j z).code) :=
  OracleKernel.fullDirectPrint a sz d

def askPrint {d : ℕ} : Script In d
    (fun j z _ => AddressWire.Binary.encode (scanFragment a sz j z).code) :=
  OracleKernel.fullScanPrint a sz d

variable (j : ℕ) (z : Packet p (users j) (caps j))

theorem direct_exact (fee : ℕ) :
    AddressWire.charge fee (directFragment a sz j z).code = Route.Collect.askCharge p fee ∧
    ((directFragment a sz j z).code).length = privateWires p :=
  OracleKernel.direct_exact a sz j z fee

theorem ask_exact (fee : ℕ) :
    AddressWire.charge fee (scanFragment a sz j z).code = sharedWires p + 6*(8*p.seedSEBytes) ∧
    ((scanFragment a sz j z).code).length = sharedWires p := by
  obtain ⟨cost,len⟩ := OracleKernel.scan_exact a sz j z fee
  refine ⟨?_,len⟩
  rw [cost,sharedWires]
  omega

theorem direct_queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run (directFragment a sz j z).code).calls = 1 ∧
    (AddressWire.compile coin (directFragment a sz j z).code).queries = 0 := by
  rw [Program.weighted_calls,AddressWire.queries,private_price,private_price,
    Nat.mul_zero,Nat.add_zero,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem ask_queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run (scanFragment a sz j z).code).calls = 0 ∧
    (AddressWire.compile coin (scanFragment a sz j z).code).queries = 1 := by
  rw [Program.weighted_calls,AddressWire.queries,shared_price,shared_price,
    Nat.mul_zero,Nat.add_zero,Nat.add_zero]
  exact ⟨rfl,rfl⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
