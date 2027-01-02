import WidePortSparse

namespace Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}

open Physical.RoutedGate Control.Structural Simulation RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Figure5LimitedEncoding (bits)
open MatrixOracle BitSparse BitSparse.Packed
open QuantumLimitedBitCost
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (w q k : ℕ) (le : d ≤ 2*q) (c : Coins p b) (T : Table p)

/-- The legacy conversion contributes two passes over the frame universe.
The multiplier is charged even on the wide machine. -/
def gateCount (seed field salt row addr work clock actions : ℕ) (query : Bool) :=
  actions * actionCost seed field salt row addr work +
    if query then
      2*(overhead seed field salt row addr+2) +
        Read.count (cap clock) (field+(field+salt)) seed field
    else 0

theorem length (s : Step p w d) :
    (make cx w q k le s).length ≤
      gateCount (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes)
        (rowBits p) (bits p) w q s.commands.length s.query := by
  unfold make gateCount
  rw [List.length_append,← action_cost p w]
  apply Nat.add_le_add (BitSparse.price q (room p w q k) le s.commands 0).1
  cases s.query
  · exact le_rfl
  · exact (BitSparse.Packed.price cx w q (spare p w k) 0).1

theorem priced (s : Step p w d) (tariff : ℕ) :
    let seed := 8*p.seedSEBytes
    let field := 8*p.secBytes
    let addr := bits p
    let hw := portBits seed field (rowBits p) addr
    let l := gateCount seed field (8*p.saltBytes) (rowBits p) addr w q s.commands.length s.query
    let C := program cx w q k le c s
    let charge := Full.bill c (make cx w q k le s)
    C.inverse.queries = C.queries ∧ C.queries ≤ l ∧
      charge + C.queries*tariff ≤ l*(Full.rate hw addr seed b + tariff) + 1 := by
  intro seed field addr hw l C charge
  have bound := length cx w q k le s
  obtain ⟨hc,ht⟩ := Full.priced c (make cx w q k le s) tariff
  have eq : hw = portWidth p := (port_bits p).symm
  rw [eq]
  exact ⟨rfl,hc.trans bound,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _)⟩

def spareBits (seed field salt row addr work slack : ℕ) :=
  3 + (portBits seed field row addr + seed) + (work+1) +
    (field+(field+salt)) + field + 3 + slack

theorem spare_bits (p : Profile) (w k : ℕ) :
    spare p w k = spareBits (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes)
      (rowBits p) (bits p) w k := by
  unfold spare spareBits entryWidth Source.frameWidth Figure5QuantumCPA.width addressWidth portBits keyBits
  ring

def wires (seed field salt row addr work clock slack : ℕ) :=
  bitCount seed field salt row addr work clock
    (reserveBits (cap clock+2) seed (field+(field+salt)) addr
      (spareBits seed field salt row addr work slack))

theorem footprint (p : Profile) (w q k b : ℕ) :
    let n := BitSparse.width p w q (reserveSize p w q k) + 1
    let seed := 8*p.seedSEBytes
    let field := 8*p.secBytes
    let addr := bits p
    let hw := portBits seed field (rowBits p) addr
    let memory := wires seed field (8*p.saltBytes) (rowBits p) addr w q k
    portWidth p + (Wide.span p n+1) + (portWidth p+1) +
      seedBits b addr + Horner.scratch p (2*b) ≤
        hw + (memory+(hw+3)) + (hw+1) + seedBits b addr + queryWork b addr := by
  intro n seed field addr hw memory
  have eq : hw = portWidth p := (port_bits p).symm
  have mem : memory = portWidth p + n := by
    unfold memory wires
    dsimp only [seed,field,addr]
    rw [←spare_bits p w k]
    exact (exact_space p w q (spare p w k)).symm
  rw [eq,mem]
  exact Full.footprint p n b

end
end Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse
