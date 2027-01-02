import RoutePacked

namespace Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed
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

open Figure5LimitedEncoding (bits)
open Simulation Source.Translate

/-! An exact workspace identity and instruction, token and physical bounds.
The numerator of the exponential is the fixed frame bit length. The
polynomial charge for the packed circuit is kept separate. -/
def controlBits (seed key addr : ℕ) := seed+(addr+(key+(seed+(seed+3))))

def reserveBits (slots seed key addr slack : ℕ) :=
  let aux := 1+seed + ((1+seed)+slots*(1+(key+(1+seed)))) +
    (3*routeBudget slots key seed + 2)
  addr+(key+(seed+(seed+3))) + ((1+(controlBits seed key addr + 3)) + (aux + slack))

theorem exact_scratch (p : Profile) (q k : ℕ) :
    scratch p q k = reserveBits (cap q+2) (8*p.seedSEBytes) (addressWidth p) (bits p) k := by
  simp only [scratch,need,Blanks,Route.Temp,PartBits,TableBits,Slot,Val,
    Fintype.card_unit,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    reserveBits,controlBits,panel,signals,Route.extra]
  unfold spill
  ring

theorem exact_space (p : Profile) (w q k : ℕ) :
    let seed := 8*p.seedSEBytes
    let field := 8*p.secBytes
    let salt := 8*p.saltBytes
    portWidth p + (BitSparse.width p w q (scratch p q k)+1) =
      bitCount seed field salt (rowBits p) (bits p) w q
        (reserveBits (cap q+2) seed (field+(field+salt)) (bits p) k) := by
  rw [allocated_bits,exact_scratch]
  rfl

def overhead (seed field salt row addr : ℕ) :=
  bootCount (portBits seed field row addr + seed) (controlBits seed (field+(field+salt)) addr)

theorem overhead_eq (p : Profile) :
    bootCount (Source.frameWidth p) (panel p (addressWidth p)) =
      overhead (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) (rowBits p) (bits p) := by
  unfold overhead
  congr 1
  unfold Source.frameWidth Figure5QuantumCPA.width portBits keyBits
  ring

variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))

theorem price (w q k t : ℕ) :
    let seed := 8*p.seedSEBytes
    let field := 8*p.secBytes
    let salt := 8*p.saltBytes
    let key := field+(field+salt)
    let hw := portBits seed field (rowBits p) (bits p)
    let extra := overhead seed field salt (rowBits p) (bits p)
    let len := 2*(extra+2) + Read.count (cap q) key seed field
    let time := 2*(extra*localRate hw+3) +
      Read.price (cap q) key seed field hw (bits p) t
    let n := BitSparse.width p w q (scratch p q k)
    let xs := emit cx w q k
    xs.length ≤ len ∧ (Placement.tokens xs).length ≤ (3*n+6)*(len+1) ∧
      blockPhysical t xs ≤ time := by
  intro seed field salt key hw extra len time n xs
  have hw_eq : portWidth p = hw := port_bits p
  have count : (before cx w (cap q) (2*q) k).length ≤ extra + 2 := by
    rw [before,Placement.length_lift,show extra = _ from (overhead_eq p).symm]
    exact (boot_bound cx t).1
  have cost : blockPhysical t (before cx w (cap q) (2*q) k) ≤ extra * localRate hw + 3 := by
    rw [before,Placement.physical_lift,show extra = _ from (overhead_eq p).symm,←hw_eq]
    exact (boot_bound cx t).2
  have middle : (core p w (cap q) (addressWidth p) (2*q) k).length ≤
      Read.count (cap q) key seed field := by
    have c := Read.code_length p w (addressWidth p) (cap q) (2*q) k
    rw [Read.code,Placement.length_lift,Measured.program,Measured.ops,Placement.length_lift] at c
    change (Placement.lift (sideTwo p w (cap q) (addressWidth p) (2*q) k) (Route.query p (cap q) (addressWidth p) (spill p))).length ≤ _
    rw [Placement.length_lift]
    exact c
  have central : blockPhysical t (core p w (cap q) (addressWidth p) (2*q) k) ≤
      Read.price (cap q) key seed field hw (bits p) t := by
    have c := Read.code_price p w (addressWidth p) (cap q) (2*q) k t
    rw [Read.code,Placement.physical_lift,Measured.program,Measured.ops,Placement.physical_lift,
      hw_eq] at c
    change blockPhysical t (Placement.lift (sideTwo p w (cap q) (addressWidth p) (2*q) k) (Route.query p (cap q) (addressWidth p) (spill p))) ≤ _
    rw [Placement.physical_lift]
    exact c
  have l : xs.length ≤ len := by
    simp only [len,xs,emit,program,List.length_append,daggerBlock,List.length_map,List.length_reverse]
    omega
  refine ⟨l,(Placement.tokens_le xs).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ l)),?_⟩
  have eq := dagger_cost t (before cx w (cap q) (2*q) k)
  simp only [time,xs,emit,program,blockPhysical,List.map_append,List.sum_append] at cost central eq ⊢
  omega

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed
