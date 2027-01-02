import SpreadCircuit
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board" => Port p × Bank p U × P
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "packed₀" => SelectScan.packed a sz j z
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "E" => label a sz j z
local notation "A" => boardAt N₀ K₀ (w:=D)
attribute [local irreducible] placeWidth
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "B" => addressWidth p
local notation "cx" => BitRecord.Select.direct p
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "Ans" => Val (addressWidth p) → Bool
local notation "reg" => AddressWire.Space p (width a sz j+1)

/-- Price CNOTs, Toffolis, and all remaining instructions separately. -/
def price {p : Profile} {n : ℕ} (c t other : ℕ) : AddressWire.Instr p n → ℕ
  | .legacy (.localGate (.cx _ _)) => c
  | .legacy (.localGate (.ccx _ _ _)) => t
  | _ => other

private theorem transfer_price {n m : ℕ} (en first tag occ : Fin (n+1))
    (src dst : Fin m → Fin (n+1)) (c t other : ℕ) :
    ((transfer p en first tag occ src dst).map (price c t other)).sum = c + (m+2)*t := by
  simp only [transfer,List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_cons,List.sum_nil,price,List.map_map,Function.comp_def]
  rw [List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul,Nat.add_mul]
  omega

/- Five CNOTs and B+4 Toffolis per slot. The third price drops out. -/
omit hu hc in
theorem weighted (c t other : ℕ) :
    ((code a sz j).map (price c t other)).sum = M * (5*c + (B+4)*t) := by
  have aux (is : List (Fin M)) :
      ((rows a sz j is).map (price c t other)).sum = is.length * (5*c + (B+4)*t) := by
    induction is with
    | nil => simp [rows]
    | cons i is ih =>
      rw [rows_cons,List.map_append,List.map_append,List.sum_append,List.sum_append,
        ih,List.length_cons,Nat.succ_mul is.length]
      simp only [rise,fall,detect,erase,advance,List.map_append,List.map_cons,List.map_nil,
        List.sum_append,List.sum_cons,List.sum_nil,price,transfer_price]
      rw [Nat.add_mul B 2, Nat.add_mul B 4]
      omega
  rw [code,aux,List.length_finRange]


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
