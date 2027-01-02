import SpreadState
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

open Physical.Suffix
local notation "R" => Bits (M+1)
local notation "F" => state a sz j z
local notation "view₀" => values a j (caps:=caps)
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))

theorem en_read (x : board) (d : Ans) (b : R) : (F x d b).2.2 (enable a sz j) = false := by
  rw [far_read _ _ _ _ _ _ _ _ (fun k => (enable_lt a sz j k).ne)]
  exact read_work _ _ _ _ _

theorem hit_read (x : board) (d : Ans) (b : R) :
    (F x d b).2.2 (hit a sz j i) = x.2.2.1.2 i := by
  rw [far_read _ _ _ _ _ _ _ _ (fun k => (tmp_lt a sz j i k).ne')]
  simp only [label,pad,hit,read_board]
  exact flag_value a sz j z i (answer a j (caps:=caps) x d)

theorem tag_read (x : board) (d : Ans) (b : R) :
    (F x d b).2.2 (tag a sz j) = d (.inl ()) := by
  let i : Fin M := 0
  rw [far_read _ _ _ _ _ _ _ _ (fun k => ((tmp_lt a sz j i k).trans (hit_lt a sz j i)).ne')]
  simp only [label,pad,tag,out,read_board,dest_read]
  exact low (fun _ : Fin 1 => d (.inl ())) (fun k => d (.inr k)) 0

theorem target_read (x : board) (d : Ans) (b : R) (k : Fin B) :
    (F x d b).2.2 (target a sz j k) = d (.inr k) := by
  let i : Fin M := 0
  rw [far_read _ _ _ _ _ _ _ _ (fun r =>
    (((tmp_lt a sz j i r).trans (hit_lt a sz j i)).trans (tag_lt a sz j k)).ne')]
  simp only [label,pad,target,out,read_board,dest_read]
  exact high (fun _ : Fin 1 => d (.inl ())) (fun l => d (.inr l)) k

theorem occ_read (x : board) (d : Ans) (b : R) :
    (F x d b).2.2 (occ a sz j i) = view₀ i x (.slot (.inl ())) := by
  rw [far_read _ _ _ _ _ _ _ _ (fun r =>
    (((tmp_lt a sz j i r).trans (hit_lt a sz j i)).trans (out_lt a sz j i 0)).ne')]
  simp only [label,pad,occ,Feed.occupied,read_board,wire_value]
  rfl

theorem key_read (x : board) (d : Ans) (b : R) (k : Fin B) :
    (F x d b).2.2 (key a sz j i k) = view₀ i x (.slot (.inr (.inl k))) := by
  rw [far_read _ _ _ _ _ _ _ _ (fun r =>
    ((((tmp_lt a sz j i r).trans (hit_lt a sz j i)).trans (out_lt a sz j i 0)).trans
      (occ_lt a sz j i k)).ne')]
  simp only [label,pad,key,read_board,wire_value]
  rfl


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
