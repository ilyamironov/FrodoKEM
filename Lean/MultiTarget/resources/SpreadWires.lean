import SpreadLayout
import SpreadBorrow
import FeedCircuit
import SelectRow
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

/-! The answer, all flags, and the raw slots already have permanent
positions. The selector is at its initial word throughout the scan. -/
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))

def tmp (r : Fin (M+1)) : Fin (width a sz j+1) := A (scratch a sz j r)
def enable : Fin (width a sz j+1) := Feed.tmp a sz j 0
def hit : Fin (width a sz j+1) := A (flag a sz j i)
def out (k : Fin (1+B)) : Fin (width a sz j+1) := A (dest a sz j k)
def tag : Fin (width a sz j+1) := out a sz j 0
def target (k : Fin B) : Fin (width a sz j+1) := out a sz j (Fin.natAdd 1 k)
def occ : Fin (width a sz j+1) := Feed.occupied a sz j i
def key (k : Fin B) : Fin (width a sz j+1) := A (wire a sz j i (.slot (.inr (.inl k))))

omit hu hc in
theorem tmp_inj : Function.Injective (tmp a sz j) := by
  intro r s e
  have v := congrArg Fin.val e
  simp only [tmp,boardAt,Fin.val_natAdd,scratch_pos] at v
  exact Fin.ext (by omega)

omit hu hc in
theorem tmp_next : tmp a sz j i.castSucc < tmp a sz j i.succ := by
  change N₀+K₀+(portWidth p+i.val) < N₀+K₀+(portWidth p+(i.val+1))
  omega

omit hu hc in
theorem enable_lt (r : Fin (M+1)) : enable a sz j < tmp a sz j r := by
  change N₀+0 < N₀+K₀+(portWidth p+r.val)
  have := Feed.room p U
  omega

omit hu hc in
theorem tmp_lt (r : Fin (M+1)) : tmp a sz j r < hit a sz j i := by
  change N₀+K₀+(portWidth p+r.val) < N₀+K₀+flagPos p U N i.val
  have := fits a sz j
  simp only [flagPos,scanStart]
  omega

omit hu hc in
theorem hit_lt : hit a sz j i < tag a sz j := by
  change N₀+K₀+flagPos p U N i.val < N₀+K₀+(flagPos p U N M + 0)
  unfold flagPos
  omega

omit hu hc in
theorem tag_lt (k : Fin B) : tag a sz j < target a sz j k := by
  change N₀+K₀+(flagPos p U N M + 0) < N₀+K₀+(flagPos p U N M + (1+k.val))
  omega

omit hu hc in
theorem out_lt (k : Fin (1+B)) : out a sz j k < occ a sz j i := by
  change N₀+K₀+(flagPos p U N M + k.val) < N₀+K₀+slotPos p W U Q N i.val (.inl ())
  simp only [flagPos,scanStart,slotPos,detectorStart]
  rw [Nat.mul_comm p.secBytes 8]
  omega

omit hu hc in
theorem occ_lt (k : Fin B) : occ a sz j i < key a sz j i k := by
  change N₀+K₀+slotPos p W U Q N i.val (.inl ()) <
    N₀+K₀+slotPos p W U Q N i.val (.inr (.inl k))
  have h : (Physical.rowIndex B (8*p.seedSEBytes) (.inr (.inl k))).val = 1+k.val := rfl
  have v : (Physical.rowIndex B (8*p.seedSEBytes) (.inl ())).val = 0 := rfl
  simp only [slotPos,h,v]
  omega

omit hu hc in
theorem target_inj : Function.Injective (target a sz j) := by
  intro r s e
  have v := congrArg Fin.val e
  simp only [target,out,boardAt,Fin.val_natAdd,dest_pos] at v
  exact Fin.ext (by omega)

theorem clean (x : board) (r : Fin (M+1)) : (E x).2.2 (tmp a sz j r) = false := by
  simp only [label,pad,tmp,read_board]
  exact scratch_read a sz j z x r


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
