import SpreadSpec
import LowRoomBorrow

/-! Spread uses one enable bit and M+1 prefix bits, all from the selector.
Placing the enable bit first gives the ordering for Spread.transfer. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.First
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open Mark.Route
open Source.Adaptive.Readout hiding detect advance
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
local notation "M" => 2*(Q+Q)+2
local notation "board" => Port p × Bank p U × P
local notation "D" => placeWidth a sz j
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "E" => SelectScan.packed a sz j z
attribute [local irreducible] placeWidth
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "B" => addressWidth p
local notation "cx" => BitRecord.Select.direct p
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "Ans" => Val (addressWidth p) → Bool
local notation "reg" => AddressWire.Space p (D+1)


open Mark.Route.Spread (dest dest_pos transfer transfer_length transfer_elementary
  Good detect advance erase gates)
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))

include sz in
omit hu hc in
theorem enough : M+2 ≤ N := by
  unfold Packed.Tick.Sweep.wires Packed.Tick.payloadWidth Pulse.Payload.width
  omega

def tmp (r : Fin (M+1)) : Fin (D+1) :=
  Low.scratch a sz j (Fin.castLE (enough a sz j) r.succ)
def enable : Fin (D+1) := Low.scratch a sz j ⟨0,by have := enough a sz j; omega⟩
def hit : Fin (D+1) := flag a sz j i
def out (k : Fin (1+B)) : Fin (D+1) := dest a sz j k
def tag : Fin (D+1) := out a sz j 0
def target (k : Fin B) : Fin (D+1) := out a sz j (Fin.natAdd 1 k)
def occ : Fin (D+1) := Route.wire a sz j i (.slot (.inl ()))
def key (k : Fin B) : Fin (D+1) := Route.wire a sz j i (.slot (.inr (.inl k)))

omit hu hc in
theorem tmp_inj : Function.Injective (tmp a sz j) := by
  intro r s e
  have v : portWidth p+(r.val+1) = portWidth p+(s.val+1) := congrArg Fin.val e
  exact Fin.ext (by omega)

omit hu hc in
theorem tmp_next : tmp a sz j i.castSucc < tmp a sz j i.succ := by
  change portWidth p+(i.val+1) < portWidth p+(i.val+1+1)
  omega

omit hu hc in
theorem enable_lt (r : Fin (M+1)) : enable a sz j < tmp a sz j r := by
  change portWidth p+0 < portWidth p+(r.val+1)
  omega

omit hu hc in
theorem tmp_lt (r : Fin (M+1)) : tmp a sz j r < hit a sz j i := by
  change portWidth p+(r.val+1) < flagPos p U N i.val
  have := enough a sz j
  simp only [flagPos,scanStart]
  omega

omit hu hc in
theorem hit_lt : hit a sz j i < tag a sz j := by
  change flagPos p U N i.val < (flagPos p U N M + 0)
  unfold flagPos
  omega

omit hu hc in
theorem tag_lt (k : Fin B) : tag a sz j < target a sz j k := by
  change (flagPos p U N M + 0) < (flagPos p U N M + (1+k.val))
  omega

omit hu hc in
theorem out_lt (k : Fin (1+B)) : out a sz j k < occ a sz j i := by
  change (flagPos p U N M + k.val) < slotPos p W U Q N i.val (.inl ())
  simp only [flagPos,scanStart,slotPos,detectorStart]
  rw [Nat.mul_comm p.secBytes 8]
  omega

omit hu hc in
theorem occ_lt (k : Fin B) : occ a sz j i < key a sz j i k := by
  change slotPos p W U Q N i.val (.inl ()) <
    slotPos p W U Q N i.val (.inr (.inl k))
  have h : (Physical.rowIndex B (8*p.seedSEBytes) (.inr (.inl k))).val = 1+k.val := rfl
  have v : (Physical.rowIndex B (8*p.seedSEBytes) (.inl ())).val = 0 := rfl
  simp only [slotPos,h,v]
  omega

omit hu hc in
theorem target_inj : Function.Injective (target a sz j) := by
  intro r s e
  have v := congrArg Fin.val e
  simp only [target,out,Fin.val_natAdd,dest_pos] at v
  exact Fin.ext (by omega)


theorem clean (x : board) (r : Fin (M+1)) : (E x).2.2 (tmp a sz j r) = false :=
  Low.scratch_read a sz j z x (Fin.castLE (enough a sz j) r.succ)

local notation "e₀" => enable a sz j
local notation "prior₀" => tmp a sz j i.castSucc
local notation "fresh" => tmp a sz j i.succ
local notation "hit₀" => hit a sz j i
local notation "copy₀" => Route.Spread.transfer p e₀ fresh (tag a sz j) (occ a sz j i) (key a sz j i) (target a sz j)

/-- The next prefix bit first stores "first hit", then "any hit so far". -/
def rise := detect p prior₀ fresh hit₀ ++ copy₀ ++ advance p prior₀ fresh
def fall := erase p prior₀ fresh hit₀
def rows (is : List (Fin M)) :=
  is.flatMap (rise a sz j) ++ is.reverse.flatMap (fall a sz j)
def code := rows a sz j (List.finRange M)

omit hu hc in
theorem good : Good e₀ fresh (tag a sz j) (occ a sz j i) (key a sz j i) (target a sz j) :=
  ⟨enable_lt a sz j _,(tmp_lt a sz j i i.succ).trans (hit_lt a sz j i),out_lt a sz j i 0,
    tag_lt a sz j,fun k => out_lt a sz j i (Fin.natAdd 1 k),occ_lt a sz j i,target_inj a sz j⟩

omit hu hc in
theorem rows_cons (is : List (Fin M)) :
    rows a sz j (i::is) = (rise a sz j i ++ rows a sz j is) ++ fall a sz j i := by
  simp only [rows,List.flatMap_cons,List.reverse_cons,List.flatMap_append,
    List.flatMap_nil,List.append_nil,List.append_assoc]


omit hu hc in
theorem length : (code a sz j).length = Route.Spread.gates p Q := by
  have len (is : List (Fin M)) : (rows a sz j is).length = is.length * (B+9) := by
    induction is with
    | nil => simp [rows]
    | cons i is ih =>
      rw [rows_cons,List.length_append,List.length_append,ih,List.length_cons,Nat.succ_mul is.length (B+9)]
      simp only [rise,fall,List.length_append,detect,advance,erase,
        List.length_cons,List.length_nil,transfer_length]
      omega
  rw [code,len,List.length_finRange,Route.Spread.gates]

omit hu hc in
theorem elementary : ∀ g ∈ code a sz j, MarkGate.Elementary g := by
  intro g hg
  simp only [code,rows,List.mem_append,List.mem_flatMap] at hg
  rcases hg with ⟨i,_,hg⟩|⟨i,_,hg⟩
  · have a₁ := tmp_next a sz j i
    have a₂ := tmp_lt a sz j i i.succ
    simp only [rise,detect,advance,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with ((rfl|rfl)|hc₀)|rfl
    · exact a₂.ne'
    · exact ⟨a₁.ne,a₂.ne',(a₁.trans a₂).ne⟩
    · exact transfer_elementary p (good a sz j i) g hc₀
    · exact a₁.ne
  · have a₁ := tmp_next a sz j i
    have a₂ := tmp_lt a sz j i i.succ
    simp only [fall,erase,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl
    · exact a₁.ne
    · exact ⟨a₁.ne,a₂.ne',(a₁.trans a₂).ne⟩
    · exact a₂.ne'

omit hu hc in
theorem no_queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run (code a sz j)).calls = 0 ∧
    (AddressWire.compile coin (code a sz j)).queries = 0 :=
  elementary_queries _ (elementary a sz j) coin


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.First
