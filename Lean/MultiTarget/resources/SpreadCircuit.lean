import SpreadWires
import SpreadPrefix
import SpreadCopy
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

variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))

local notation "e₀" => enable a sz j
local notation "prior₀" => tmp a sz j i.castSucc
local notation "fresh" => tmp a sz j i.succ
local notation "hit₀" => hit a sz j i
local notation "copy₀" => transfer p e₀ fresh (tag a sz j) (occ a sz j i) (key a sz j i) (target a sz j)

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

def gates (p : Profile) (q : ℕ) := (2*(q+q)+2)*(addressWidth p+9)

omit hu hc in
theorem length : (code a sz j).length = gates p Q := by
  have len (is : List (Fin M)) : (rows a sz j is).length = is.length * (B+9) := by
    induction is with
    | nil => simp [rows]
    | cons i is ih =>
      rw [rows_cons,List.length_append,List.length_append,ih,List.length_cons,Nat.succ_mul is.length (B+9)]
      simp only [rise,fall,List.length_append,detect,advance,erase,
        List.length_cons,List.length_nil,transfer_length]
      omega
  rw [code,len,List.length_finRange,gates]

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
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
