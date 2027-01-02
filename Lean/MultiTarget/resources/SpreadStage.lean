import SpreadRead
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
open Arithmetic.QExtract (firstFlag)
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))
local notation "R" => Bits (M+1)
local notation "F" => state a sz j z
local notation "prev₀" => tmp a sz j i.castSucc
local notation "next₀" => tmp a sz j i.succ
local notation "hit₀" => hit a sz j i
variable (h : Tape p) (T : Table p)
local notation "V" => fun ops => Assembly.gate h T (AddressWire.run ops)

/-- Separate the first-hit test and the propagation step so the
    answer can change between them, before the reverse pass. -/
theorem stage_moves (x : board) (d : Ans) (b : R) (clean₀ : b i.succ = false) :
    let f := firstFlag (b i.castSucc) (x.2.2.1.2 i)
    let y := F x d (Function.update b i.succ f)
    let w := F x d (Function.update b i.succ (f ^^ b i.castSucc))
    Moves (V (detect p prev₀ next₀ hit₀)) (F x d b) y ∧
    Moves (V (advance p prev₀ next₀)) y w ∧
    Moves (V (erase p prev₀ next₀ hit₀)) w (F x d b) := by
  intro f y w
  refine prefix_moves (tmp_next a sz j i) (tmp_lt a sz j i i.succ) h T
    (F x d b) y w ?_ rfl rfl rfl rfl
    (partial_only a sz j z x d b i.succ f)
    (partial_only a sz j z x d b i.succ (f ^^ b i.castSucc)) ?_ ?_
  · rw [partial_read,clean₀]
  · simp only [y,partial_read,Function.update_self,hit_read,f]
  · simp only [w,y,partial_read,Function.update_self]

def mix (x : board) (d : Ans) (f : Bool) : Ans :=
  fun k => d k ^^ (f && selected a j (caps:=caps) x i k)

local notation "tr" => transfer p (enable a sz j) next₀ (tag a sz j)
    (occ a sz j i) (key a sz j i) (target a sz j)

theorem copy_moves (x : board) (d : Ans) (b : R) :
    Moves (V tr) (F x d b) (F x (mix a j (caps:=caps) i x d (b i.succ)) b) := by
  refine transfer_moves (good a sz j i) h T _ _ (en_read a sz j z x d b) rfl rfl
    (state_only a sz j z x d _ b) ?_ ?_
  · rw [tag_read,tag_read,partial_read,occ_read,mix,selected_tag]
  · intro k
    rw [target_read,target_read,partial_read,occ_read,key_read,mix,selected_bit,Bool.and_assoc]

theorem rise_moves (x : board) (d : Ans) (b : R) (clean₀ : b i.succ = false) :
    let f := firstFlag (b i.castSucc) (x.2.2.1.2 i)
    let d' := mix a j (caps:=caps) i x d f
    Moves (V (rise a sz j i)) (F x d b)
      (F x d' (Function.update b i.succ (f ^^ b i.castSucc))) := by
  intro f d'
  have init := (stage_moves a sz j z i h T x d b clean₀).1
  have write := copy_moves a sz j z i h T x d (Function.update b i.succ f)
  rw [Function.update_self] at write
  have finish := (stage_moves a sz j z i h T x d' b clean₀).2.1
  dsimp only [rise]
  rw [AddressWire.run_append,AddressWire.run_append]
  exact (init.next write).next finish


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
