import SpreadStage
import SpreadSpec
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
variable (h : Tape p) (T : Table p)
local notation "R" => Bits (M+1)
local notation "F" => state a sz j z
local notation "V" => fun ops => Assembly.gate h T (AddressWire.run ops)
local notation "next₀" => step a j (caps:=caps)

/-- A subinterval starts at the indicated prefix, uses only the subsequent
    clean prefix bits, and returns them all. The answer may already be nonzero. -/
theorem sweep (x : board) (m : ℕ) (idx : Fin m → Fin M) (start : Fin (M+1))
    (seq₀ : ∀ k, (idx k).val = start.val + k.val)
    (d : Ans) (b : R) (avail : ∀ k, b (idx k).succ = false) :
    let v := SynthScan.spread cx m (fun k => rs x.2.2.2.2 (idx k))
      (fun k => x.2.2.1.2 (idx k)) (b start) d
    Moves (V (rows a sz j ((List.finRange m).map idx))) (F x d b) (F x v.answer b) := by
  induction m generalizing start d b with
  | zero => exact fun _ => rfl
  | succ m ih =>
    let i := idx 0
    let tail := fun k : Fin m => idx k.succ
    have first : start = i.castSucc := Fin.ext (by simpa [i] using (seq₀ 0).symm)
    have seq' (k : Fin m) : (tail k).val = i.succ.val + k.val := by
      simp only [tail,i,seq₀,Fin.val_succ,Fin.val_zero]
      omega
    let f := firstFlag (b i.castSucc) (x.2.2.1.2 i)
    let d' := mix a j (caps:=caps) i x d f
    let b' := Function.update b i.succ (f ^^ b i.castSucc)
    have free (k : Fin m) : b' (tail k).succ = false := by
      have ne : (tail k).succ ≠ i.succ := by
        have l := seq' k
        intro he
        have e := congrArg Fin.val he
        simp only [Fin.val_succ] at l e
        omega
      unfold b'
      rw [Function.update_of_ne ne]
      exact avail k.succ
    have go := rise_moves a sz j z i h T x d b (avail 0)
    have mid := ih tail i.succ seq' d' b' free
    let last := (SynthScan.spread cx m (fun k => rs x.2.2.2.2 (tail k))
      (fun k => x.2.2.1.2 (tail k)) (b' i.succ) d').answer
    have back := (stage_moves a sz j z i h T x last b (avail 0)).2.2
    have all := (go.next mid).next back
    dsimp only
    rw [List.finRange_succ,List.map_cons,List.map_map,rows_cons,
      AddressWire.run_append,AddressWire.run_append,first,SynthScan.spread]
    have hb : b' i.succ = (f ^^ b i.castSucc) := Function.update_self _ _ _
    unfold last at all
    rw [hb] at all
    exact all

theorem logical (x : board) :
    Moves (V (code a sz j)) (E x) (E (next₀ x)) := by
  have run := sweep a sz j z h T x M id 0 (fun k => by simp) x.2.2.2.1
    (fun _ => false) (fun _ => rfl)
  dsimp only at run
  rw [List.map_id,zero_state,zero_state] at run
  dsimp only [step]
  rw [show x.2.2 = (x.2.2.1,x.2.2.2.1,x.2.2.2.2) from rfl,
    SynthScan.write_spread]
  exact run


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
