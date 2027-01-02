import LowLoadCode

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low

/-! An operand snapshot changes only the pin interval. The flag may toggle while this snapshot is live. -/
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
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
local notation "C" => caps j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q (2*Q)
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "D" => placeWidth a sz j
local notation "board₀" => Port p × Bank p U × P
attribute [local irreducible] placeWidth
open Mark.Route
local notation "B" => dataBits p U

open AddressWire.Install (Moves)
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))

local notation "pack" => SelectScan.packed a sz j z
local notation "payload" => Route.copyBits a j z i
local notation "sig" => Route.flag a sz j i
local notation "dst" => word a sz j

def filled (x : board₀) (d : Bits B) : AddressWire.Space p (D+1) :=
  ((pack x).1,(pack x).2.1,Function.extend dst d (pack x).2.2)

local notation "fill" => filled a sz j z

theorem filled_here (x : board₀) (d : Bits B) (r : Fin B) :
    (fill x d).2.2 (dst r) = d r :=
  (word_inj a sz j).extend_apply _ _ _

theorem filled_away (x : board₀) (d : Bits B) (k : Fin (D+1)) (h : ∀ r, dst r ≠ k) :
    (fill x d).2.2 k = (pack x).2.2 k :=
  Function.extend_apply' _ _ _ (not_exists.mpr h)

theorem filled_zero (x : board₀) :
    fill x (fun _ => false) = pack x := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k
  by_cases h : ∃ r, dst r = k
  · obtain ⟨r,rfl⟩ := h
    exact (filled_here a sz j z x _ r).trans (word_read a sz j z x r).symm
  exact filled_away a sz j z x _ k (not_exists.mp h)

theorem filled_toggle (x : board₀) (d : Bits B) (r : Fin B) (v : Bool) :
    ((fill x d).1,(fill x d).2.1,put (fill x d).2.2 (dst r) v) =
      fill x (put d r v) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k
  change put (fill x d).2.2 (dst r) v k = (fill x (put d r v)).2.2 k
  by_cases h : ∃ t, dst t = k
  · obtain ⟨t,rfl⟩ := h
    rw [filled_here]
    by_cases e : t = r
    · subst t
      rw [put_here,put_here,filled_here]
    rw [other _ _ ((word_inj a sz j).ne e),other _ _ e,filled_here]
  have away := not_exists.mp h
  rw [other _ _ (Ne.symm (away r)),filled_away _ _ _ _ _ _ _ away,
    filled_away _ _ _ _ _ _ _ away]

def loaded (x : board₀) := fill x (payload x)

local notation "live" => loaded a sz j z i

theorem loaded_src (x : board₀) (r : Fin U × Pin p) :
    (live x).2.2 (src a sz j r) = payload x (source U r) :=
  filled_here a sz j z x _ _

theorem loaded_memo (x : board₀) (r : Fin U × Fin 3) :
    (live x).2.2 (memo a sz j r) = false :=
  (filled_away a sz j z x _ _ (fun t => word_ne_memo a sz j t r)).trans
    (memo_read a sz j z x r)

theorem loaded_tmp (x : board₀) (r : Fin (work U)) :
    (live x).2.2 (tmp a sz j r) = false :=
  (filled_away a sz j z x _ _ (fun t => word_ne_tmp a sz j t r)).trans
    (tmp_read a sz j z x r)

theorem loaded_step (x : board₀) :
    live (step a j z i x) = ((live x).1,(live x).2.1,put (live x).2.2 sig
      (SelectScan.flags a j z x.2.1 x.2.2.2.2 i x.2.2.1.1.2)) := by
  let y := step a j z i x
  let v := SelectScan.flags a j z x.2.1 x.2.2.2.2 i x.2.2.1.1.2
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k
  change (fill y (payload y)).2.2 k = put (fill x (payload x)).2.2 sig v k
  by_cases h : ∃ r, dst r = k
  · obtain ⟨r,rfl⟩ := h
    rw [other _ _ (word_ne_flag a sz j r i),filled_here,filled_here]
    rfl
  have away := not_exists.mp h
  rw [filled_away _ _ _ _ _ _ _ away]
  change (pack (step a j z i x)).2.2 k = _
  rw [Route.packed_step]
  change put (pack x).2.2 sig v k = _
  by_cases e : k = sig
  · subst k
    rw [put_here,put_here,filled_away _ _ _ _ _ _ _ away]
  rw [other _ _ e,other _ _ e,filled_away _ _ _ _ _ _ _ away]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
