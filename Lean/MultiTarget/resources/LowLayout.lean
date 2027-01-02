import LowRoomBorrow
import RouteCircuit

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low

/-! A disjoint layout for memoized predicates, routed operands and a shared formula stack. -/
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

def work (u : ℕ) := 4*50000 + 3*(10000*(u+1)^2)+2

theorem fits (p : Profile) (w u c q : ℕ) [NeZero u] [NeZero c] :
    u*3 + dataBits p u + work u ≤ Packed.Tick.Sweep.wires p w u c q (2*q) := by
  have h := room_large p w u c q
  have h₁ := Nat.mul_le_mul_left u (profile_bounds p).2
  unfold dataBits work
  rw [pin_count]
  omega

private theorem memo_lt {u : ℕ} (r : Fin u × Fin 3) :
    (source u r).val < u*3 := by
  simpa only [Fintype.card_fin] using (source u r).isLt

def memo (r : Fin U × Fin 3) : Fin (D+1) :=
  scratch a sz j ⟨(source U r).val, by
    have := fits p W U C Q
    have := memo_lt r
    omega⟩

def word (r : Fin B) : Fin (D+1) :=
  scratch a sz j ⟨U*3 + r.val, by have := fits p W U C Q; omega⟩

def src (r : Fin U × Pin p) : Fin (D+1) := word a sz j (source U r)

def tmp (r : Fin (work U)) : Fin (D+1) :=
  scratch a sz j ⟨U*3 + B + r.val, by have := fits p W U C Q; omega⟩

theorem memo_inj : Function.Injective (memo a sz j) := by
  intro i k h
  have e : source U i = source U k :=
    Fin.ext (congrArg (@Fin.val N) (scratch_injective a sz j h))
  exact ((Equiv.prodCongr (Equiv.refl (Fin U)) (Rank.enum (Fin 3)).symm).trans
    finProdFinEquiv).injective e

theorem word_inj : Function.Injective (word a sz j) := by
  intro i k h
  have e : U*3 + i.val = U*3 + k.val := congrArg Fin.val (scratch_injective a sz j h)
  exact Fin.ext (Nat.add_left_cancel e)

theorem src_inj : Function.Injective (src a sz j) :=
  (word_inj a sz j).comp (src_bijective p U).1

theorem tmp_inj : Function.Injective (tmp a sz j) := by
  intro i k h
  have e : U*3 + B + i.val = U*3 + B + k.val := congrArg Fin.val (scratch_injective a sz j h)
  exact Fin.ext (Nat.add_left_cancel e)

theorem word_ne_memo (r : Fin B) (t : Fin U × Fin 3) :
    word a sz j r ≠ memo a sz j t := by
  intro h
  have e : U*3 + r.val = (source U t).val := congrArg Fin.val (scratch_injective a sz j h)
  have := memo_lt t
  omega

theorem word_ne_tmp (r : Fin B) (t : Fin (work U)) :
    word a sz j r ≠ tmp a sz j t := by
  intro h
  have e : U*3 + r.val = U*3 + B + t.val := congrArg Fin.val (scratch_injective a sz j h)
  omega

theorem src_ne_memo (r : Fin U × Pin p) (t : Fin U × Fin 3) :
    src a sz j r ≠ memo a sz j t := word_ne_memo a sz j _ t

theorem src_ne_tmp (r : Fin U × Pin p) (t : Fin (work U)) :
    src a sz j r ≠ tmp a sz j t := word_ne_tmp a sz j _ t

theorem memo_ne_tmp (r : Fin U × Fin 3) (t : Fin (work U)) :
    memo a sz j r ≠ tmp a sz j t := by
  intro h
  have e : (source U r).val = U*3 + B + t.val := congrArg Fin.val (scratch_injective a sz j h)
  have := memo_lt r
  omega

theorem word_ne_flag (r : Fin B) (i : Fin M) :
    word a sz j r ≠ Route.flag a sz j i := scratch_ne_flag a sz j _ i

theorem word_ne_wire (r : Fin B) (i : Fin M) (t : Tap p U) :
    word a sz j r ≠ Route.wire a sz j i t := scratch_ne_wire a sz j _ i t

theorem word_read (x : board₀) (r : Fin B) :
    (SelectScan.packed a sz j z x).2.2 (word a sz j r) = false :=
  scratch_read a sz j z x _

theorem src_ne_flag (r : Fin U × Pin p) (i : Fin M) :
    src a sz j r ≠ Route.flag a sz j i := scratch_ne_flag a sz j _ i

theorem src_ne_wire (r : Fin U × Pin p) (i : Fin M) (t : Tap p U) :
    src a sz j r ≠ Route.wire a sz j i t := scratch_ne_wire a sz j _ i t

theorem src_read (x : board₀) (r : Fin U × Pin p) :
    (SelectScan.packed a sz j z x).2.2 (src a sz j r) = false :=
  scratch_read a sz j z x _

theorem memo_ne_flag (r : Fin U × Fin 3) (i : Fin M) :
    memo a sz j r ≠ Route.flag a sz j i := scratch_ne_flag a sz j _ i

theorem memo_ne_wire (r : Fin U × Fin 3) (i : Fin M) (t : Tap p U) :
    memo a sz j r ≠ Route.wire a sz j i t := scratch_ne_wire a sz j _ i t

theorem memo_read (x : board₀) (r : Fin U × Fin 3) :
    (SelectScan.packed a sz j z x).2.2 (memo a sz j r) = false :=
  scratch_read a sz j z x _

theorem tmp_ne_flag (r : Fin (work U)) (i : Fin M) :
    tmp a sz j r ≠ Route.flag a sz j i := scratch_ne_flag a sz j _ i

theorem tmp_ne_wire (r : Fin (work U)) (i : Fin M) (t : Tap p U) :
    tmp a sz j r ≠ Route.wire a sz j i t := scratch_ne_wire a sz j _ i t

theorem tmp_read (x : board₀) (r : Fin (work U)) :
    (SelectScan.packed a sz j z x).2.2 (tmp a sz j r) = false :=
  scratch_read a sz j z x _

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
