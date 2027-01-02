import LowLoaded

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low

/-! A single XOR sweep both populates and erases the operands on the original board. -/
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

local notation "fill" => filled a sz j z
local notation "live" => loaded a sz j z i
local notation "cell" => pinCode a sz j z i
local notation "L" => load a sz j z i
local notation "taps" => Route.wire a sz j i
variable (h : Tape p) (T : Table p)
local notation "run" => fun xs => Assembly.gate h T (AddressWire.run xs)

theorem pin_moves (x : board₀) (r : Fin U × Pin p) (d : Bits B) :
    Moves (run (cell r)) (fill x d)
      (fill x (put d (source U r) (payload x (source U r)))) := by
  have view : (fill x d).2.2 ∘ taps = Route.values a j (caps:=caps) i x := by
    funext t
    exact (filled_away a sz j z x d _ (fun b => word_ne_wire a sz j b i t)).trans
      (wire_value a sz j z i x t)
  have clean (t : Fin (work U)) : (fill x d).2.2 (tmp a sz j t) = false :=
    (filled_away a sz j z x d _ (fun b => word_ne_tmp a sz j b t)).trans
      (tmp_read a sz j z x t)
  have mv := Route.place_moves (operandExpr z r) taps (dst (source U r))
    (fun t => tmp a sz j (Fin.castLE (operand_fits z r) t))
    (fun t => (src_ne_wire a sz j r i t).symm)
    (fun t _ => (tmp_ne_wire a sz j _ i t).symm)
    (fun _ => src_ne_tmp a sz j r _) (cast_inj a sz j _)
    h T (fill x d) (fun _ => clean _)
  erw [view,operand_eval,filled_toggle] at mv
  exact mv

theorem sweep (x : board₀) (d : Bits B) :
    Moves (run L) (fill x d) (fill x (fun r => d r ^^ payload x r)) :=
  Route.sweep_moves (Route.order p U) (source U) (src_bijective p U).1 (src_bijective p U).2
    (order_nodup p U) (order_all p U) cell h T (fill x) (payload x)
    (pin_moves a sz j z i h T x) d

theorem load_moves (x : board₀) : Moves (run L) (pack x) (live x) := by
  have fwd := sweep a sz j z i h T x (fun _ => false)
  simp only [Bool.false_xor,filled_zero] at fwd
  exact fwd

theorem clean_moves (x : board₀) : Moves (run L) (live x) (pack x) := by
  have back := sweep a sz j z i h T x (payload x)
  simp only [Bool.xor_self,filled_zero] at back
  exact back

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
