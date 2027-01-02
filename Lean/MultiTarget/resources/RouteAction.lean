import RouteCircuit
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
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
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "packed₀" => SelectScan.packed a sz j z
local notation "data₀" => laneData a j z i
local notation "sig" => flag a sz j i
local notation "taps" => wire a sz j i
attribute [local irreducible] placeWidth

local notation "cell" => pinCode a sz j z i
def copyBits (x : board) : Bits N₀ := data₀ x.2.1 x.2.2.2.2 x.2.2.1.1.2
local notation "payload" => copyBits a j z i
local notation "Γ" => fun (x : board) (d : Bits N₀) => extend K₀ d (packed₀ x)
local notation "L" => load a sz j z i
local notation "C" => core a sz j i
local notation "E" => label a sz j z
local notation "op₀" => code a sz j z i
variable (h : Tape p) (T : Table p)
local notation "run" => fun xs => Assembly.gate h T (AddressWire.run xs)


theorem pin_moves (x : board) (q : Fin U × Pin p) (d : Bits N₀) :
    Moves (run (cell q)) (Γ x d) (Γ x (put d (source U q) (payload x (source U q)))) := by
  let src := fun t => boardAt N₀ K₀ (taps t)
  have view : (extend K₀ d (packed₀ x)).2.2 ∘ src = values a j (caps:=caps) i x := by
    funext t
    exact (read_board K₀ d (packed₀ x) (taps t)).trans (wire_value a sz j z i x t)
  have mv := place_moves (operandExpr z q) src (inputAt K₀ D (source U q))
    (workAt N₀ D (operand_fits z q))
    (fun _ => (distinct _ _ _).symm) (fun _ _ => clear_board _ _ _)
    (fun _ => separate _ _ _) (work_inj _) h T (extend K₀ d (packed₀ x))
    (read_work _ _ _ _)
  erw [view,operand_eval,write_input (n:=N₀) K₀ d (packed₀ x) (source U q)] at mv
  exact mv

theorem load_moves (x : board) (d : Bits N₀) :
    Moves (run L) (Γ x d) (Γ x (fun r => d r ^^ payload x r)) :=
  sweep_moves (order p U) (source U) (src_bijective p U).1 (src_bijective p U).2
    (order_nodup p U) (order_all p U) cell h T (Γ x) (payload x)
    (pin_moves a sz j z i h T x) d

theorem unchanged (x : board) :
    payload (step a j z i x) = payload x := rfl

theorem core_moves (x : board) :
    Moves (run C) (Γ x (payload x)) (Γ (step a j z i x) (payload x)) := by
  let src := fun t : Fin U × Pin p => inputAt (n:=N₀) K₀ D (source U t)
  let d := payload x
  have view : (extend K₀ d (packed₀ x)).2.2 ∘ src = d ∘ source U (J:=Pin p) :=
    funext fun t => read_input K₀ d (packed₀ x) (source U t)
  have eq : (formula p U).eval (d ∘ source U) =
      SelectScan.flags a j z x.2.1 x.2.2.2.2 i x.2.2.1.1.2 :=
    slot_hit a j z i x.2.1 x.2.2.2.2 x.2.2.1.1.2
  have mv := place_moves (formula p U) src (boardAt N₀ K₀ sig) (workAt N₀ D (core_fits p U))
    (fun _ => distinct _ _ _) (fun _ _ => separate _ _ _)
    (fun _ => clear_board _ _ _) (work_inj _) h T (extend K₀ d (packed₀ x))
    (read_work _ _ _ _)
  erw [view,eq,write_board K₀ d (packed₀ x) sig] at mv
  change Moves _ _ (extend _ _ (packed₀ (step a j z i x)))
  rw [packed_step]
  exact mv

/-- The second sweep is evaluated on the updated register. Its operand
values are unchanged, including in the presence of digest collisions. -/
theorem logical (x : board) : Moves (run op₀) (E x) (E (step a j z i x)) := by
  have fwd := load_moves a sz j z i h T x (fun _ => false)
  have back := load_moves a sz j z i h T (step a j z i x) (payload x)
  simp only [Bool.false_xor] at fwd
  change Moves _ (extend K₀ (payload x) _) (extend K₀ (fun r => payload x r ^^ payload x r) _) at back
  simp only [Bool.xor_self] at back
  change Moves (Assembly.gate h T (AddressWire.run (L ++ C ++ L))) _ _
  rw [AddressWire.run_append,AddressWire.run_append]
  exact (fwd.next (core_moves a sz j z i h T x)).next back

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
