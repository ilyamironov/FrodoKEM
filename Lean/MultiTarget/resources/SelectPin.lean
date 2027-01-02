import MonitorBoardPorts

/-! Recover the selected value and clean selector workspace directly on
the common register. These facts impose no assumption on the auxiliary
bank, the scanner flags, the payload, or the stored source state. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact.Machine.SelectPin
local notation "d" => placeWidth a sz j

open Compact.Placement (tailMap raw pins addr port aux)
open Physical.Suffix

open PublicGen (ofFamily)
open PublicGen.Traces (wire wire_val)
local notation "X" => ofFamily a sz
local notation "dst₀" => PublicGen.Expr.eval X (Routing.right p) j
open private Detector.Window Detector.Window.left Detector.Window.resize
  Detector.Window.first Detector.Window.at_reg Detector.right_eq Detector.selector_window
  from MonitorBoardPorts

private theorem result_bits {n : ℕ} (pick : Val n → Bool) (i : Fin (1+n)) :
    addr n pick i = BitRecord.Select.resultBits pick i := by
  let f := ((Equiv.sumCongr (Equiv.ofUnique Unit (Fin 1)) (Equiv.refl (Fin n))).trans finSumFinEquiv)
  obtain ⟨e,rfl⟩ := f.surjective i
  change pick (f.symm (f e)) = _
  rw [f.symm_apply_apply]
  cases e with
  | inl x => exact (low (fun _ : Fin 1 => pick (.inl ())) (fun i => pick (.inr i)) _).symm
  | inr i => exact (high (fun _ : Fin 1 => pick (.inl ())) (fun i => pick (.inr i)) i).symm

private theorem selected_window :
    Detector.Window (layoutBoard a sz j) (dst₀ - (1+addressWidth p))
      (fun x => addr (addressWidth p) x.2.2.2.2.1) := by
  have cut (b c f g n : ℕ) : b+(c+(f+(g+(n+0)))) - n = b+(c+(f+(g+0))) := by omega
  rw [Detector.right_eq,cut]
  unfold layoutBoard
  apply Detector.Window.resize
  let tail := ((tailMap p (WideRead.span p W Q S) ℓ).left (raw (rowBits p))).left (pins p W U Q)
  let first := Detector.Window.first (l:=tail) (addr (addressWidth p))
  let fl := Detector.Window.left (Placement.scan p (2*(Q+Q)+2)) first
  exact Detector.Window.left (UniformGate.binary p N)
    (Detector.Window.left (aux p U) (Detector.Window.left (port p) fl))

local notation "Z₀" => Register p N × Aux p U × Port p × P

private theorem read_selected (y : Z₀) (i : Fin (1+addressWidth p))
    (room : dst₀ - (1+addressWidth p) + (1+addressWidth p) ≤ d) :
    (register a sz j z y).2 (wire d (dst₀ - (1+addressWidth p) + i.val)) =
      addr (addressWidth p) y.2.2.2.2.1 i := by
  refine Detector.Window.at_reg (selected_window a sz j) p (run a sz j z).initial y ?_ room i
  rw [run_eq]
  rfl

private theorem read_selector (y : Z₀) (i : Fin N) :
    (register a sz j z y).2 (wire d (portWidth p+i.val)) = y.1.2 i := by
  have win : Detector.Window (layoutBoard a sz j) (portWidth p) (fun x => x.1.2) := by
    unfold layoutBoard
    apply Detector.Window.resize
    exact Detector.selector_window p N
  have room : portWidth p+N ≤ d := by
    rw [placeWidth_eq]; exact Nat.le_add_right (selectorBits p W U cap Q) _
  have hz : (run a sz j z).initial.1.2 = (fun _ => false) := by rw [run_eq];rfl
  exact Detector.Window.at_reg win p (run a sz j z).initial y hz room i

private theorem wire_at {m n b : ℕ} (fit : b+n ≤ m)
    (i : Fin n) (k : Fin (m+1)) (hk : k.val = b+i.val) : k = wire m (b+i.val) := by
  exact Fin.ext (hk.trans (wire_val (show b+i.val < m by omega)).symm)

private theorem selector_at {m n b : ℕ} (fit : b+n ≤ m) (size : 2 ≤ n)
    (k : Fin (m+1)) (hk : k.val = b ∨ k.val = b+1) : ∃ i : Fin n, k = wire m (b+i.val) :=
  ⟨⟨k.val-b,by omega⟩,wire_at fit _ k (by dsimp only; omega)⟩

private theorem width (p : Profile) (w u c q n : ℕ) :
    2 ≤ Packed.Tick.Sweep.wires p w u c q n := by
  unfold Packed.Tick.Sweep.wires Packed.Tick.payloadWidth Pulse.Payload.width
  omega

private theorem room :
    dst₀ - (1+addressWidth p) + (1+addressWidth p) ≤ d := by
  have size : 1+addressWidth p ≤ dst₀ := by
    rw [Detector.right_eq]
    omega
  rw [Nat.sub_add_cancel size]
  exact (Nat.le_add_right _ _).trans (Routing.fits a sz j).swapRight

theorem selected (aux₀ : Aux p U) (x : P) (i : Fin (1+addressWidth p)) (k : Fin (d+1))
    (hk : k.val = dst₀ - (1+addressWidth p) + i.val) :
    (Wired.embed a sz j z (initial p N,aux₀,clear p,x)).2.2 k = BitRecord.Select.resultBits x.2.1 i := by
  have fit := room a sz j
  obtain rfl := wire_at fit i k hk
  have eq := read_selected a sz j z (initial p N,aux₀,clear p,x) i fit
  exact eq.trans (result_bits x.2.1 i)

theorem selector_zero (aux₀ : Aux p U) (x : P) (k : Fin (d+1)) (hk : k.val = portWidth p ∨ k.val = portWidth p + 1) :
    (Wired.embed a sz j z (initial p N,aux₀,clear p,x)).2.2 k = false := by
  have fit : portWidth p+N ≤ d := by
    rw [placeWidth_eq]; exact Nat.le_add_right (selectorBits p W U cap Q) _
  obtain ⟨i,rfl⟩ := selector_at fit (width p W U cap Q (2*Q)) k hk
  exact read_selector a sz j z (initial p N,aux₀,clear p,x) i

end Compact.Machine.SelectPin
end
end Frodo.Security.SeedOnly.UniformGate.Free
