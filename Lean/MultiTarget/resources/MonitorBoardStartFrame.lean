import MonitorBoardBasis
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
set_option maxHeartbeats 530000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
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
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "valid" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact.Detector
open AddressWire.Install (Moves)
open WideRead.Board (outcome before)
local notation "D" => WideRead.Board.width p W U cap Q S
local notation "d" => placeWidth a sz j
local notation "Reg" => Register p (WideRead.span p W Q S)
local notation "target" => AddressWire.Space p (d+1)

local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "inj" => Coherent.Synth.place_inj (p:=p) (u:=U) W Q k₀ ℓ

open Compact.Placement (PortMap tailMap packBoard)
open Physical.Suffix

section
variable {A Dv : Type} {bit : A → Bool} {n m b : ℕ}

/-- The startup embedding agrees with the all-zero reference to the left
of the detector, including every dormant auxiliary bank. -/
private def SamePrefix (l : PortMap A bit m) (x y : A) (n : ℕ) :=
  ∀ j : Fin m, j.val+n < m → l.put x j = l.put y j

variable {l : PortMap A bit m}

private theorem SamePrefix.left (c : Dv ↪ Bits b) {x y : Dv × A}
    (head : x.1 = y.1) (a : SamePrefix l x.2 y.2 n) :
    SamePrefix (l.left c) x y n := by
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i _
    exact (low (c x.1) (l.put x.2) i).trans
      ((congrArg (fun z => c z i) head).trans (low (c y.1) (l.put y.2) i).symm)
  · intro i hi
    rw [Fin.val_natAdd] at hi
    exact (high (c x.1) (l.put x.2) i).trans
      ((a i (by omega)).trans (high (c y.1) (l.put y.2) i).symm)

private theorem SamePrefix.move (c : Dv ≃ A) {x y : Dv}
    (a : SamePrefix l (c x) (c y) n) : SamePrefix (l.move c) x y n := a

private theorem SamePrefix.resize (e : m = b) {x y : A}
    (a : SamePrefix l x y n) : SamePrefix (l.resize e) x y n := by subst b; exact a

private theorem SamePrefix.zero (p : Profile) (h : n ≤ m) {x y : A}
    (a : SamePrefix l x y n) (i : Fin (m+1)) (off : ∀ b, AddressWire.Install.high h b ≠ i) :
    (l.embed p y x).2 i = false := by
  revert off
  refine Fin.addCases (m:=m) (n:=1) ?_ ?_ i
  · intro k hk
    have small : k.val + n < m := by
      by_contra hn
      let t : Fin n := ⟨k.val-(m-n),by omega⟩
      apply hk t
      apply Fin.ext
      rw [AddressWire.Install.high_val,Fin.val_castAdd]
      dsimp only [t]
      omega
    change concat ((fun t => xor (l.put x t) (l.put y t)),fun _ : Fin 1 => false)
      (Fin.castAdd 1 k) = false
    rw [low,a k small,Bool.xor_self]
  · intro k _
    change concat ((fun t => xor (l.put x t) (l.put y t)),fun _ : Fin 1 => false)
      (Fin.natAdd m k) = false
    rw [high]

private theorem same_tail (p : Profile) (n l : ℕ) (v : Register p n) :
    SamePrefix (tailMap p n l) (Wide.Common.embed l v) (Wide.Common.blank p n l)
      ((portWidth p+n)+(l+1)) := by
  have empty : Fetch.view p (portWidth p+n) (portWidth p+2)
      (fun _ => false,initial p _) = initial p _ := Prod.ext rfl Physical.concat_zero
  have top : (Wide.Common.view p n l (Wide.Common.blank p n l)).1 = fun _ => false := by
    change ((Fetch.view p (portWidth p+n) (portWidth p+2)).symm (initial p _)).2.2 = _
    rw [← empty,Equiv.symm_apply_apply]
    rfl
  unfold tailMap
  apply SamePrefix.move
  rw [Wide.Common.view_label]
  refine SamePrefix.left _ top.symm ?_
  refine SamePrefix.left _ rfl ?_
  intro j hj
  omega

end

private theorem initial_prefix (v : Reg) :
    SamePrefix (layoutBoard a sz j) (placed a j (caps:=caps) v)
      (run a sz j z).initial (D+1) := by
  rw [run_eq]
  unfold layoutBoard
  apply SamePrefix.resize
  dsimp only [packBoard,placed,executable,indexed,assemble,Coherent.Synth.place,
    Coherent.Synth.cleared,Coherent.blank,Coherent.clean]
  iterate 7 refine SamePrefix.left _ rfl ?_
  exact same_tail p (WideRead.span p W Q S) ℓ v

/-- Sparse source labels placed on the common register consume no bits
outside the chosen detector interval. -/
theorem initial_off (v : Reg) (i : Fin (d+1))
    (off : ∀ l, wires a sz j l ≠ i) :
    (register a sz j z (placed a j (caps:=caps) v)).2 i = false := by
  exact SamePrefix.zero p (fit a sz j) (initial_prefix a sz j z v) i off

theorem initial_on (v : Reg) (i : Fin (D+1)) :
    (register a sz j z (placed a j (caps:=caps) v)).2 (wires a sz j i) =
      (before W U cap Q S v).2 i := by
  rw [read,placed_board]

end Compact.Detector
end
end Frodo.Security.SeedOnly.UniformGate.Free
