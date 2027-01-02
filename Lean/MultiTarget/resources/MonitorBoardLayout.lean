import MonitorBoardWidth
import AddressCounters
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
open Compact.Placement
local notation "D" => WideRead.Board.width p W U cap Q S
local notation "d" => placeWidth a sz j

section
variable {A Dv : Type} {bit : A → Bool} {n m b : ℕ}

/-- The rightmost work interval in the public placement, before the extra
scratch wire. This predicate also remembers the represented word. -/
private structure Suffix (l : PortMap A bit m) (v : A → Bits n) : Prop where
  fits : n ≤ m
  read : ∀ x (i : Fin n) (j : Fin m), j.val = m-n+i.val → l.put x j = v x i

variable {l : PortMap A bit m} {v : A → Bits n}

private theorem Suffix.left (c : Dv ↪ Bits b) (a : Suffix l v) :
    Suffix (l.left c) (fun x => v x.2) := by
  have ht := a.fits
  refine ⟨by omega,?_⟩
  intro x i j hj
  let t : Fin m := ⟨m-n+i.val,by omega⟩
  have e : j = Fin.natAdd b t := Fin.ext (show j.val = b+(m-n+i.val) by omega)
  rw [e]
  exact (Physical.Suffix.high (c x.1) (l.put x.2) t).trans (a.read x.2 i t rfl)

private theorem Suffix.move (c : Dv ≃ A) (a : Suffix l v) :
    Suffix (l.move c) (fun x => v (c x)) :=
  ⟨a.fits,fun x i j h => a.read (c x) i j h⟩

private theorem Suffix.resize (e : m = b) (a : Suffix l v) :
    Suffix (l.resize e) v := by subst b; exact a

private theorem Suffix.placed (a : Suffix l v) (h : n ≤ m) (p : Profile) (x₀ x : A)
    (hz : v x₀ = (fun _ => false)) (i : Fin n) :
    (l.embed p x₀ x).2 (AddressWire.Install.high h i) = v x i := by
  let j : Fin m := ⟨m-n+i.val,by omega⟩
  change concat ((fun k => xor (l.put x k) (l.put x₀ k)),fun _ : Fin 1 => false)
    (Fin.castAdd 1 j) = _
  rw [Physical.Suffix.low,a.read x i j rfl,a.read x₀ i j rfl,hz]
  simp

private theorem suffix_bus (n : ℕ) : Suffix (bus n) (fun x => x) := by
  refine ⟨le_rfl,?_⟩
  intro x i j hj
  rw [show j = i from Fin.ext (by omega)]
  rfl

private theorem suffix_tail (p : Profile) (n l : ℕ) :
    Suffix (tailMap p n l) (fun x => (Wide.Common.view p n l x).2.2) :=
  (((suffix_bus ((portWidth p+n)+l)).left (portCode p)).left
    (raw (Wide.extra p))).move (Wide.Common.view p n l)

private theorem blank_view (p : Profile) (n l : ℕ) :
    (Wide.Common.view p n l (Wide.Common.blank p n l)).2.2 = fun _ => false := by
  have empty : Fetch.view p (portWidth p+n) (portWidth p+2)
      (fun _ => false,initial p _) = initial p _ := Prod.ext rfl Physical.concat_zero
  change concat (((Fetch.view p (portWidth p+n) (portWidth p+2)).symm
      (initial p _)).1,fun _ : Fin (l+1) => false) = _
  rw [← empty,Equiv.symm_apply_apply]
  exact Physical.concat_zero

end

/-- Read the precise physical register visible to the detector, including
its own header, before placing the work bits. -/
def board (x : Z) : Register p (D+1) :=
  (WideRead.Board.view p W U cap Q S x.2.2.2.2.2.2.2).2

private theorem board_suffix :
    Suffix (layoutBoard a sz j) (fun x => (board a j (caps:=caps) x).2) := by
  unfold layoutBoard
  apply Suffix.resize
  let t := suffix_tail p (WideRead.span p W Q S) ℓ
  let s := ((t.left (raw (rowBits p))).left (pins p W U Q)).left (addr (addressWidth p))
  let u := s.left (Placement.scan p (2*(Q+Q)+2))
  exact ((u.left (port p)).left (aux p U)).left (UniformGate.binary p N)

theorem board_zero :
    (board a j (caps:=caps) (run a sz j z).initial).2 = fun _ => false := by
  rw [run_eq]
  exact blank_view p (WideRead.span p W Q S) ℓ

/-- The initial XOR encoding introduces no mask on this interval. -/
theorem read (x : Z) (i : Fin (D+1)) :
    (register a sz j z x).2 (wires a sz j i) = (board a j (caps:=caps) x).2 i :=
  (board_suffix a sz j).placed (fit a sz j) p _ x (board_zero a sz j z) i

theorem signal : wires a sz j (Fin.last D) = indicator a sz j :=
  AddressWire.Install.high_last (fit a sz j) _ (Wired.indicator_final a sz j)

/-- With the borrowed header blank, the literal common register is the
spectator embedding used by the gate transport proof. -/
theorem entry (x : Z) (hb : (board a j (caps:=caps) x).1 = (initial p 0).1) :
    AddressWire.Install.embed (wires a sz j) (register a sz j z x).2
      (AddressWire.empty p,board a j (caps:=caps) x) = Wired.embed a sz j z x :=
  Prod.ext rfl (UniformGate.Placement.put_eq _ _ _ _ hb
    (fun i => (read a sz j z x i).symm) (fun _ _ => rfl))

end Compact.Detector
end
end Frodo.Security.SeedOnly.UniformGate.Free
