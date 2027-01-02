import MonitorBoardRouting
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
set_option maxHeartbeats 175000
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

namespace Compact.Machine.Select
open AddressWire.Install (Moves)
open PublicGen (ofFamily Expr)
open PublicGen.Traces (transfer_frame transfer_src transfer_dst wire_val)
open private PublicGen.Traces.within from MonitorTraceBits
open Hardware
open Control.Structural (Pass)
local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "d" => placeWidth a sz j
local notation "X" => ofFamily a sz
local notation "H" => 2*Q*Physical.entryWidth p W
local notation "Y" => Packed.Tick.payloadWidth p W U (4*Q)
local notation "L" => Routing.left.eval X j
local notation "D" => PublicGen.Expr.eval X (Routing.right p) j
local notation "src₀" => PublicGen.Expr.eval X (Routing.history p) j
local notation "wire₀" => Machine.wire a sz j
local notation "at₀" => PublicGen.Traces.wire d
local notation "word₀" => Detector.word a sz j z
local notation "cnot" => Routing.copyBits a sz j
local notation "swap₀" => Routing.swapBits a sz j
local notation "replace₀" => Detector.pinsSet a j (caps:=caps)
local notation "code₀" => a.code j (Wire.PublicData.keys (Prod.fst z))
local notation "fit₀" => a.uniform.length j (Wire.PublicData.keys (Prod.fst z))

local notation "ambient" => AddressWire.Space p (d+1)
local notation "load₀" => mounted a sz j z
local notation "reg₀" => localReg a sz j z
local notation "link₀" => Detector.link a sz j z

def slot (x : P) : ambient := (AddressWire.empty p,(initial p 0).1,load₀ x)

variable (A : Pass) (i : ℕ)
local notation "dev" => Packed.Tick.Sweep.board (Packed.rows z) (Physical.emptyEntry p W)
    (2*Q) code₀ fit₀ A i
local notation "atPin" => Detector.rankPin a j

theorem target (r : F₀) : wire₀ ((dev).dst r) = at₀ (L+(atPin r).val) := by
  rw [Machine.position]
  apply congrArg at₀
  change portWidth p+(H+(atPin r).val) = portWidth p+H+(atPin r).val
  exact (Nat.add_assoc _ _ _).symm

theorem mounted_pin (x : P) (r : F₀) :
    load₀ x (wire₀ ((dev).dst r)) = x.2.2.1 r := by
  rw [target,at_left]
  let e := (Rank.enum (Pulse.Payload.Pin p W U (4*Q))).symm.trans
    (finCongr (Pulse.Payload.pin_count p W U (4*Q)))
  exact congrArg x.2.2.1 (e.symm_apply_apply r)

private theorem outside (k : Fin (d+1))
    (h : ∀ r, wire₀ ((dev).dst r) ≠ k) : k.val < L ∨ L+Y ≤ k.val := by
  by_contra hn
  have bound : L+Y ≤ d := (Routing.fits a sz j).swapLeft
  obtain ⟨n,hn,e⟩ := PublicGen.Traces.within bound (k:=k) (by omega)
  let rank := (Rank.enum (Pulse.Payload.Pin p W U (4*Q))).symm.trans
    (finCongr (Pulse.Payload.pin_count p W U (4*Q)))
  obtain ⟨r,hr⟩ := rank.surjective ⟨n,hn⟩
  change atPin r = _ at hr
  apply h r
  rw [target,hr,e]

def toggle (x : P) (v : F₀ → Bool) := replace₀ x (fun r => x.2.2.1 r ^^ v r)

/-- An arbitrary payload XOR lifts to the physical word after the port
permutation. All other bits keep exactly their pre-update values. -/
theorem add (x : P) (v : F₀ → Bool) :
    AddressWire.Install.embed wire₀ (load₀ x)
      (AddressWire.empty p,Hardware.add (dev).dst (reg₀ x) v) =
        slot a sz j z (toggle a j (caps:=caps) x v) := by
  let t := fun r => x.2.2.1 r ^^ v r
  refine Prod.ext rfl (UniformGate.Placement.put_eq _ _ _ _ rfl ?_ ?_)
  · intro k
    by_cases hit : ∃ r, (dev).dst r = k
    · obtain ⟨r,rfl⟩ := hit
      rw [Hardware.add,Hardware.here]
      change (load₀ x (wire₀ ((dev).dst r)) ^^ v r) =
        load₀ (replace₀ x t) (wire₀ ((dev).dst r))
      rw [mounted_pin,mounted_pin]; rfl
    rw [Hardware.add,Hardware.other _ _ _ _ (not_exists.mp hit)]
    exact (frame a sz j z x t (wire₀ k) (outside a sz j z A i _
      (fun r e => not_exists.mp hit r ((wire₀).injective e)))).symm
  · intro k hk
    exact (frame a sz j z x t k (outside a sz j z A i _ (fun r => hk _))).symm

theorem empty_slot (x : P) :
    AddressWire.Install.embed wire₀ (load₀ x) (AddressWire.empty p,reg₀ x) =
      slot a sz j z x := by
  exact Prod.ext rfl (UniformGate.Placement.put_eq _ _ _ _ rfl (fun _ => rfl) (fun _ _ => rfl))

local notation "f₀" => Coherent.Pins.instruction W Q k₀ ℓ le_rfl z code₀ A i
local notation "gs" => SynthReader.Selector.forward W (2*Q) z code₀ fit₀ A i

def updated (x : P) := toggle a j (caps:=caps) x (f₀ x.2.2.2.2)

theorem involutive (x : P) :
    updated a j z A i (updated a j z A i x) = x := by
  simp [updated,toggle,Detector.pinsSet]

variable (h : Tape p) (T : Table p)
local notation "exec₀" => fun xs => Assembly.gate h T (AddressWire.run (AddressWire.Install.code wire₀
      (List.map AddressWire.Instr.legacy xs)))

private theorem scratch_ok (x : P) : ∀ b, (reg₀ x).2 ((dev).tmp b) = false := by
  intro b
  refine scratch a sz j z x ((dev).tmp b) ?_
  simp only [Packed.Tick.Sweep.board,Packed.Tick.Sweep.banks,
    Function.Embedding.coeFn_mk,finSumFinEquiv_apply_right]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

private theorem signals_ok (x : P) :
    (reg₀ x).2 ∘ (dev).src = Coherent.Pins.signals W Q k₀ ℓ le_rfl x.2.2.2.2 := by
  funext b
  simp only [Function.comp_apply,Packed.Tick.Sweep.board,Packed.Tick.Sweep.banks,
    Function.Embedding.coeFn_mk,finSumFinEquiv_apply_left,Function.Embedding.refl_apply]
  exact input a sz j z x b

private theorem local_moves (x : P) :
    let y := Hardware.add (dev).dst (reg₀ x) (f₀ x.2.2.2.2)
    Moves (Assembly.gate h T (block gs)) (reg₀ x) y ∧
    Moves (Assembly.gate h T (block (daggerBlock gs))) y (reg₀ x) := by
  have act := Coherent.Pins.physical W Q k₀ ℓ le_rfl z code₀ A i dev h T
    (reg₀ x) x.2.2.2.2 (scratch_ok a sz j z A i x) (signals_ok a sz j z A i x)
  dsimp only [Fetch.Pull] at act
  dsimp only [Moves,SynthReader.Selector.forward]
  exact act

private theorem local_lift (x : P) (xs : List (Op p N)) (b c : Register p N)
    (rel : Moves (Assembly.gate h T (block xs)) b c) :
    Moves ((exec₀) xs) (AddressWire.Install.embed wire₀ (load₀ x) (AddressWire.empty p,b))
      (AddressWire.Install.embed wire₀ (load₀ x) (AddressWire.empty p,c)) :=
  (rel.along (AddressWire.legacy_ok xs h T (AddressWire.empty p))).along
    (AddressWire.Install.logical wire₀ (load₀ x) (xs.map AddressWire.Instr.legacy) h T)

theorem moves (x : P) :
    Moves ((exec₀) gs) (slot a sz j z x) (slot a sz j z (updated a j z A i x)) ∧
    Moves ((exec₀) (daggerBlock gs)) (slot a sz j z (updated a j z A i x)) (slot a sz j z x) := by
  have cols := local_moves a sz j z A i h T x
  let y := Hardware.add (dev).dst (reg₀ x) (f₀ x.2.2.2.2)
  have both := And.intro (local_lift a sz j z h T x gs (reg₀ x) y cols.1)
    (local_lift a sz j z h T x (daggerBlock gs) y (reg₀ x) cols.2)
  unfold y at both
  rw [empty_slot,add] at both
  exact both

end Compact.Machine.Select
end
end Frodo.Security.SeedOnly.UniformGate.Free
