import SynthHash
import CoherentBody
import SynthFieldLayout
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Physical
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
open BitSparse.Packed (reserveSize Step)
open Wide.Common (layout)
open Wide.Common.Direct (execute)
variable (cx : Address (Derive p) (addressWidth p)) (w q k l : ℕ) (le : d ≤ 2*q) {t : ℕ}
    (coin : Coins p t) (T : Table p)
local notation "S" => reserveSize p w q k
local notation "H" => PrivateCoins.eval coin
local notation "E" => layout cx w q S l le
local notation "B" => 2*(q+q)+1

open SynthField (history_visible history_fixed)
open Source.Translate (reorder)
open WidePort (hashOut)
variable (h : Tape p)

private theorem enabled (a : Figure5QuantumCPA.Addr p) (b : PortT p)
    (r : QROM.Word (Figure5QuantumCPA.width p)) (y : Bits (w+1)) :
    let s := Source.Translate.split p
    let r' := QROM.wordXor r (delta (h a))
    ((b,a,(s r').1),concat ((s r').2,y)) =
      hashOut h ((b,a,(s r).1),concat ((s r).2,y)) := by
  dsimp only
  rw [split_bit]
  rfl

theorem digest_frame (x : Source.Wires p w) :
    reorder p w ((xorPort (QuantumMeasuredParallel.g1 (0 : Fin 1)) (Wire.splitTape p h).1).symm x) =
      conditional h false (reorder p w x) := by
  obtain ⟨⟨⟨b,a,r⟩,y⟩,rfl⟩ := (Source.view p w).symm.surjective x
  rcases a with a | (a | a)
  · exact enabled w h (.inl a) b r y
  · rfl
  · rfl

theorem final_frame (x : Source.Wires p w) :
    reorder p w ((xorPort (QuantumMeasuredParallel.finalHash (0 : Fin 1))
      (Wire.splitTape p h).2.2).symm x) = conditional h true (reorder p w x) := by
  obtain ⟨⟨⟨b,a,r⟩,y⟩,rfl⟩ := (Source.view p w).symm.surjective x
  rcases a with a | (a | a)
  · rfl
  · rfl
  · exact enabled w h (.inr (.inr a)) b r y

theorem with_suffix {n m : ℕ} (final : Bool) (x : Register p n) (y : Bits m) :
    ((conditional h final x).1,concat ((conditional h final x).2,y)) =
      conditional h final (x.1,concat (x.2,y)) := by
  unfold conditional
  cases tag final x.1.2.1 <;> rfl

local notation "N" => BitSparse.width p w q S+1
local notation "J" => Coherent.Space p w q k l
def hashGate (final : Bool) : Unitary J :=
  act fun _ => (WidePort.hashPins p N (Wide.extra p)).gate (gated coin final) p

theorem on_bus (final : Bool) (ψ : State J) (x : Register p N) :
    hashGate w q k l coin final ψ (Wide.Common.embed l x) =
      ψ (Wide.Common.embed l (conditional H final x)) := by
  rw [Wide.Common.embed,Wide.Common.embed,WidePort.Full.stored,WidePort.Full.stored]
  exact gated_at coin final (initial p (Wide.extra p)) x
    (WithLp.toLp 2 fun t => ψ ((fun _ => false),t))

local notation "baseWt" => SparseDB.right (Y:=Field p)
  (SparseDB.weight (X:=Derive p) (R:=Seed p) (Z:=Source.Wires p w))
local notation "L" => BitSparse.frame cx w q S le

theorem on_label {U : Unitary (Base p w)} (m : Move baseWt U)
    (f : Source.Wires p w → Source.Wires p w) (final : Bool)
    (pull : ∀ i, m.pull i = (i.1,f i.2.1,i.2.2))
    (frame : ∀ i, reorder p w (f i) = conditional H final (reorder p w i))
    (ψ : State J) (x : Label p w d) :
    hashGate w q k l coin final ψ ((E).label x) =
      ψ ((E).label ((Move.history (Entry p w) m d).pull x)) := by
  let y := (Move.history (Entry p w) m d).pull x
  let z := emptyEntry p w
  have hr : records z (2*q) y = records z (2*q) x := by
    funext i
    simp only [Physical.records,y,history_fixed]
  change hashGate w q k l coin final ψ (Wide.Common.embed l ((L).label x)) =
    ψ (Wide.Common.embed l ((L).label y))
  rw [on_bus]
  apply congrArg (fun t => ψ (Wide.Common.embed l t))
  change conditional H final (Physical.label cx _ _ _ _ z x) =
    Physical.label cx (2*(q+q)) (2*q) S (Classical.arbitrary _) z y
  have hv : Control.visible _ _ d y = m.pull (Control.visible _ _ d x) := history_visible m x
  simp only [Physical.label,hv,hr,pull,frame]
  exact (with_suffix H final _ _).symm

variable [NeZero u] (z : Packet p u c)
local notation "V" => Stage.context z H T
local notation "G" => Prod.fst (Wire.splitTape p H)
local notation "b₀" => Stage.blank p

theorem digest_label (j : ℕ) (ψ : State J) (x : Label p w d) :
    hashGate w q k l coin false ψ ((E).label x) =
      ψ ((E).label ((digest V T G b₀ w d j).pull x)) := by
  let P := QuantumMeasuredParallel.g1 (p:=p) (W:=PortT p × Bits (w+1)) (0 : Fin 1)
  exact on_label cx w q k l le coin (Move.spectator (Field p) (localPort (w:=w) P G))
    (xorPort P G).symm false (fun _ => rfl) (digest_frame w H) ψ x

theorem final_label (ψ : State J) (x : Label p w d) :
    hashGate w q k l coin true ψ ((E).label x) =
      ψ ((E).label ((lastHash V w d).pull x)) := by
  let P := QuantumMeasuredParallel.finalHash (p:=p) (W:=PortT p × Bits (w+1)) (0 : Fin 1)
  let g := (Wire.splitTape p H).2.2
  exact on_label cx w q k l le coin (Move.spectator (Field p) (localPort (w:=w) P g))
    (xorPort P g).symm true (fun _ => rfl) (final_frame w H) ψ x

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
