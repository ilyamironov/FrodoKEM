import SynthIndexed
import SynthPass
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Read
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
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
open BitSparse.Packed (reserveSize)
variable (cx : Address (Derive p) (addressWidth p)) (ok : BitRecord.Select.Aligned cx)
variable {users widths : ℕ → ℕ}
    (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    {t : ℕ} (coin : Coins p t) (T : Table p) (k : ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "h₀" => PrivateCoins.eval coin
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "R" => Routed.Joint.programs a j cap z h₀ T
local notation "Z" => Physical.emptyEntry p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "F₀" => Pins.Code p W U Q
-- Keep the instruction alphabet's function space identical to the one
-- in the generic reversible multiplexer, including its finite enumeration.
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _

variable (hk : SynthField.need p (widths j) ≤ k)
local notation "J" => Coherent.Space p W Q k ℓ
local notation "P" => Hardware p W U Q k ℓ
local notation "C" => SynthScan.Scratch p (2*(Q+Q)+2)
local notation "D" => Val (addressWidth p) → Bool
local notation "emb" => place (p:=p) (u:=U) W Q k ℓ
local notation "mp" => place_inj (p:=p) (u:=U) W Q k ℓ
open SynthReader.Selector (Phase pass)
open Source.Adaptive.Readout.Packed.Tick.Sweep (wires)
open Physical.HeaderGate (Along)
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "stage" => Routed.Joint.programs a j cap z (fun _ => Stage.blank p) (dummy p)
local notation "n₀" => Routed.Joint.Run.height stage
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q n₀
local notation "S₀" => Register p N
local notation "ι" => (fun x : P => (initial p N,x))

variable {I K : Type} [Fintype I] [Fintype K]

structure Match (e : I → K) (a : Shared.Circuit p I) (b : Shared.Circuit p K) : Prop where
  price : ∀ x y, b.charge x y = a.charge x y
  link : ∀ T, Along e (a.run T) (b.run T)

theorem seq {e : I → K} {a c : Shared.Circuit p I} {b d : Shared.Circuit p K}
    (h : Match e a b) (g : Match e c d) : Match e (.seq a c) (.seq b d) :=
  ⟨fun x y => congrArg₂ Nat.add (h.price x y) (g.price x y),
    fun T => (h.link T).then_gate (g.link T)⟩

theorem inactive (b : Shared.Circuit p I) (s : K) :
    Match (fun i => (s,i)) b (b.reserve K) := by
  refine ⟨b.reserve_charge K,?_⟩
  intro T
  rw [Shared.Circuit.reserve_run]
  intro x y eq i
  change b.run T (WithLp.toLp 2 (fun j => y (s,j))) i = _
  exact congrArg (fun v => b.run T v i) (show WithLp.toLp 2 (fun j => y (s,j)) = x by
    ext j; exact eq j)

theorem walk (f : ℕ → Shared.Circuit p I) (g : ℕ → Shared.Circuit p K) (m : ℕ)
    {e : I → K} (h : ∀ i, i < m → Match e (f i) (g i)) :
    Match e (series f m) (series g m) := by
  induction m generalizing f g with
  | zero => exact ⟨fun _ _ => rfl,fun _ _ _ eq => eq⟩
  | succ m ih =>
    exact seq (h 0 (Nat.zero_lt_succ m))
      (ih _ _ (fun i hi => h (i+1) (Nat.succ_lt_succ hi)))

def nop : Shared.Circuit p I := .fixed (LinearIsometryEquiv.refl ℂ _)

theorem recovered (e : I → K) (a : Shared.Circuit p I) (b : Option (Shared.Circuit p K))
    (got : ∃ G, b = some G ∧ (∀ x y, G.charge x y = a.charge x y) ∧
      ∀ T, Along e (a.run T) (G.run T)) :
    Match e a (b.getD nop) := by
  obtain ⟨G,rfl,h,g⟩ := got
  exact ⟨h,g⟩

def fetch (b : Phase Q) (i : Fin (4*Q)) :=
  SynthReader.Selector.readTick W n₀ Q k ℓ (stage).fits z ops fit b i
    (body cx W Q k ℓ (stage).fits coin z ok hk)

def atTick (b : Phase Q) (i : ℕ) : Shared.Circuit p (S₀ × P) :=
  if h : i < 4*Q then (fetch cx ok a j cap z coin k hk b ⟨i,h⟩).getD nop else nop

theorem tick_match (b : Phase Q) (i : ℕ) (hi : i < 4*Q) :
    Match ι (issue cx ok a j cap z coin k ℓ hk (SynthReader.Selector.pass b) i)
      (atTick cx ok a j cap z coin k hk b i) := by
  rw [atTick,dite_eq_left hi]
  exact recovered _ _ _ (SynthReader.Selector.linked W n₀ Q k ℓ (stage).fits z ops fit
    b ⟨i,hi⟩ cx ok hk coin)

def whole (b : Phase Q) := series (atTick cx ok a j cap z coin k hk b) (4*Q)

theorem run (b : Phase Q) :
    Match ι (blockFor cx ok a j cap z coin k ℓ hk (SynthReader.Selector.pass b))
      (whole cx ok a j cap z coin k hk b) :=
  walk _ _ _ (tick_match cx ok a j cap z coin k hk b)

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Read
