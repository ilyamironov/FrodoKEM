import FreeScriptIndexed
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical.HeaderGate
open Coherent.Synth (Hardware dummy)
variable {p : Profile} {R I K : Type} [Fintype R] [Fintype I] [Fintype K]

open SynthTransport (Rel CellAlong)
variable {h : Tape p} {T : Table p} {e : I → K} {g : K → R}

theorem cells_chain {a : List (Assembly.Cell p I)} {b : List (Assembly.Cell p K)}
    {c : List (Assembly.Cell p R)} (left : List.Forall₂ (CellAlong h T e) a b)
    (right : List.Forall₂ (CellAlong h T g) b c) :
    List.Forall₂ (CellAlong h T (g ∘ e)) a c := by
  induction left generalizing c with
  | nil => cases right; exact .nil
  | cons x _ ih =>
    cases right with
    | cons y tail =>
      exact .cons ⟨chain x.before y.before,chain x.test y.test,chain x.oracle y.oracle,
        fun i => (y.ready (e i)).trans (x.ready i)⟩ (ih tail)

theorem rel_chain {a : Assembly.Script p I} {b : Assembly.Script p K}
    {c : Assembly.Script p R} (left : Rel h T e a b) (right : Rel h T g b c) :
    Rel h T (g ∘ e) a c :=
  ⟨right.initial.trans (congrArg g left.initial),chain left.boot right.boot,
    cells_chain left.cells right.cells,chain left.decide right.decide,
    fun i => (right.event (e i)).trans (left.event i)⟩

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
variable (cx : Address (Derive p) (addressWidth p)) (ok : BitRecord.Select.Aligned cx)
variable {users widths : ℕ → ℕ} (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    {t : ℕ} (coin : Coins p t) (k : ℕ) (hk : SynthField.need p (widths j) ≤ k)
    (zero : R)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "P" => Hardware p W U Q k ℓ
local notation "D" => R × FreeDetect.Port p × P
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "ι" => (fun x : P => (zero,FreeDetect.clear p,x))
local notation "interpreter" => Coherent.Synth.body cx W Q k ℓ le_rfl coin z ok hk
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)

theorem indexed_script_ok (f : Program p D) (h : Tape p) (T : Table p)
    (he : PrivateCoins.eval coin = h) (ha : WidePort.answer coin = WidePort.specification h)
    (hf : Along ι ((interpreter).run T) (Assembly.gate h T f)) :
    SynthTransport.Rel h T (fun x => (initial p N,zero,FreeDetect.clear p,x))
      (Coherent.Synth.paddedScript cx ok a j cap z coin k hk) (indexed a j cap z k zero f) :=
  rel_chain (assemble_ok cx ok a j cap z coin k hk zero f h T he ha hf)
    (indexed_ok a j cap z k zero f h T)

end
end Frodo.Security.SeedOnly.UniformGate.Free
