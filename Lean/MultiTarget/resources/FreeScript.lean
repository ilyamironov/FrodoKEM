import FreePadSpec
import FreeDetectInspect
import FreeReindex

/-! Public assembly for an arbitrary instruction interpreter with extra scratch.
The script depends only on the public packet and the interpreter. Two
read-only auxiliary registers are borrowed by the public steps, while the
detector uses the private port and leaves the remaining scratch alone. -/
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

def publicPart (R : Type) [Fintype R] (a : Shared.Circuit p I) :
    Program p (R × FreeDetect.Port p × I) :=
  .block ((a.reserve (FreeDetect.Port p)).reserve R)

theorem publicPart_ok (a : Shared.Circuit p I) (zero : R) (h : Tape p) (T : Table p) :
    Along (fun x => (zero,FreeDetect.clear p,x)) (a.run T)
      (Assembly.gate h T (publicPart R a)) :=
  chain (spectator (FreeDetect.clear p) a T) (spectator zero _ T)

theorem extra_ok (a : Program p I) (zero : R) (h : Tape p) (T : Table p) :
    Along (Prod.mk zero) (Assembly.gate h T a) (Assembly.gate h T (a.reserve R)) := by
  unfold Assembly.gate
  rw [Program.lower_reserve]
  exact spectator _ _ _

def cascade (f : ℕ → Program p K) : ℕ → Program p K
  | 0 => .block (.fixed (LinearIsometryEquiv.refl ℂ _))
  | n+1 => .seq (f 0) (cascade (fun i => f (i+1)) n)

theorem cascade_ok (h : Tape p) (T : Table p) (e : I → K)
    (a : ℕ → Shared.Circuit p I) (b : ℕ → Program p K) (n : ℕ)
    (hb : ∀ i, Along e ((a i).run T) (Assembly.gate h T (b i))) :
    Along e ((Coherent.Synth.series a n).run T) (Assembly.gate h T (cascade b n)) := by
  induction n generalizing a b with
  | zero => exact fun _ _ eq => eq
  | succ n ih => exact (hb 0).then_gate (ih _ _ fun i => hb (i+1))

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
local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "pub" => Coherent.Synth.mark p W U cap Q k
local notation "emb" => Coherent.Synth.place (p:=p) (u:=U) W Q k ℓ

def dispatch (f : Program p D) (A : Pass) (i : ℕ) : Program p D :=
  let V := Coherent.Synth.ready W Q k ℓ (Coherent.Pins.instruction W Q k ℓ le_rfl z ops A i)
  .seq (publicPart R (.fixed V)) (.seq f (publicPart R (.fixed V.symm)))

def sweep (f : Program p D) (A : Pass) :=
  cascade (dispatch a j cap z k f A) (4*Q)

def viewMark (R : Type) [Fintype R] (m : Finset I) : Finset (R × FreeDetect.Port p × I) :=
  Finset.univ.filter (fun x => x.2.2 ∈ m)

theorem viewMark_ok (m : Finset I) (i : I) :
    (zero,FreeDetect.clear p,i) ∈ viewMark R m ↔ i ∈ m := by
  simp only [viewMark,Finset.mem_filter,Finset.mem_univ,true_and]

def cell (f : Program p D) (i : Fin (Q+Q)) : Assembly.Cell p D :=
  ⟨sweep a j cap z k f (.pre i.val),
   (FreeDetect.inspect a j cap z k (some i.val)).reserve R,
   sweep a j cap z k f (.post i.val),viewMark R pub⟩

def assemble (f : Program p D) : Assembly.Script p D where
  initial := ι (emb (Coherent.blank F₀ p W Q k ℓ))
  boot := .seq (publicPart R (Coherent.Synth.initCircuit p W U Q k ℓ)) (sweep a j cap z k f .boot)
  cells := List.ofFn (cell a j cap z k f)
  decide := (FreeDetect.inspect a j cap z k none).reserve R
  event := viewMark R pub

local notation "interpreter" => Coherent.Synth.body cx W Q k ℓ le_rfl coin z ok hk

theorem sweep_ok (f : Program p D) (h : Tape p) (T : Table p)
    (hf : Along ι ((interpreter).run T) (Assembly.gate h T f)) (A : Pass) :
    Along ι ((Coherent.Synth.paddedBlock cx ok a j cap z coin k ℓ hk A).run T)
      (Assembly.gate h T (sweep a j cap z k f A)) := by
  refine cascade_ok h T ι (Coherent.Synth.paddedIssue cx ok a j cap z coin k ℓ hk A)
    (dispatch a j cap z k f A) (4*Q) ?_
  intro i
  let V := Coherent.Synth.ready W Q k ℓ (Coherent.Pins.instruction W Q k ℓ le_rfl z ops A i)
  exact (publicPart_ok (.fixed V) zero h T).then_gate
    (hf.then_gate (publicPart_ok (.fixed V.symm) zero h T))

theorem assemble_ok (f : Program p D) (h : Tape p) (T : Table p)
    (he : PrivateCoins.eval coin = h) (ha : WidePort.answer coin = WidePort.specification h)
    (hf : Along ι ((interpreter).run T) (Assembly.gate h T f)) :
    SynthTransport.Rel h T ι (Coherent.Synth.paddedScript cx ok a j cap z coin k hk)
      (assemble a j cap z k zero f) := by
  have test (idx : Option ℕ) : Along ι ((Coherent.Synth.inspect a j cap z coin k idx).run T)
      (Assembly.gate h T ((FreeDetect.inspect a j cap z k idx).reserve R)) :=
    chain (FreeDetect.inspect_along a j cap z k idx coin h T he ha)
      (extra_ok _ zero h T)
  have walk := sweep_ok cx ok a j cap z coin k hk zero f h T hf
  refine ⟨rfl,(publicPart_ok (Coherent.Synth.initCircuit p W U Q k ℓ) zero h T).then_gate
    (walk .boot),?_,test none,viewMark_ok zero pub⟩
  exact SynthTransport.cells_ofFn (Coherent.Synth.paddedCells cx ok a j cap z coin k hk)
    (cell a j cap z k f) (fun i =>
      ⟨walk (.pre i.val),test (some i.val),walk (.post i.val),viewMark_ok zero pub⟩)

end
end Frodo.Security.SeedOnly.UniformGate.Free
