import MonitorFive
import MonitorRegister

/-! The middle instruction is specified on live columns only. Every
selector, port transfer and inverse selector in that condition is the
one emitted by the machine. The detector is verified separately on the
same encoding. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open Physical
open QuantumDecapInstrument.Sequence
open Coherent (source_fits source_within inner_within passes)
open Coherent.Synth (norm_input plan_parts)
open private basis_of_run from SynthBasis
open AddressWire.Factory (Block)
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower

variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

/-- An execution mode interprets concatenation by sequential composition. -/
structure Executes {w : ℕ} (h : Tape p) (T : Table p) (f : AddressWire.Mode p w) : Prop where
  empty : gate h T (f []) = LinearIsometryEquiv.refl ℂ _
  append : ∀ x y, gate h T (f (x++y)) = (gate h T (f x)).trans (gate h T (f y))

theorem logical (h : Tape p) (T : Table p) (w : ℕ) :
    Executes h T (w:=w) AddressWire.run :=
  ⟨rfl,fun x y => AddressWire.run_append x y h T⟩

theorem physical {t : ℕ} (c : Coins p t) (T : Table p) (w : ℕ) :
    Executes (PrivateCoins.eval c) T (w:=w) (AddressWire.seeded c) :=
  ⟨rfl,fun x y => AddressWire.compile_append c T x y⟩

theorem Executes.series {w : ℕ} {h : Tape p} {T : Table p} {f : AddressWire.Mode p w}
    (e : Executes h T f) (xs : ℕ → Block p w) (n : ℕ) :
    gate h T (f (List.ofFn fun j : Fin n => xs j.val).flatten) =
      Control.Structural.chain (fun j => gate h T (f (xs j))) n := by
  induction n generalizing xs with
  | zero => exact e.empty
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,e.append,Control.Structural.chain]
    exact congrArg ((gate h T (f (xs 0))).trans ·) (ih (fun i => xs (i+1)))

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (b : Engine a sz)
    (j : ℕ) (z : Packet p (users j) (caps j)) (h : Tape p) (T : Table p)
local notation "cap" => caps j
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "R" => Routed.Joint.programs a j cap z h T
local notation "Z" => Physical.emptyEntry p W
local notation "E" => Detector.layout a sz j z h T
local notation "L" => image a sz b j z
local notation "d" => placeWidth a sz j
local notation "v₀" => Branch.put (Stage.blank p)
  (emptyInit (EuclideanSpace.single (Source.blank p W false) 1) : State (Cells p W))
local notation "bound" => 2*(Q+Q)
variable (f : AddressWire.Mode p (placeWidth a sz j))

/-- One selected instruction, with its actual surrounding gates, on
one live basis input. There is no correctness requirement on an
unreachable instruction or a dirty detector workspace. -/
def TickColumns : Prop :=
  ∀ mode pos (A : Pass), PublicGen.Selector.phaseAt [0,pos,mode] = A →
    Routed.Ready (Q+Q) A → ∀ i, i < 4*Q → ∀ x : Label p W (R).height,
    Control.Structural.live (SparseDB.right SparseDB.weight) (R).tree (R).height bound A i x →
    gate h T (f ((L).step mode pos i)) ((E).pack (EuclideanSpace.single x 1)) =
      (E).pack ((Control.Structural.tick (R).tree (R).height A i).eval Z (EuclideanSpace.single x 1))

variable {f}
theorem sweep (ev : Executes h T f) (ok : TickColumns a sz b j z h T f)
    (mode pos : ℕ) (A : Pass) (e : PublicGen.Selector.phaseAt [0,pos,mode] = A)
    (ha : Routed.Ready (Q+Q) A)
    (v : State (Label p W (R).height)) (hv : SparseDB.Within (Physical.cost p W (R).height) bound v) :
    gate h T (f ((L).phase mode pos)) ((E).pack v) =
      (E).pack (Control.Structural.play Z (R).tree (R).height A (4*Q) v) := by
  rw [AddressWire.Factory.Image.phase,AddressWire.Factory.sweep,ev.series]
  refine Coherent.passes E (fun i => (Control.Structural.tick (R).tree (R).height A i).eval Z)
    (fun i => gate h T (f ((L).step mode pos i)))
    (Control.Structural.live (SparseDB.right SparseDB.weight) (R).tree (R).height bound A) (4*Q) ?_ v ?_
  · intro i hi x hx
    exact ⟨ok mode pos A e ha i hi x hx,
      tick_live _ Z _ _ _ A i (BitSparse.valid a j cap z h T) x hx⟩
  · intro x hx
    rw [Control.Structural.live]
    exact Nat.le_of_not_gt (fun g => hx (hv x g))

theorem phase (ev : Executes h T f) (ok : TickColumns a sz b j z h T f)
    (mode pos : ℕ) (A : Pass) (e : PublicGen.Selector.phaseAt [0,pos,mode] = A)
    (ha : Routed.Ready (Q+Q) A) :
    BasisGate E (Control.Structural.play Z (R).tree (R).height A (4*Q))
      (gate h T (f ((L).phase mode pos))) :=
  basis_of_run _ _ _ (sweep a sz b j z h T ev ok mode pos A e ha)

def Starts (f : AddressWire.Mode p d) : Prop :=
  prepared (gate h T (f (Routing.init a sz j))) (AddressWire.empty p,initial p (d+1)) =
    (E).pack (Control.blank Z v₀ (R).height)

def Tests (f : AddressWire.Mode p d) : Prop :=
  ∀ idx, BasisTest E (Control.Structural.event z.1.candidate (R).tree (R).height idx)
    (gate h T (f (Detector.code a sz j z idx))) (AddressWire.signal p (indicator a sz j))

theorem basis (base : Ietf.Primitives) (ev : Executes h T f)
    (init : Starts a sz j z h T f) (ok : TickColumns a sz b j z h T f) (tests : Tests a sz j z h T f) :
    BasisParts E h T z.1.candidate
      (Control.compile (R).tree (source_fits a j cap z h T base) v₀ (norm_input p W) Z).plan
      (AddressWire.interpret f (listing a sz b j z)) := by
  let cells (i : Fin (Q+Q)) : Assembly.Cell p (AddressWire.Space p (d+1)) :=
    ⟨f ((L).phase 1 i.val),f ((L).detect (some i.val)),f ((L).phase 2 i.val),
      AddressWire.signal p (indicator a sz j)⟩
  refine plan_parts z.1.candidate (R).tree (source_fits a j cap z h T base)
    (source_within a j cap z h T) v₀ (norm_input p W) Z E h T _ cells ?_ ?_ ?_ ?_ ?_ ?_
  · change List.map _ (List.ofFn _) = _
    rw [List.map_ofFn]
    rfl
  · change prepared (gate h T (f (Routing.init a sz j ++ (L).phase 0 0))) _ = _
    rw [ev.append]
    exact (congrArg (gate h T (f ((L).phase 0 0))) init).trans
      (sweep a sz b j z h T ev ok 0 0 .boot rfl (Or.inl rfl) _
        (live_mono (SparseDB.blank_within Z (inner_within p W) (R).height) (Nat.zero_le _)))
  · exact fun i => phase a sz b j z h T ev ok 1 i.val _ rfl (.inr ⟨i,.inl rfl⟩)
  · exact fun i => phase a sz b j z h T ev ok 2 i.val _ rfl (.inr ⟨i,.inr rfl⟩)
  · exact fun i => tests (some i.val)
  · exact tests none

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
