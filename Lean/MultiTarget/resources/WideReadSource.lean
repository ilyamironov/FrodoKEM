import WideReadColumn
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

open Hardware QuantumChallengeCell
variable {q : ℕ}

abbrev span (p : Profile) (w q k : ℕ) := BitSparse.width p w q k + 1
abbrev domain (p : Profile) (w u q k : ℕ) := Shadow.Pins p u (span p w q k)

def wire (p : Profile) (w q k : ℕ) (i : Fin (span p w q k)) : domain p w u q k :=
  .inl (Fin.natAdd (portWidth p) i)

def work (p : Profile) (w q k : ℕ) (i : Fin (w+1)) : domain p w u q k :=
  wire p w q k (Fin.castAdd (Physical.extra p w (addressWidth p) (2*(q+q)) (2*q) k + 1) (Fin.natAdd (Translate.spill p) i))

def dirty (p : Profile) (w q k : ℕ) : domain p w u q k :=
  wire p w q k (Fin.natAdd (Translate.width p w)
    (Fin.castSucc (Fin.castAdd _ (0 : Fin 1))))

def history (p : Profile) (w q k : ℕ) (i : Packed.HistoryPin p w (2*q)) : domain p w u q k :=
  wire p w q k (Fin.natAdd (Translate.width p w)
    (Fin.castSucc (Fin.natAdd 1 (Fin.natAdd (8*p.secBytes)
      (Fin.natAdd (Physical.tableWidth p (addressWidth p) (2*(q+q))) (Fin.castAdd k i))))))

theorem history_inj (p : Profile) (w u q k : ℕ) :
    Function.Injective (history p w q k (u:=u)) := by
  intro i j e
  simp [history,wire] at e
  exact e

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (cx : Address (Derive p) (addressWidth p)) (k : ℕ)
  (z : Packet p u c) (h : Tape p) (T : Table p)
  (le : n ≤ 2*q) (x : Physical.Label p w n)

def raw := (BitSparse.frame cx w q k le).label x

def source := Shadow.values (raw cx k le x) (bank z.1.keys h T)

theorem wire_ok (i : Fin (span p w q k)) :
    source cx k z h T le x (wire p w q k i) = (raw cx k le x).2 i := by
  change concat (portCode p (raw cx k le x).1,(raw cx k le x).2) (Fin.natAdd _ i) = _
  exact high _ _ _

theorem work_ok (i : Fin (w+1)) :
    source cx k z h T le x (work p w q k i) = (Control.visible _ _ n x).2.1.2.2.2 i := by
  rw [work,wire_ok]
  simp only [raw,BitSparse.frame,Physical.layout,Physical.label,Translate.reorder,
    Equiv.trans_apply,Translate.extend]
  erw [low]
  let y := (view p w) (Control.visible _ _ n x).2.1
  exact high ((Translate.divide p y.1).2) y.2 i

theorem dirty_ok : source cx k z h T le x (dirty p w q k) =
    decide ((Control.visible _ _ n x).1 ≠ Classical.arbitrary _) := by
  rw [dirty,wire_ok]
  simp only [raw,BitSparse.frame,Physical.layout,Physical.label,Physical.extras]
  erw [high,low,low]

theorem history_ok :
    source cx k z h T le x ∘ history p w q k =
      Physical.records (Physical.emptyEntry p w) (2*q) x := by
  funext i
  rw [Function.comp_apply,history,wire_ok]
  simp only [raw,BitSparse.frame,Physical.layout,Physical.label,Physical.extras]
  erw [high,low,high,high,high,low]


variable [NeZero u]

/-- Routing from the physical shadow and the two computed outputs.
A constant false bit supplies a clean pre-key reply bus. -/
def assemble (sig : domain p w u q k → Bool) (endBits : Packed.EndPin p w u → Bool)
    (lane : Bool) : Pin p w u → Bool :=
  Sum.elim endBits (Sum.elim (fun j => sig (.inr j)) (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => lane) (Sum.elim (fun _ => sig (dirty p w q k))
      (fun j => sig (work p w q k j))))))

def prepare (idx : Option ℕ) (ops : List (Opcode p)) (sig : domain p w u q k → Bool) :=
  let e := Physical.emptyEntry p w
  let output := (Packed.selector (Packed.rows z) e idx (2*q) ops).eval (sig ∘ history p w q k)
  assemble k sig output ((Shadow.total z (span p w q k)).eval sig)

theorem prepare_ok (idx : Option ℕ) (ops : List (Opcode p)) :
    let e := Physical.emptyEntry p w
    let xp : Physical.Label p w (2*q) := Stage.pad e n (2*q) x
    let t := Control.visible _ _ n x
    prepare k z idx ops (source cx k z h T le x) =
      sent (z:=z) h T (Packed.select (Packed.rows z) ops idx xp)
        (mark (Stage.context z h T) z.1.candidate (laneLabels (t.2.1.1 0)))
        (decide (t.1 ≠ Classical.arbitrary _)) t.2.1.2.2.2 := by
  intro e xp t
  have eq : Physical.records e (2*q) x = Physical.records e (2*q) xp := by
    funext j
    simp only [Physical.records,xp,Stage.pad_history e x le]
  have lane : (Shadow.total z (span p w q k)).eval (source cx k z h T le x) =
      mark (Stage.context z h T) z.1.candidate (laneLabels (t.2.1.1 0)) :=
    Shadow.total_ok z h T (raw cx k le x)
  dsimp only [prepare]
  erw [history_ok,eq,Packed.selector_ok,lane]
  funext j
  rcases j with j|j|j|j|j|j
  · rfl
  · rfl
  · rfl
  · rfl
  · exact dirty_ok cx k z h T le x
  · exact work_ok cx k z h T le x j


variable {users widths : ℕ → ℕ} (a : Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap]
    (v : Packet p (users j) cap)
local notation "R" => Joint.programs a j cap v h T
local notation "E" => Physical.emptyEntry p (widths j)
local notation "H" => (2*a.uniform.time j)

def initialSignals (idx : Option ℕ) (y : Physical.Label p (widths j) (R).height) :=
  prepare k v idx (Readout.output a j v.1.keys) (source cx k v h T (R).fits y)

theorem initialSignals_ok (idx : Option ℕ) (y : Physical.Label p (widths j) (R).height) :
    initialSignals cx k h T a j cap v idx y =
      loadPins h T a j cap v idx (Stage.pad E (R).height H y) := by
  rw [initialSignals,prepare_ok,loadPins]
  simp only [Stage.pad_visible E y (R).fits]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.WideRead
