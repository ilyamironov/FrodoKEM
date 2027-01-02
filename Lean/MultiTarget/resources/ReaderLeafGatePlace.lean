import ReaderLeafGate

/-! The placement used by Stage.gateCode. Its three ordinary positions
are translated by the spill and public prefixes. Scratch positions also
skip all slots and the entire history. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9500
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Physical Physical.HeaderGate QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
variable {p : Profile} {u c w q k d m : ℕ} {U C W : ℕ → ℕ}

namespace Leaf

theorem map_atoms (j : Scratch (Source.Translate.spill p) (k+1)) (i : Fin (w+1))
    (xs : List (Physical.HeaderGate.Atom (Header p) (pinsWidth (Source.Translate.spill p)))) :
    xs.map (scale (bankIndex j i)) =
      ((Switch.locals (Physical.HeaderGate.physical (xs.map (Physical.HeaderGate.remap (Physical.HeaderGate.pin j i))))).map
        (Placement.wire (Stage.offsetWires (MatrixOracle.slots p) _))).map
        (fields (w:=MatrixOracle.slots p + (Source.Translate.width p w+k))) := by
  induction xs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,ih]
    cases g <;> rfl

private theorem base_locals (j : Scratch (Source.Translate.spill p) (k+1))
    (g : Local (Source.Frame p) (w+1)) :
    Structural.Control.base j g =
      Switch.locals (Physical.HeaderGate.lower j (Structural.Control.cmd g)) := by
  rw [← Structural.Control.base_eq]
  simp [Switch.locals,Function.comp_def]

theorem local_eq (j : Scratch (Source.Translate.spill p) (k+1))
    (g : Local (Source.Frame p) (w+1)) :
    localFields j (localArgs (some g)) =
      ((Structural.Control.base j g).map
        (Placement.wire (Stage.offsetWires (MatrixOracle.slots p) _))).map
        (fields (w:=MatrixOracle.slots p + (Source.Translate.width p w+k))) := by
  cases g with
  | read h i =>
    change localProgram j i 0 0 (.read h) = _
    rw [localProgram,map_atoms,pin_get,base_locals]
    rfl
  | swap h t i =>
    change localProgram j i 0 0 (.swap h t) = _
    rw [localProgram,map_atoms,pin_move,base_locals]
    rfl
  | _ => rfl

def gateScratch (q : ℕ) (hk : entryWidth p w + 3 ≤ k) :=
  CommandGate.bank p w (addressWidth p) (Stage.dbRows p q) (2*q)
    (RoutedGate.shared p w (Stage.scratch hk))

def tableReader {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits}
    {Q : ℕ → ℕ} (p : Profile) (clock : Counter input d (fun n _ _ => Q n)) :
    Counter input d (fun n _ _ => tableWidth p (addressWidth p) (Stage.dbRows p (Q n))) :=
  ((((Counter.const 2).mul (clock.add clock)).add (Counter.const (Fintype.card (Derive p)))).add
    (Counter.const 2)).mul (Counter.const (1+(addressWidth p+(1+8*p.seedSEBytes))))

def entryReader {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits}
    (p : Profile) (work : Counter input d (fun n _ _ => W n)) :
    Counter input d (fun n _ _ => entryWidth p (W n)) :=
  ((Counter.const (entryWidth p 0)).add work).congr (by
    intro n _ _ _
    unfold entryWidth
    omega)

def scratchOffset {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits}
    {Q K : ℕ → ℕ} (work : Counter input d (fun n _ _ => W n))
    (clock : Counter input d (fun n _ _ => Q n))
    (fit : ∀ n, entryWidth p (W n) + 3 ≤ K n) (i : Fin (Source.Translate.spill p+3)) :
    Counter input d (fun n _ _ =>
      MatrixOracle.slots p + (Source.Translate.width p (W n)+(gateScratch (Q n) (fit n) i).val)) :=
  let c := Counter.const (input:=input) (d:=d)
  let t := tableReader p clock
  let labels := ((c 2).mul clock).mul (entryReader p work)
  let width := (c (Source.Translate.spill p)).add (work.add (c 1))
  (c (MatrixOracle.slots p)).add (width.add
    ((c 1).add ((c (8*p.secBytes)).add (t.add (labels.add (c i.val))))))

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem gate_eq [NeZero u] (z : Packet p u c) (hk : entryWidth p w + 3 ≤ k)
    (g : Local (Source.Frame p) (w+1)) :
    localFields (gateScratch q hk) (localArgs (some g)) =
      (Stage.gateCode z q d hk g).val.map
        (fields (w:=MatrixOracle.slots p+innerWidth p w q k)) :=
  local_eq (p:=p) (w:=w)
    (k:=Physical.extra p w (addressWidth p) (Stage.dbRows p q) (2*q) k) (gateScratch q hk) g

end Leaf

namespace Dynamic
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (a : Source.Family p U W) (sz : Sizes U C)
  [∀ n, NeZero (U n)] [∀ n, NeZero (C n)]

theorem storeFits (n : ℕ) : Store.need p (W n) (a.uniform.time n) ≤ (full p).room a sz n :=
  (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (spacious a sz (full p).bits n))

theorem gateFits (n : ℕ) : entryWidth p (W n) + 3 ≤ (full p).room a sz n :=
  (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (storeFits a sz n))

def gateReader : Indexed (packetInput p U C true) 1 (missing p)
    (fun n x r => if (Leaf.lo (args a n x r)).isSome then (leaf a sz n x r).map fields else []) := by
  let j := fun n => Leaf.gateScratch (a.uniform.time n) (gateFits a sz n)
  let z := Leaf.localArgsReader (operandReaders a sz).gate (workReader a)
  refine (Leaf.localReaders j z (Leaf.scratchOffset (workReader a) (clockReader a)
    (K:=(full p).room a sz) (gateFits a sz))).congr ?_
  intro n x r _
  unfold args branch leaf
  rcases chooseAt p (W n) (U n) (a.uniform.time n) (atReg 0 r) with _|⟨g,i⟩
  · rfl
  · cases g with
    | gate g => exact Leaf.gate_eq (d:=i.val) (q:=a.uniform.time n) x (gateFits a sz n) g
    | _ => rfl

end Dynamic
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
