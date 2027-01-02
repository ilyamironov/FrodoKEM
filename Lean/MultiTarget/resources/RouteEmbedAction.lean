import RouteEmbedObserve
import RouteEmbedCommand

/-! A common physical interface for unconditional commands and saves.
The scratch for a frame operation is reused from the record scratch. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.RoutedGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Control Control.Structural Simulation
open Frodo.KEM (Profile)
open Source HeaderGate
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 140000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] HistoryGate.stream CommandGate.stream
variable {p : Profile} {w u a H d q k : ℕ}

inductive Action (p : Profile) (w d : ℕ)
  | nop
  | cmd (g : Cmd p w)
  | save (out : Bool → Entry p w) (target : Fin (Translate.width p w)) (i : Fin d)

def Action.observe (r : Cursors p w u) (i : Fin d) : Action p w d :=
  .save (Adaptive.Observation.Record.Sparse.result p w)
    (Fin.natAdd (Translate.spill p) r.target) i

theorem room (p : Profile) (w : ℕ) : Translate.spill p + 3 ≤ entryWidth p w + 3 := by
  unfold entryWidth frameWidth keyBits Translate.spill
  omega

def shared (p : Profile) (w : ℕ) (m : Scratch (entryWidth p w) k) :
    Scratch (Translate.spill p) k where
  toFun i := m (Fin.castLE (room p w) i)
  inj' := by intro i j h; exact Fin.ext (congrArg (fun x : Fin (entryWidth p w + 3) => x.val) (m.injective h))

def emit (a q : ℕ) (m : Scratch (entryWidth p w) k) (z : Entry p w) (cap : d ≤ H) :
    Action p w d → List (Op p (allocated p w a q H k))
  | .nop => []
  | .cmd g => CommandGate.stream (shared p w m) g a q H
  | .save out target i => HistoryGate.stream a q m z out target (Fin.castLE cap i)

def bound (p : Profile) (w : ℕ) :=
  (17*Translate.spill p+15) + (17*Translate.spill p+15)*localRate (portWidth p) +
    (34*entryWidth p w + 33)

theorem price [LinearOrder (Derive p)] (a q : ℕ) (m : Scratch (entryWidth p w) k) (z : Entry p w) (cap : d ≤ H)
    (x : Action p w d) (tariff : ℕ) :
    (emit a q m z cap x).length ≤ bound p w ∧
      blockPhysical tariff (emit a q m z cap x) ≤ bound p w := by
  unfold bound
  cases x with
  | nop => change 0 ≤ _ ∧ 1 ≤ _; omega
  | cmd g =>
    have l := CommandGate.length_le (shared p w m) g a q H
    have c := CommandGate.physical_le (shared p w m) g a q H tariff
    rw [emit]
    exact ⟨l.trans (by omega),c.trans (by omega)⟩
  | save out target i =>
    have l := HistoryGate.length_le a q m z out target (Fin.castLE cap i)
    have c := HistoryGate.physical_le a q m z out target (Fin.castLE cap i) tariff
    rw [emit]
    exact ⟨l.trans (by omega),c.trans (by omega)⟩

theorem polynomial (p : Profile) {work addr cells depth : ℕ → ℕ}
    (hw : Poly work) (ha : Poly addr) (hq : Poly cells) (hd : Poly depth) :
    Poly (fun i => bound p (work i)) ∧
    Poly (fun i => portWidth p + allocated p (work i) (addr i) (cells i) (depth i)
      (entryWidth p (work i)+3) + (portWidth p+1)) := by
  have one := Poly.const 1
  have tag := one.add ((one.add (((Poly.const (Source.frameWidth p)).add
    (hw.add one)).add (Poly.const (1+addressWidth p)))).add (Poly.const (8*p.secBytes)))
  exact ⟨(Poly.const _).add (((Poly.const 34).mul tag).add (Poly.const 33)),
    ((Poly.const _).add (allocated_poly p hw ha hq hd (tag.add (Poly.const 3)))).add (Poly.const _)⟩

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

def inst (T : Table p) : Action p w d → Inst (Base p w) (Entry p w) d
  | .nop => .nop
  | .cmd g => .work (QuantumChallengeCell.act (fun _ : Field p => Ports.work (meaning T g)))
  | .save out target i => HistoryGate.save (HistoryGate.observed out target) d i

theorem inst_observe (T : Table p) (r : Cursors p w u) (i : Fin d) :
    inst T (Action.observe r i) =
      HistoryGate.save (Adaptive.Observation.Record.Sparse.observe r) d i := by
  rw [Action.observe,inst,HistoryGate.observed_eq]

theorem atom (t : PrivateCoins.Tape p) (T : Table p)
    (cx : Address (Derive p) a) (q : ℕ)
    (m : Scratch (entryWidth p w) k) (m₀ : Field p) (z : Entry p w)
    (cap : d ≤ H) (x : Action p w d) :
    Routed.Atom (w:=Translate.width p w + extra p w a q H k)
      (layout cx q H k m₀ z cap) t T (fun y => cost p w d y ≤ q) (fun y => cost p w d y ≤ q)
      ((inst T x).eval z) (emit a q m z cap x) := by
  cases x with
  | nop => exact fun y hy => ⟨rfl,Routed.single_on y hy⟩
  | cmd g => exact CommandGate.atom t T cx q (shared p w m) m₀ z g cap
  | save out target i => exact HistoryGate.save_atom t T cx q m m₀ z out target i cap

end
end Frodo.Security.SeedOnly.UniformGate.Physical.RoutedGate
