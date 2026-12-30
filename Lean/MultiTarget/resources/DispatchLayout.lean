import DispatchRows
import MonitorLogic

/-! Lifting per-history primitive contracts to the actual merged script.
The compiled schedule is fixed before the history and oracle values. -/
namespace Frodo.Security.SeedOnly
open Frodo Figure5Expansion QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell
open Assembly SparseDB PrivateCoins Control
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500
set_option linter.unusedSectionVars false
variable {p : Profile} {Y I K J M H : Type} [Fintype Y] [Fintype I] [Fintype K]
    {w : I → ℕ} {B r q k : ℕ} {msg : H → J → M}

namespace Assembly.Layout

def record (e : Layout w B K) (Y : Type) : Layout (right (Y:=Y) w) B (Y × K) where
  label i := (i.1,e.label i.2)
  faithful i j hi hj eq := Prod.ext (congrArg (@Prod.fst Y K) eq)
    (e.faithful i.2 j.2 hi hj (congrArg Prod.snd eq))


theorem record_pack (e : Layout w B K) (v : State (Y × I)) :
    (e.record Y).pack v = Dispatch.liftRows e.pack v := by
  ext ⟨y,z⟩
  change (∑ i : Y × I, @ite ℂ ((i.1,e.label i.2) = (y,z)) (Classical.typeDecidableEq _ _ _) (v i) 0) =
    ∑ i, if e.label i = z then v (y,i) else 0
  rw [Fintype.sum_prod_type,Finset.sum_eq_single y]
  · simp
  · intro a _ ne
    simp [ne]
  · simp

end Assembly.Layout

namespace PrivateCoins.Dispatch

variable (d : Dispatch p Y K r) (code : Y ↪ (Fin r → Bool)) (h : Tape p) (T : Table p)
    (e : Layout w B K)

theorem record_gate {U : Y → Unitary I}
    (ok : ∀ y, ImplementsGate e (U y) (((d.atBits (code y)).lower h).run T)) :
    ImplementsGate (e.record Y) (act U) (((d.compile code).lower h).run T) := by
  intro v hv
  rw [Layout.record_pack,Layout.record_pack]
  exact run_packed d code h T e.pack U (fun _ => Within w B) ok v
    (fun y i hi => hv (y,i) hi)

theorem record_test {E : Y → Finset I} {ready : Finset K}
    (ok : ∀ y, Detects e (E y) (((d.atBits (code y)).lower h).run T) ready) :
    Detects (e.record Y) (unionEvent E) (((d.compile code).lower h).run T)
      (unionEvent fun _ : Y => ready) := by
  intro v hv
  rw [Layout.record_pack,Layout.record_pack]
  exact keep_packed d code h T e.pack E ready (fun _ => Within w B) ok v
    (fun y i hi => hv (y,i) hi)

variable (a : Y → Line I J M H msg k)
    (s : Y → Script I J M H msg q k) (m : J → M)

theorem prepare_gate
    (ok : ∀ y, ImplementsGate e (a y).probe.prepare (((d.atBits (code y)).lower h).run T)) :
    ImplementsGate (e.record Y) (Line.merge a).probe.prepare (((d.compile code).lower h).run T) :=
  d.record_gate code h T e (U:=fun y => (a y).probe.prepare) ok

theorem reference_gate
    (ok : ∀ y, ImplementsGate e (a y).probe.reference (((d.atBits (code y)).lower h).run T)) :
    ImplementsGate (e.record Y) (Line.merge a).probe.reference (((d.compile code).lower h).run T) :=
  d.record_gate code h T e (U:=fun y => (a y).probe.reference) ok

theorem mark_test {ready : Finset K}
    (ok : ∀ y, Detects e ((a y).probe.layer m).marked (((d.atBits (code y)).lower h).run T) ready) :
    Detects (e.record Y) ((Line.merge a).probe.layer m).marked
      (((d.compile code).lower h).run T) (unionEvent fun _ : Y => ready) := by
  rw [marked_union]
  exact d.record_test code h T e (E:=fun y => ((a y).probe.layer m).marked) ok

theorem first_gate
    (ok : ∀ y, ImplementsGate e (s y).first (((d.atBits (code y)).lower h).run T)) :
    ImplementsGate (e.record Y) (Script.merge s).first (((d.compile code).lower h).run T) :=
  d.record_gate code h T e (U:=fun y => (s y).first) ok

theorem event_test {ready : Finset K}
    (ok : ∀ y, Detects e (s y).event (((d.atBits (code y)).lower h).run T) ready) :
    Detects (e.record Y) (Script.merge s).event (((d.compile code).lower h).run T)
      (unionEvent fun _ : Y => ready) :=
  d.record_test code h T e (E:=fun y => (s y).event) ok

end PrivateCoins.Dispatch
end
end Frodo.Security.SeedOnly
