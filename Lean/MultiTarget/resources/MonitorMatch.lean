import MonitorAssembly
import SparseCompiler

/-! The local obligations for a source implementation. No correctness or
cost hypothesis about the assembled monitor is used. -/
namespace Frodo.Security.SeedOnly.Assembly
open QuantumPuncture QuantumPuncture.Rewind SparseDB RewindAmplify
open Frodo Figure5Expansion PrivateCoins
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
variable {p : Profile} {I K : Type} [Fintype I] [Fintype K] {w : I → ℕ} {B : ℕ}
open private Public.measure_win from SecurityProofs.Quantum.RewindIND
variable {J M : Type} {e : Layout w B K} {h : Tape p} {T : Table p} {m : J → M}

def Matches (e : Layout w B K) (h : Tape p) (T : Table p) (m : J → M)
    (x : Probe I J M) (y : Cell p K) : Prop :=
  ImplementsGate e x.prepare (gate h T y.before) ∧
  ImplementsGate e x.reference (gate h T y.oracle) ∧
  Detects e (x.layer m).marked (gate h T y.test) y.ready

structure Compatible (e : Layout w B K) (h : Tape p) (T : Table p) (m : J → M)
    (P : Public.Plan I J M) (s : Script p K) : Prop where
  start : prepared (gate h T s.boot) s.initial = e.pack P.input
  probes : List.Forall₂ (Matches e h T m) P.probes s.cells
  decision : Detects e P.event (gate h T s.decide) s.event

private theorem scan {xs : List (Probe I J M)} {ys : List (Cell p K)}
    (ok : List.Forall₂ (Matches e h T m) xs ys)
    (safe : ∀ x ∈ xs, Safe w x) :
    List.Forall₂ (fun x y => Step e x y ∧ Step e (inverseLayer x) (inverseLayer y))
      (xs.map (Probe.layer m)) (ys.map (fun a => a.forward.layer h T)) := by
  induction ok with
  | nil => exact .nil
  | @cons x y xs ys a _ ih =>
    have g := safe x List.mem_cons_self
    exact .cons (checked (x:=x.layer m) g.1 g.2 a.1 a.2.1 a.2.2)
      (ih fun z hz => safe z (List.mem_cons_of_mem _ hz))

theorem Compatible.correct {P : Public.Plan I J M} {s : Script p K} {t : ℕ}
    (ok : Compatible e h T m P s) (safe : Prepared w P)
    (len : P.probes.length = t) (bound : 2*t ≤ B) :
    Hybrid.win (((s.compile t).atTape h).output T .once) =
      Hybrid.win (Public.readout P m .once) := by
  have length : s.cells.length = t := ok.probes.length_eq.symm.trans len
  rw [Script.run h T s length,ok.start,Script.layers,Public.readout,
    Public.measure_win, Flag.monitor_mass]
  exact same_find (scan ok.probes safe.2) (by simpa only [List.length_map,len])
    safe.1 ok.decision.reflect _ (s.act h T)

end
end Frodo.Security.SeedOnly.Assembly
