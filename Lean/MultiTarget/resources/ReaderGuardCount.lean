import ReaderPortCount
import PulseCells

/-! Unary counters for the complete live state of each adaptive layer.
The dynamic record count is supplied by the source suffix scan. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open MatrixOracle (Packet)
open Source.Adaptive.Readout
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

theorem count_cells (p : Profile) (w u c k : ℕ) :
    Fintype.card (Cell p w u c k) =
      Fintype.card (PortBit p w u c) + (Fintype.card (Cut p w) +
      (Fintype.card (Source.Cursors p w u) + ((2*k+2) *
        Fintype.card (Option (Source.Adaptive.Readout.Tag p)) +
        (k+1 + (1 + (u*(c+1) + u*Fintype.card (Source.Cipher p))))))) := by
  simp only [← Fintype.card_congr (Cell.proxyTypeEquiv _ _ _ _ _),
    Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Fintype.card_option,Fintype.card_unit]

variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C) (d : ℕ)

def users (p : Profile) : Counter (packetInput p U C true) d (fun n _ _ => U n) :=
  (Counter.unary sz.users 1).congr (fun _ _ _ _ => one_mul _)

def caps (p : Profile) : Counter (packetInput p U C true) d (fun n _ _ => C n) :=
  (Counter.unary sz.caps 1).congr (fun _ _ _ _ => one_mul _)

def span : Counter (packetInput p U C true) d (fun n _ _ => W n + 1) :=
  ((Counter.unary a.widthGen 1).add (Counter.const 1)).congr (by intros;rw [one_mul])

def ticks : Counter (packetInput p U C true) d (fun n _ _ => 4*a.uniform.time n) :=
  Counter.unary a.boundGen 4

def cutCount : Counter (packetInput p U C true) d
    (fun n _ _ => Fintype.card (Cut p (W n))) :=
  (((span a d).add (Counter.const (Fintype.card (Flag p)+1))).add (Counter.const 1)).congr (by
    intros; rw [cut_card])

def cursorCount : Counter (packetInput p U C true) d
    (fun n _ _ => Fintype.card (Source.Cursors p (W n) (U n))) :=
  let w := span (C:=C) a d
  ((((w.mul w).mul w).mul (users sz d p)).mul (Counter.const (Source.localCard p))).congr (by
    intros; rw [Source.state_card,pow_succ,sq])

def keyCount : Counter (packetInput p U C true) d
    (fun n _ _ => Fintype.card (Key p (W n) (U n) (C n))) :=
  let tail := ((caps sz d p).add (Counter.const 1)).mul (Counter.const (2 * Fintype.card (Data p)))
  ((cursorCount a sz d).mul ((Counter.const 2).mul
    ((Counter.const (Fintype.card (PairTag p))).mul tail))).congr (by
      intros; rw [key_count,Source.state_card])

def timeCount : Counter (packetInput p U C true) d
    (fun n _ _ => Fintype.card (Pulse.Time (4*a.uniform.time n))) :=
  let t := (ticks (C:=C) a d).add (Counter.const 1)
  (((Counter.const 2).mul (t.add (Counter.const 1))).mul (t.mul t)).congr (by
    intros
    simp only [Pulse.Time,Pulse.Phase,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,Fintype.card_option])

variable {d : ℕ} {k : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}

def cellCount (suffix : Counter (packetInput p U C true) d k) :
    Counter (packetInput p U C true) d (fun n x r =>
      Fintype.card (Cell p (W n) (U n) (C n) (k n x r))) :=
  let u := users sz d p
  let tags := (((Counter.const 2).mul suffix).add (Counter.const 2)).mul
    (Counter.const (Fintype.card (Option (Source.Adaptive.Readout.Tag p))))
  let banks := (u.mul ((caps sz d p).add (Counter.const 1))).add
    (u.mul (Counter.const (Fintype.card (Source.Cipher p))))
  let rest := (suffix.add (Counter.const 1)).add ((Counter.const 1).add banks)
  ((portCount a sz d).add ((cutCount a d).add ((cursorCount a sz d).add
    (tags.add rest)))).congr (by intros; rw [count_cells])

def pinCount (suffix : Counter (packetInput p U C true) d k) :
    Counter (packetInput p U C true) d (fun n x r =>
      Fintype.card (Pulse.Pin p (W n) (U n) (C n) (4*a.uniform.time n) (k n x r))) :=
  ((cellCount a sz suffix).add ((timeCount a d).add (Counter.const 1))).congr (by
    intros; unfold Pulse.Pin; rw [Fintype.card_sum,Fintype.card_option])

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
