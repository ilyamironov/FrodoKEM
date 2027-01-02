import StagePad

/-! Prepend the private table decoder to the reversible network. Width
and length are bounded independently of the packet and the oracle values. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell RewindAmplify Simulation PrivateCoins Assembly MatrixOracle
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout NormalForm.BitCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d H n k u c : ℕ}

open Hardware QuantumSparseStorage.Reversible
variable [NeZero u] (z : Packet p u c) (b : Field p) (e : Physical.Entry p w) (i : Option ℕ)
    (ops : List (Source.Opcode p))

def decision (H : ℕ) (x : Raw p w H → Bool) :=
  (network u c H e i ops).eval (Hardware.eval (prepareFormula z b) x)

def stage {f : Fn (Input p w u c H) Unit} (d : Device f) :
    Device (fun y : Raw p w H → Bool => f (Hardware.eval (prepareFormula z b) y)) :=
  (single (prepareFormula (w:=w) (H:=H) z b)).prepend d

def device (H : ℕ) : Device (decision z b e i ops H) :=
  stage z b (compileRead u c H e i ops)

/-- Only the external ports and records need staging. The internal cells of
the later readout layers need no input wires. -/
def inputs (p : Profile) (w u c H _t : ℕ) :=
  Fintype.card (Input p w u c H)

/-- Compute and uncompute the actual total number of LUTs across all
outputs. The remaining term covers copying the output bits. -/
def staging (p : Profile) (w u c H t : ℕ) :=
  2*prepareSize p u c + inputs p w u c H t

def room (p : Profile) (w u c H t : ℕ) := Fintype.card (Header p) +
  ((3*staging p w u c H t+2) + (inputs p w u c H t + spaceBudget p w u c H t))

def time (p : Profile) (w u c H t : ℕ) := Fintype.card (Header p) +
  (78*staging p w u c H t + timeBudget p w u c t + 78*staging p w u c H t)

/-- Exact room allocation and declared device gate budget. The emitted
gate list can be shorter than this budget. -/
theorem stage_budget {t : ℕ} {f : Fn (Input p w u c H) Unit} (d : Device f) :
    (stage z b d).bits = (3*staging p w u c H t+2) + (inputs p w u c H t + d.bits) ∧
    (stage z b d).gates = 78*staging p w u c H t + d.gates + 78*staging p w u c H t := by
  rw [stage,Device.prepend_bits,single_bits,Device.prepend_gates,single_gates,
    layer_cost,prepareFormula_total]
  exact ⟨rfl,rfl⟩

theorem stage_bounds {t : ℕ} {f : Fn (Input p w u c H) Unit} (d : Device f) :
    (stage z b d).bits ≤ (3*staging p w u c H t+2) + (inputs p w u c H t + d.bits) ∧
    (stage z b d).gates ≤ 78*staging p w u c H t + d.gates + 78*staging p w u c H t := by
  obtain ⟨space,time⟩ := stage_budget (t:=t) z b d
  exact ⟨space.le,time.le⟩

theorem bounds {t : ℕ} (le : ops.length ≤ t) :
    Fintype.card (Header p) + (device z b e i ops H).bits ≤ room p w u c H t ∧
    Fintype.card (Header p) + (device z b e i ops H).gates ≤ time p w u c H t := by
  obtain ⟨g,s⟩ := device_bounds (u:=u) (c:=c) (n:=H) e i ops le
  have r : (compileRead u c H e i ops).bits ≤ spaceBudget p w u c H t := by
    rw [Device.space] at s
    exact le_trans ((Nat.le_add_left _ 1).trans (Nat.le_add_left _ _)) s
  obtain ⟨l,m⟩ := stage_bounds (t:=t) z b (compileRead u c H e i ops)
  exact ⟨Nat.add_le_add_left (l.trans (Nat.add_le_add_left
      (Nat.add_le_add_left r _) _)) _,
    Nat.add_le_add_left (m.trans (Nat.add_le_add_right (Nat.add_le_add_left g _) _)) _⟩

open QuantumSparseStorage.SlotGates

theorem inputs_poly {W U C N T : ℕ → ℕ} (p : Profile) (hw : Poly W) (hu : Poly U)
    (hc : Poly C) (hn : Poly N) (ht : Poly T) :
    Poly fun i => inputs p (W i) (U i) (C i) (N i) (T i) := by
  have e : Poly fun i => Physical.entryWidth p (W i) :=
    (Poly.const 1).add (((Poly.const 1).add
      (((Poly.const (Source.frameWidth p)).add (hw.add (Poly.const 1))).add
        (Poly.const (1+addressWidth p)))).add (Poly.const (8*p.secBytes)))
  apply Poly.of_le ((width_poly p hw hu hc ht).add (hn.mul e))
  intro i
  have p0 : Fintype.card (PortBit p (W i) (U i) (C i)) ≤ widthBound p (W i) (U i) (C i) (T i) := by
    unfold widthBound CellSum
    conv_rhs => rw [Fintype.card_sum]
    exact Nat.le_add_right _ _
  unfold inputs Source.Adaptive.Readout.Input
  rw [Fintype.card_sum,Fintype.card_fin]
  exact Nat.add_le_add_right p0 _

theorem prepareSize_poly {U C : ℕ → ℕ} (p : Profile) (hu : Poly U) (hc : Poly C) :
    Poly fun i => prepareSize p (U i) (C i) := by
  exact (hu.mul (Poly.const (userCost p))).add (((hu.mul hc).mul (Poly.const (digestCost p))).add
    (Poly.const (Fintype.card (Header p)+1)))

theorem resources {W U C N T : ℕ → ℕ} (p : Profile) (hw : Poly W) (hu : Poly U)
    (hc : Poly C) (hn : Poly N) (ht : Poly T) :
    (Poly fun i => room p (W i) (U i) (C i) (N i) (T i)) ∧
    (Poly fun i => time p (W i) (U i) (C i) (N i) (T i)) := by
  obtain ⟨s,t⟩ := Source.Adaptive.Readout.resources p hw hu hc hn ht
  have j := inputs_poly p hw hu hc hn ht
  have f := ((Poly.const 2).mul (prepareSize_poly p hu hc)).add j
  have a := Poly.const (Fintype.card (Header p))
  exact ⟨a.add ((((Poly.const 3).mul f).add (Poly.const 2)).add (j.add s)),
    a.add ((((Poly.const 78).mul f).add t).add ((Poly.const 78).mul f))⟩
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open Control.Structural

theorem decision_ok (h : Tape p) (T : Table p) (le : n ≤ H) (x : Physical.Label p w n)
    (fit : ((Transport.realize (context z h T)
      (source u c T (splitTape p h).1 ops w) []).lower b).Fits n q k) :
    decision z b e i ops H (raw h T b e H x) () = true ↔
    test z.1.candidate ((Transport.realize (context z h T)
      (source u c T (splitTape p h).1 ops w) []).lower b) n i x := by
  rw [decision,← raw_pad h T b e le x]
  unfold Hardware.eval
  rw [prepareFormula_eval]
  exact (read_ok (context z h T) _ _ T _ _ _ _ _).trans (test_pad _ e _ fit le x i)

end
end Frodo.Security.SeedOnly.UniformGate.Stage
