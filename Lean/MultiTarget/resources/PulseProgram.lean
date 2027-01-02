import PulseOrder
import PulseOrdinal
import PulseLeaves
import StageChecked
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {u c : ℕ}

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable [NeZero u] (z : Packet p u c)

variable (ops : List (Source.Opcode p)) (le : ops.length ≤ q)
    (hk : allowance p w u c q ≤ k) (A : Pass) (i : ℕ)
    (h : Tape p) (T : Table p)

theorem decodes (hi : i < 4*q) (x : Physical.Label p w (2*q)) :
    decode (chosen z ops A i h T q x) =
      Pulse.run (Stage.context z h T) w ops A i (tags (2*q) x) := by
  unfold chosen
  generalize he : Pulse.run (Stage.context z h T) w ops A i (tags (2*q) x) = v
  rcases v with _|⟨g,r⟩
  · rfl
  have hr := Pulse.replay_position (Stage.context z h T) ops _ A i 0 g r he
  simp only [decode,keyOf,Option.map_some,Pulse.stopAt,min_eq_left (show r ≤ 4*q by omega)]

def target (w : ℕ) :=
  (Transport.realize (Stage.context z h T)
    (source u c T (splitTape p h).1 ops w) []).lower (Stage.blank p)

/-- The compiler carries its list together with correctness and length.
No search through lists of gates enters instruction selection. -/
abbrev Realization (q k limit : ℕ) (v : Pulse.Output p w u) :=
  {gs : List (Local (Header p) (rawWidth p w q k)) // gs.length ≤ limit ∧
    ∀ h T, Along (rawFrame h T w q k) (action z h T q v) (exec gs)}

def more {a b : ℕ} {v : Pulse.Output p w u}
    (g : Realization z q k a v) (le : a ≤ b) : Realization z q k b v :=
  ⟨g.val,g.property.1.trans le,g.property.2⟩

abbrev Bank (w q k limit : ℕ) :=
  ∀ v : Choice p w u q, Realization z q k limit (decode v)

def words (lib : Bank z w q k r) (v : Choice p w u q) :=
  (lib v).val

def step (le : ops.length ≤ q) (hk : allowance p w u c q ≤ k) (lib : Bank z w q k r) :=
  circuit (fun v => mask z ops A i v le hk) (words z lib) (List.ofFn (ordinal p w u q))

variable (lib : Bank z w q k r)
include le hk lib in
theorem step_ok (ha : Ready (q+q) A) (hi : i < 4*q) :
    Along (fun x => Detect.extend (rawFrame h T w q k x))
      ((tick (target z ops h T w) (2*q) A i).eval (Stage.empty p w))
      (exec (step z ops A i le hk lib)) := by
  refine mux_order _ _ _ (chosen z ops A i h T q) (fun v => action z h T q (decode v))
    (fun v => by
      convert mask_ok z ops le A i v hk h T ha hi using 2
      exact Bool.eq_iff_iff.mpr (by simp)) (fun v => (lib v).property.2 h T) ?_ (ordinal p w u q) _ ?_
  · intro x s t eq
    rw [decodes z ops A i h T hi]
    refine Pulse.run_restrict (Stage.context z h T) T _ _ ops A i x (Stage.empty p w) s t ?_
    intro y hy
    exact eq y (congrArg (keyOf q) hy)
  · intro x s
    rw [decodes z ops A i h T hi]
    exact Pulse.run_row (Stage.context z h T) T _ _ ops A i x (Stage.empty p w) s

def rate (p : Profile) (w u c q r : ℕ) :=
  Fintype.card (Choice p w u q) * (testCost p w u c q + 15*r + testCost p w u c q)

include le hk lib in
theorem step_size : (step z ops A i le hk lib).length ≤ rate p w u c q r := by
  have b := length (fun v => mask z ops A i v le hk) (words z lib) (List.ofFn (ordinal p w u q))
    (fun v => mask_le z ops le A i v hk) (fun v => (lib v).property.1)
  rw [List.length_ofFn] at b
  exact b

theorem polynomial {W U C Q R : ℕ → ℕ} (p : Profile)
    (hw : Poly W) (hu : Poly U) (hc : Poly C) (ht : Poly Q) (hr : Poly R) :
    (Poly fun j => allowance p (W j) (U j) (C j) (Q j)) ∧
    (Poly fun j => rate p (W j) (U j) (C j) (Q j) (R j)) := by
  have hb := (Poly.const 4).mul ht
  obtain ⟨mr,mt⟩ := Pulse.charges p hw hu hc hb ht
  obtain ⟨sr,st⟩ := Stage.resources p hw hu hc ((Poly.const 2).mul ht) ht
  have s := (st.add mt).add (Poly.const (Fintype.card (Header p)))
  have a : Poly fun j => Fintype.card (Choice p (W j) (U j) (Q j)) := by
    unfold Choice
    simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    exact ((Pulse.code_poly p hw hu).mul (hb.add (Poly.const 1))).add (Poly.const 1)
  exact ⟨sr.add mr,a.mul ((s.add ((Poly.const 15).mul hr)).add s)⟩

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
