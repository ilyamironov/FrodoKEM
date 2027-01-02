import PulsePad
import StageTests
import PulsePoly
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

theorem signal_eq (e : Bool) (x : Register p n) :
    Stage.flipOut (Detect.flag n) (Detect.extend x) e = signal e x := by
  refine Prod.ext rfl ?_
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro a
      have ne : Fin.castAdd (n+3) (Fin.castAdd 1 a) ≠ Detect.flag n := by
        simp [Detect.flag,Physical.Suffix.ne]
      simp only [Stage.flipOut,Function.update_of_ne ne,Detect.extend,signal,Physical.Suffix.append,
        Physical.Suffix.low]
    · intro a
      have ha : a = 0 := Subsingleton.elim _ _
      subst a
      simp only [Stage.flipOut,Detect.flag,Function.update_self,Detect.extend,signal,
        Physical.Suffix.append,Physical.Suffix.high,Physical.Suffix.low,Bool.false_xor]
  · intro i
    have ne : Fin.natAdd (n+1) i ≠ Detect.flag n := (Physical.Suffix.ne _ _).symm
    simp only [Stage.flipOut,Function.update_of_ne ne,Detect.extend,signal,
      Physical.Suffix.append,Physical.Suffix.high]

def locals (xs : List (Op p n)) : List (Local (Header p) n) :=
  xs.filterMap fun g => match g with
    | .localGate l => some l
    | _ => none

theorem locals_ok (xs : List (Op p n)) (ok : ∀ g ∈ xs, ∃ l, g = Op.localGate l) :
    (locals xs).map Op.localGate = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l,rfl⟩ := ok x (by simp)
    exact congrArg (List.cons _) (ih (fun g m => ok _ (List.mem_cons_of_mem _ m)))

theorem locals_le (xs : List (Op p n)) : (locals xs).length ≤ xs.length :=
  List.length_filterMap_le _ _

abbrev Choice (p : Profile) (w u q : ℕ) := Option (Pulse.Code p w u × Fin (4*q+1))
def keyOf (q : ℕ) (v : Pulse.Output p w u) : Choice p w u q :=
  v.map fun x => (x.1,Pulse.stopAt (4*q) x.2)
def decode (v : Choice p w u q) : Pulse.Output p w u := v.map fun x => (x.1,x.2.val)

def allowance (p : Profile) (w u c q : ℕ) :=
  Stage.room p w u c (2*q) q + Pulse.room p w u c (4*q) q
def testCost (p : Profile) (w u c q : ℕ) :=
  Stage.time p w u c (2*q) q + Pulse.time p w u c (4*q) q + Fintype.card (Header p)

variable [NeZero u] (z : Packet p u c) (ops : List (Source.Opcode p)) (le : ops.length ≤ q)
    (A : Pass) (i : ℕ) (v : Choice p w u q)

def checker (c : ℕ) :=
  Pulse.compileGuard (fun x => decide (keyOf q x = v)) c (4*q) (2*q) (Stage.empty p w) A i ops

include le in
theorem roomOk (hk : allowance p w u c q ≤ k) :
    Fintype.card (Header p) + (Stage.stage z (Stage.blank p) (checker ops A i v c)).bits ≤ k := by
  have h := (Pulse.guard_le (b:=4*q) (n:=2*q) (c:=c) (fun x => decide (keyOf q x = v))
    (Stage.empty p w) A i ops le).2
  have s := (Stage.stage_bounds (t:=q) z (Stage.blank p) (checker ops A i v c)).1
  apply le_trans _ hk
  unfold allowance Stage.room
  unfold checker at s ⊢
  omega

variable (hk : allowance p w u c q ≤ k)
def mask (le : ops.length ≤ q) (hk : allowance p w u c q ≤ k) :
    Pad p (rawWidth p w q k) :=
  locals (Stage.applyDevice z (checker ops A i v c) (roomOk z ops le A i v hk))

include le hk in
theorem mask_le : (mask z ops A i v le hk).length ≤ testCost p w u c q := by
  have h := (Pulse.guard_le (b:=4*q) (n:=2*q) (c:=c) (fun x => decide (keyOf q x = v))
    (Stage.empty p w) A i ops le).1
  have s := (Stage.stage_bounds (t:=q) z (Stage.blank p) (checker ops A i v c)).2
  refine (locals_le _).trans ((Stage.applyDevice_length z _ (roomOk z ops le A i v hk)).trans ?_)
  unfold testCost Stage.time
  unfold checker at s ⊢
  omega

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (h : Tape p) (T : Table p)
def chosen (q : ℕ) (x : Physical.Label p w (2*q)) :=
  keyOf q (Pulse.run (Stage.context z h T) w ops A i (tags (2*q) x))

include le hk in
theorem mask_ok (ha : Ready (q+q) A) (hi : i < 4*q) :
    Marks (rawFrame h T w q k) (fun x => decide (chosen z ops A i h T q x = v))
      (mask z ops A i v le hk) := by
  have hb : Pulse.index A ≤ 4*q := by
    rcases ha with rfl|⟨j,rfl|rfl⟩ <;> simp only [Pulse.index] <;> omega
  intro x s
  have eq := Stage.applyDevice_ok z (checker ops A i v c) (roomOk z ops le A i v hk)
    h T (le_rfl : 2*q ≤ 2*q) x s
  rw [pad_id] at eq
  let F := fun y => decide (keyOf q y = v)
  have ok := Pulse.network_ok F (Stage.context z h T)
    (original (Stage.context z h T) z.1.candidate (Stage.blank p) x)
    (fun _ _ => rfl) (Stage.empty p w) A i ops x hb hi.le
  change Assembly.gate h T (block _) s (Stage.flipOut (Detect.flag (rawWidth p w q k))
    (Detect.extend (rawFrame h T w q k x)) ((Pulse.network F c (4*q) (2*q)
    (Stage.empty p w) A i ops).eval (packed _ (Stage.empty p w) x) ())) = _ at eq
  rw [ok,signal_eq] at eq
  rw [mask,←Structural.Control.block_eq h T,locals_ok _ (Stage.applyDevice_local _ _ _)]
  exact eq

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
