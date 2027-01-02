import PulseBounds
import StageGrow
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
open Physical Physical.Suffix QuantumSparseStorage.SlotGates
open Hardware NormalForm.BitCircuit QuantumSparseStorage.Reversible
namespace Store

def grown (d : ℕ) (f : Payload p → Entry p w) (hk : need p w q ≤ k) :
    {gs : List (Local (Header p) (rawWidth p w q k)) // gs.length ≤ gates p w q ∧
      ∀ h T, Along (rawFrame h T w q k)
        (Pulse.saveAt (Stage.empty p w) (fun x => f (take (Fetch.saved (MatrixOracle.index p) h T) x))
          d (2*q)) (exec gs)} := by
  let gs := saved (k:=minimum p w q) q d f (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  let ys := Stage.growCode hk gs.val
  exact ⟨ys.val,ys.property.1.le.trans gs.property.1,fun h T => ys.property.2 h T _ (gs.property.2 h T)⟩

def selectCode (d : ℕ) (hk : need p w q ≤ k) (j : Fin u) (ct : Source.Cipher p) :
    Realization (w:=w) z q k (gates p w q) (some (.select j ct,d)) := by
  let gs := grown d (selectValue z j ct w) hk
  refine ⟨gs.val,gs.property.1,fun h T => ?_⟩
  have e := gs.property.2 h T
  simp only [select_eq] at e
  exact e

def replyCode (d : ℕ) (hk : need p w q ≤ k) :
    Realization (w:=w) z q k (gates p w q) (some (.saveReply,d)) := by
  exact grown d (fun v : Payload p => Sum.inr v.2.1) hk

theorem select_leaf (d : ℕ) (hk : need p w q ≤ k) (j : Fin u) (ct : Source.Cipher p) :
    Leaf (w:=w) z q k (gates p w q) (some (.select j ct,d)) :=
  ⟨_,(selectCode z d hk j ct).property⟩

theorem reply_leaf (d : ℕ) (hk : need p w q ≤ k) :
    Leaf (w:=w) z q k (gates p w q) (some (.saveReply,d)) :=
  ⟨_,(replyCode z d hk).property⟩

end Store

def fixed : Pulse.Output p w u → Prop
  | some (.gate _,_) | some (.observe _,_) | some (.select _ _,_) | some (.saveReply,_) => False
  | _ => True

def ProfileGates (p : Profile) [LinearOrder (Derive p)] (bits gates : ℕ) :=
  ∀ {u c : ℕ} [NeZero u] (z : Packet p u c) (w q k : ℕ), bits ≤ k →
    ∀ v : Pulse.Output p w u, fixed v → Realization z q k gates v

def routines {bits gates : ℕ} (ok : ProfileGates p bits gates)
    (hk : workspace p w u c q bits ≤ k) : Bank z w q k (lengthBudget p w q gates) := by
  have h : Store.need p w q ≤ k := by unfold workspace at hk; omega
  have hm : entryWidth p w + 3 ≤ k := by
    unfold Store.need Store.minimum at h
    omega
  have hb : bits ≤ k := by unfold workspace at hk; omega
  suffices dispatch : ∀ v : Pulse.Output p w u, Realization z q k (lengthBudget p w q gates) v from
    fun v => dispatch (decode v)
  rintro (_|⟨g,i⟩)
  · exact more z (ok z w q k hb none trivial) (Nat.le_add_left _ _)
  cases g with
  | gate g => exact more z (Stage.gateCode z q i hm g) (by unfold lengthBudget; omega)
  | observe j => exact more z (Stage.observeCode z q i hm j) (by unfold lengthBudget; omega)
  | select j ct => exact more z (Store.selectCode z i h j ct) (by unfold lengthBudget; omega)
  | saveReply => exact more z (Store.replyCode z i h) (by unfold lengthBudget; omega)
  | _ => refine more z (ok z w q k hb _ ?_) (Nat.le_add_left _ _); trivial

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
