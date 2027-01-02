import PulseSave
import StageCosts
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

theorem store_poly (p : Profile) {W Q : ℕ → ℕ} (hw : Poly W) (hq : Poly Q) :
    (Poly fun n => need p (W n) (Q n)) ∧
    (Poly fun n => gates p (W n) (Q n)) := by
  have one := Poly.const 1
  have tag := one.add ((one.add (((Poly.const (Source.frameWidth p)).add
    (hw.add one)).add (Poly.const (1+addressWidth p)))).add (Poly.const (8*p.secBytes)))
  have slots := ((Poly.const 2).mul (hq.add hq)).add (Poly.const (Fintype.card (Derive p)))
  have point : Poly fun n => Fintype.card (Point p (Q n)) := by
    unfold Point
    simp only [Fintype.card_sum,Fintype.card_fin]
    exact (Poly.const _).add ((Poly.const _).add
      ((slots.add (Poly.const 2)).mul (Poly.const _)))
  have priceP := (Poly.const 2).mul ((point.mul (Poly.const 2)).add one)
  have high := priceP.add one
  have minP := (tag.add (Poly.const 3)).add (((Poly.const 3).mul high).add (Poly.const 2))
  have raw := (Poly.const (MatrixOracle.slots p)).add
    (allocated_poly p hw (Poly.const (addressWidth p)) slots ((Poly.const 2).mul hq) minP)
  have bound := (RoutedGate.polynomial p hw one one one).1
  have cmp := (Poly.const 78).mul high
  exact ⟨minP.add (raw.add (Poly.const 4)),
    (Poly.const _).mul ((cmp.add ((Poly.const 15).mul bound)).add cmp)⟩
end Store

def workspace (p : Profile) (w u c q fixed : ℕ) :=
  allowance p w u c q + Store.need p w q + fixed

def lengthBudget (p : Profile) (w q fixed : ℕ) :=
  RoutedGate.bound p w + Store.gates p w q + fixed

theorem bounds (p : Profile) {W U C Q : ℕ → ℕ} (hw : Poly W) (hu : Poly U)
    (hc : Poly C) (hq : Poly Q) (bits gates : ℕ) :
    (Poly fun n => workspace p (W n) (U n) (C n) (Q n) bits) ∧
    (Poly fun n => rate p (W n) (U n) (C n) (Q n) (lengthBudget p (W n) (Q n) gates)) := by
  obtain ⟨t,z⟩ := Store.store_poly p hw hq
  have one := Poly.const 1
  have r := (((RoutedGate.polynomial p hw one one one).1.add z).add (Poly.const gates))
  obtain ⟨s,b⟩ := polynomial p hw hu hc hq r
  exact ⟨(s.add t).add (Poly.const bits),b⟩

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
