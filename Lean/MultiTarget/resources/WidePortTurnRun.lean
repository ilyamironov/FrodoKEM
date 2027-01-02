import WidePortTurnWires

namespace Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Turn
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 1300
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}

open Physical.RoutedGate Control.Structural Simulation RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Figure5LimitedEncoding (bits)
open MatrixOracle BitSparse BitSparse.Packed Physical.Suffix
open Source.Translate (divide spill split)

variable [LinearOrder (Derive p)] (cx : Address (Derive p) (key p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem gate_eq {X Y Z : Type} (e : X ≃ Y × Z) (r : Equiv.Perm Y) (z : Z) {x y : Y}
    (agree : r x = y) : circulate e r (e.symm (x,z)) = e.symm (y,z) := by
  subst y
  simp [circulate]

theorem flat {A B : Type} {a b : ℕ} (u : Bits a ≃ A) (v : Bits b ≃ B) (x : A × B) :
    (pairPins u v).symm x = concat (u.symm x.1,v.symm x.2) := rfl

theorem on_panel (hc : BitRecord.Select.Aligned cx) (w q k : ℕ)
    (y : Source.Wires p w) (u : Fixed p w (2*q)) (t : TableWire p (key p) (cap q) → Bool) :
    network p w q k (Wide.store
      (Packed.view (spare p w k) u t (Packed.entry p (key p) (Source.view p w y).1))).2 =
      (Wide.store (Packed.view (spare p w k) u t (Hold.panelView cx y))).2 := by
  let z : Spare p w q k :=
    (concat (publicAddr p y.2.2.1.1,y.2.2.1.2),u.work,
     (u.use,u.reply,t ∘ (tableIndex (cap q) (key p) _).symm,u.history),
     fun _ => false,fun _ => false,fun _ => false,(initial p (Wide.extra p)).2)
  have go := gate_eq ((prepare p w q k).trans gather) (route p) z (route_ok cx hc y)
  simp only [Equiv.symm_trans_apply] at go
  simp only [prepare,flat,idPins,Equiv.refl_symm,Equiv.refl_apply,gather,Equiv.coe_fn_symm_mk,z,concat_zero] at go
  simp only [Full.stored,WidePort.encode,Packed.view,Packed.entry,Source.view,divide,Hold.panelView,
    Equiv.coe_fn_mk,Equiv.symm_apply_apply]
  simp only [Source.Translate.spill,padding,concat_zero]
  unfold network isolate
  simp only [prepare,idPins,gather]
  simp only [Source.Translate.spill,s] at go ⊢
  exact go

theorem stored_eq {n : ℕ} (V : Equiv.Perm (Bits (Wide.span p n+1))) (x y : Register p n)
    (h : V (Wide.store x).2 = (Wide.store y).2) :
    Wide.store y = ((Equiv.refl _).prodCongr V) (Wide.store x) := by
  apply Prod.ext
  · rw [Full.stored,Full.stored]; rfl
  · exact h.symm

def turnGate (p : Profile) (w q k : ℕ) : Unitary (Full.Target p (Held.span p w q k)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ((Equiv.refl _).prodCongr (network p w q k))

variable (w q k : ℕ) (le : d ≤ 2*q)

theorem fits (hc : BitRecord.Select.Aligned cx) (x : Label p w d) :
    ∀ t, turnGate p w q k t (Wide.store (Hold.atFrame (H:=2*q) (cap q) cx (spare p w k) x)) =
      t ((layout cx w q k le).label x) := by
  let i := (Control.visible _ _ d x).2
  have src := source_position cx w (cap q) (2*q) (spare p w k) x i
  rw [show Read.plug d x i = x from plug_self x] at src
  intro t
  change t (((Equiv.refl _).prodCongr (network p w q k)).symm
    (Wide.store (Hold.atFrame (H:=2*q) (cap q) cx (spare p w k) x))) = _
  apply congrArg (fun z => t z)
  rw [Equiv.symm_apply_eq]
  change _ = ((Equiv.refl _).prodCongr (network p w q k)) (Wide.store (position cx w (cap q) (2*q) (spare p w k) x))
  rw [src]
  have h := on_panel cx hc w q k i.1 (backing w (2*q) x i.1.2.2.2) (rowBank cx (cap q) i.2)
  exact stored_eq (network p w q k) _ _ h

end
end Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Turn
