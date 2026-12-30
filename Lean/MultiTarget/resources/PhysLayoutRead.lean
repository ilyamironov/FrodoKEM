import PhysLayoutCost

/-! # Projection of the shared physical register

Reassociation and wire numbering split the physical register on every
basis label. On a live packed label, reading those banks recovers the
source workspace, rejection flag, response, sorted slots and records.
All scratch bits, including the last dedicated signal bit, are clear.
-/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open Source.Translate SparseDB
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w a H h q k : ℕ}

abbrev Slices (p : Profile) (w a q H k : ℕ) :=
  Source.Wires p w × ((Bits 1 × Bits (8*p.secBytes) ×
    (TableWire p a q → Bool) × (Fin H → Bits (entryWidth p w)) × Bits k) × Bits 1)

def halves (b c : ℕ) := (@concat b c).symm

def separate (p : Profile) (w a q H k : ℕ) :
    Register p (Source.Translate.width p w + (extra p w a q H k + 1)) ≃ Source.Wires p w × Bits (extra p w a q H k+1) :=
  ((Equiv.prodCongr (Equiv.refl _) (halves (Source.Translate.width p w) _)).trans
    (Equiv.prodAssoc _ _ _).symm).trans
      (Equiv.prodCongr (reorder p w).symm (Equiv.refl _))

def splitTable (p : Profile) (a q : ℕ) :
    Bits (tableWidth p a q) ≃ (TableWire p a q → Bool) :=
  (tableIndex q a _).symm.arrowCongr (Equiv.refl _)

def splitRecords (p : Profile) (w H : ℕ) :
    Bits (H * entryWidth p w) ≃ (Fin H → Bits (entryWidth p w)) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)

def splitAux (p : Profile) (w a q H k : ℕ) :
    Bits (extra p w a q H k + 1) ≃ ((Bits 1 × Bits (8*p.secBytes) ×
      (TableWire p a q → Bool) × (Fin H → Bits (entryWidth p w)) × Bits k) × Bits 1) :=
  let history := (halves _ _).trans (Equiv.prodCongr (splitRecords p w H) (Equiv.refl _))
  let db := (halves _ _).trans (Equiv.prodCongr (splitTable p a q) history)
  let response := (halves _ _).trans (Equiv.prodCongr (Equiv.refl _) db)
  let flag := (halves _ _).trans (Equiv.prodCongr (Equiv.refl _) response)
  (halves _ _).trans (Equiv.prodCongr flag (Equiv.refl _))

def unpack (p : Profile) (w a q H k : ℕ) :
    Register p (Source.Translate.width p w + (extra p w a q H k + 1)) ≃ Slices p w a q H k :=
  (separate p w a q H k).trans (Equiv.prodCongr (Equiv.refl _) (splitAux p w a q H k))

theorem splitRecords_apply (y₀ : Entry p w) (x : Label p w h) :
    splitRecords p w H (records y₀ H x) = fun j =>
      offset (entryCode p w y₀) (entryCode p w (history y₀ h x j.val)) := by
  funext j i
  change records y₀ H x (finProdFinEquiv (j,i)) = _
  rw [records,Equiv.symm_apply_apply]

theorem splitTable_apply (t : TableWire p a q → Bool) :
    splitTable p a q (fun i => t ((tableIndex q a _).symm i)) = t := by
  funext i
  change t ((tableIndex q a _).symm ((tableIndex q a _) i)) = t i
  rw [Equiv.symm_apply_apply]

theorem splitAux_apply (y₀ : Entry p w) (x : Label p w h)
    (m₀ m : Field p) (t : TableWire p a q → Bool) :
    splitAux p w a q H k (extras m₀ m t (records y₀ H x) k) =
      ((fun _ => decide (m ≠ m₀),offset (bytes _ m₀) (bytes _ m),t,
          (fun j => offset (entryCode p w y₀) (entryCode p w (history y₀ h x j.val))),
          fun _ => false), fun _ => false) := by
  simp only [splitAux,extras,halves,Equiv.trans_apply,Equiv.prodCongr_apply,
    Equiv.symm_apply_apply,Prod.map_apply,Equiv.refl_apply,splitTable_apply,splitRecords_apply]

theorem separate_apply (z : Source.Wires p w) (b : Bits (extra p w a q H k + 1)) :
    separate p w a q H k ((reorder p w z).1,concat ((reorder p w z).2,b)) = (z,b) := by
  simp only [separate,halves,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,
    Equiv.refl_apply,Equiv.symm_apply_apply,Equiv.prodAssoc_symm_apply,Prod.mk.eta]

variable [LinearOrder (Derive p)] (cx : Address (Derive p) a) (q k : ℕ)
  (m₀ : Field p) (y₀ : Entry p w) (cap : h ≤ H)

theorem unpack_label (x : Label p w h) :
    let v := Control.visible (Base p w) (Entry p w) h x
    unpack p w a q H k ((layout cx q H k m₀ y₀ cap).label x) =
      (v.2.1, ((fun _ => decide (v.1 ≠ m₀),offset (bytes _ m₀) (bytes _ v.1),
        rowBank cx q v.2.2, (fun j => offset (entryCode p w y₀)
          (entryCode p w (history y₀ h x j.val))), fun _ => false), fun _ => false)) := by
  simp only [layout,label,unpack,Equiv.trans_apply,Equiv.prodCongr_apply]
  erw [separate_apply (a:=a) (k:=k) (H:=H) (q:=q),Prod.map_apply,Equiv.refl_apply,splitAux_apply]

end
end Frodo.Security.SeedOnly.UniformGate.Physical
