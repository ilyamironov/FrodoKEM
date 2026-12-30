import PhysLayoutCore

/-! # One physical bank for all sparse monitor components
The map only depends on public sizes, the address convention and the
two fixed blank labels. Table occupancy may be less than its capacity.
The appended work bank has a clean suffix of k+1 scratch wires. -/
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

abbrev tableWidth (p : Profile) (a q : ℕ) := (q+2)*(1+(a+(1+8*p.seedSEBytes)))
abbrev extra (p : Profile) (w a q H k : ℕ) :=
  1+(8*p.secBytes + (tableWidth p a q + (H*entryWidth p w + k)))

variable [LinearOrder (Derive p)]
abbrev TableWire (p : Profile) (a q : ℕ) := TableBits (q+2) a (8*p.seedSEBytes)

def rowBank (cx : Address (Derive p) a) (q : ℕ) (d : DB (Derive p) (Seed p)) :=
  packed (q+2) cx (SparseDB.code (seedBits p)) (QuantumSparseStorage.encode d)

def extras (m₀ m : Field p) (t : TableWire p a q → Bool)
    (ys : Bits (H*entryWidth p w)) (k : ℕ) : Bits (extra p w a q H k+1) :=
  let tab : Bits (tableWidth p a q) := fun i => t ((tableIndex q a _).symm i)
  concat (concat ((fun _ : Fin 1 => decide (m ≠ m₀)),concat (offset (bytes _ m₀) (bytes _ m),
    concat (tab,concat (ys,fun _ => false)))),fun _ => false)

theorem extras_inj (m₀ m m' : Field p) (t t' : TableWire p a q → Bool)
    (ys ys' : Bits (H*entryWidth p w)) (k : ℕ)
    (e : extras m₀ m t ys k = extras m₀ m' t' ys' k) :
    m = m' ∧ t = t' ∧ ys = ys' := by
  simp only [extras,Equiv.apply_eq_iff_eq,Prod.mk.injEq] at e
  refine ⟨(bytes _).injective (offset_eq _ _ _ e.1.2.1),?_,e.1.2.2.2.1⟩
  funext i
  simpa using congrFun e.1.2.2.1 (tableIndex q a _ i)

theorem concat_zero {a b : ℕ} :
    @concat a b (fun _ => false, fun _ => false) = fun _ => false := by
  funext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=a) (n:=b)).surjective i
  cases j <;> simp [concat]

theorem extras_zero (m₀ : Field p) (w a q H k : ℕ) :
    extras (w:=w) (a:=a) (q:=q) (H:=H) m₀ m₀ (fun _ => false) (fun _ => false) k =
      fun _ => false := by
  simp [extras,offset_zero,concat_zero]

theorem extras_last (m₀ m : Field p) (t : TableWire p a q → Bool)
    (ys : Bits (H*entryWidth p w)) (k : ℕ) :
    extras m₀ m t ys k (Fin.last _) = false := by
  have e {b : ℕ} (x : Bits b) : concat (x,fun _ : Fin 1 => false) (Fin.last b) = false := by
    change concat (x,fun _ : Fin 1 => false) (Fin.natAdd b (0 : Fin 1)) = _
    simp [concat,finSumFinEquiv]
  exact e _

def label (cx : Address (Derive p) a) (q H k : ℕ) (m₀ : Field p) (y₀ : Entry p w)
    (x : Label p w h) : Register p (Source.Translate.width p w + (extra p w a q H k + 1)) :=
  let v := Control.visible _ _ h x
  let f := reorder p w v.2.1
  let u := extras m₀ v.1 (rowBank cx q v.2.2) (records y₀ H x) k
  (f.1,concat (f.2,u))

abbrev cost (p : Profile) [LinearOrder (Derive p)] (w h : ℕ) :=
  recordWeight (right (Y:=Field p) (weight (X:=Derive p) (R:=Seed p) (Z:=Source.Wires p w)))
    (Entry p w) h

def layout (cx : Address (Derive p) a) (q H k : ℕ) (m₀ : Field p) (y₀ : Entry p w)
    (cap : h ≤ H) : Assembly.Layout (cost p w h) q
      (Register p (Source.Translate.width p w + (extra p w a q H k + 1))) where
  label := label cx q H k m₀ y₀
  faithful := by
    intro x y hx hy g
    simp only [label,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at g
    have he := extras_inj _ _ _ _ _ _ _ _ g.2.2
    apply join_records y₀ h x y _ (records_eq y₀ cap x y he.2.2)
    apply packBase_inj cx (seedBits p) q _ _ hx hy
    exact Prod.ext he.1 (Prod.ext ((reorder p w).injective (Prod.ext g.1 g.2.1)) he.2.1)

section Flat
variable (w : ℕ) (cx : Address (Derive p) a) (q k : ℕ) (m₀ : Field p)

def aux (m : Field p) (d : DB (Derive p) (Seed p)) : Bits (extra p w a q 0 k + 1) :=
  extras (H:=0) (w:=w) m₀ m (rowBank cx q d) (fun _ => false) k

def flat := layout cx q 0 k m₀ (.inr m₀ : Entry p w) (Nat.le_refl 0)

theorem flat_label (x : Base p w) :
    (flat w cx q k m₀).label x = ((reorder p w x.2.1).1,
      concat ((reorder p w x.2.1).2,aux w cx q k m₀ x.1 x.2.2)) := by
  have e : records (.inr m₀ : Entry p w) 0 (h:=0) x = fun _ => false := by
    funext i
    have hi := i.isLt
    simp at hi
  simp only [flat,layout,label,e,aux]
  rfl

theorem aux_zero : aux w cx q k m₀ m₀ (fun _ => none) = fun _ => false := by
  unfold aux rowBank
  rw [Prep.empty_packed,extras_zero]

theorem aux_last (m : Field p) (d : DB (Derive p) (Seed p)) :
    aux w cx q k m₀ m d (Fin.last _) = false :=
  extras_last _ _ _ _ _

theorem aux_flag (m : Field p) (d : DB (Derive p) (Seed p)) :
    aux w cx q k m₀ m d 0 = decide (m ≠ m₀) := by
  have l {a b : ℕ} [NeZero a] (x : Bits a) (y : Bits b) [NeZero (a+b)] :
      concat (x,y) 0 = x 0 := by
    change concat (x,y) (Fin.castAdd b (0 : Fin a)) = _
    simp [concat,finSumFinEquiv]
  unfold aux extras
  rw [l,l]

end Flat

theorem aux_room (p : Profile) (w a q k : ℕ) : 0 < extra p w a q 0 k := by
  unfold extra
  omega
end
end Frodo.Security.SeedOnly.UniformGate.Physical
