import UniformBridge
import UniformTranslate
import PrepPacked

/-! # Physical register numbering for the deferred monitor

The source's two ports remain on the physical header. Response, bounded
seed table, deferred records and auxiliary wires use successive work
blocks. Offsets depend only on widths, including the public bound H on
the number of records. -/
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

def bitIndex : Unit ≃ Fin 1 := ⟨fun _ => 0,fun _ => (),fun _ => rfl,fun _ => Subsingleton.elim _ _⟩

def rowIndex (a b : ℕ) : Slot a b ≃ Fin (1+(a+(1+b))) :=
  (Equiv.sumCongr bitIndex ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr bitIndex (Equiv.refl _)).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

def tableIndex (q a b : ℕ) : TableBits (q+2) a b ≃ Fin ((q+2)*(1+(a+(1+b)))) :=
  (Equiv.prodCongr (Equiv.refl _) (rowIndex a b)).trans finProdFinEquiv

abbrev Base (p : Profile) (w : ℕ) :=
  Field p × Source.Wires p w × DB (Derive p) (Seed p)
abbrev Entry (p : Profile) (w : ℕ) :=
  (Source.Wires p w ⊕ Option (Derive p)) ⊕ Field p

/-- Padding uses the reply constructor, so its payload depends only on
the profile, even when the source workspace grows. -/
abbrev emptyEntry (p : Profile) (w : ℕ) : Entry p w := .inr (Classical.arbitrary (Field p))

abbrev Label (p : Profile) (w h : ℕ) := Control.Space (Base p w) (Entry p w) h

def address (p : Profile) : Derive p ↪ Bits (addressWidth p) :=
  pair (bytes _) (pair (bytes _) (bytes _))

def optional {I : Type} {b : ℕ} (e : I ↪ Bits b) : Option I ↪ Bits (1+b) where
  toFun
    | none => concat (fun _ => false, fun _ => false)
    | some x => concat (fun _ => true, e x)
  inj' := by
    rintro (_|i) (_|j) g <;> simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq] at g
    · rfl
    · exact Bool.false_ne_true (congrFun g.1 0) |>.elim
    · exact Bool.false_ne_true (congrFun g.1 0).symm |>.elim
    · exact congrArg some (e.injective g.2)

def entryWidth (p : Profile) (w : ℕ) :=
  1 + (1 + ((Source.frameWidth p+(w+1)) + (1+addressWidth p)) + 8*p.secBytes)

def entryCode (p : Profile) (w : ℕ) : Entry p w ↪ Bits (entryWidth p w) :=
  tagged (tagged (Source.encoding p w) (optional (address p))) (bytes _)

/-- Records are ordered from the outermost split to the innermost.
Padding to the fixed bound uses the blank label. -/
def history {I Y : Type} (blank : Y) : (h : ℕ) → Control.Space I Y h → ℕ → Y :=
  Nat.rec (motive := fun h => Control.Space I Y h → ℕ → Y)
    (fun _ _ => blank) (fun _ g x i => Nat.casesOn i x.1 (g x.2))

theorem history_start {I Y : Type} (blank : Y) (x : I) (h i : ℕ) :
    history blank h (Prep.start blank x h) i = blank := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem join_records {I Y : Type} (blank : Y) (h : ℕ)
    (x y : Control.Space I Y h)
    (hv : Control.visible I Y h x = Control.visible I Y h y)
    (hh : ∀ i < h, history blank h x i = history blank h y i) : x = y := by
  induction h with
  | zero => exact hv
  | succ h ih =>
    change Y × Control.Space I Y h at x y
    exact Prod.ext (hh 0 (by omega)) (ih x.2 y.2 hv fun i hi => hh (i+1) (by omega))

def offset {b : ℕ} (z x : Bits b) := QROM.wordXor z x

theorem offset_eq {b : ℕ} (z x y : Bits b) (e : offset z x = offset z y) : x = y := by
  funext i
  have h := congrFun e i
  simp only [offset,QROM.wordXor] at h
  cases hz : z i <;> simp [hz] at h <;> exact h

theorem offset_zero {b : ℕ} (z : Bits b) : offset z z = fun _ => false := by
  funext i
  simp [offset,QROM.wordXor]

def records (y₀ : Entry p w) (H : ℕ) (x : Label p w h) : Bits (H*entryWidth p w) :=
  fun i =>
    let j := finProdFinEquiv.symm i
    offset (entryCode p w y₀) (entryCode p w (history y₀ h x j.1.val)) j.2

theorem records_eq (y₀ : Entry p w) (cap : h ≤ H) (x y : Label p w h)
    (g : records y₀ H x = records y₀ H y) (i : ℕ) (hi : i < h) :
    history y₀ h x i = history y₀ h y i := by
  apply (entryCode p w).injective
  apply offset_eq (entryCode p w y₀)
  funext j
  have e := congrFun g (finProdFinEquiv (⟨i,lt_of_lt_of_le hi cap⟩,j))
  simpa only [records,Equiv.symm_apply_apply] using e

end
end Frodo.Security.SeedOnly.UniformGate.Physical
