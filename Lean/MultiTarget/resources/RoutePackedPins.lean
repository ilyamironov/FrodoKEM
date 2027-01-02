import RoutePackedPanel

namespace Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}

open Physical.Suffix Source.Translate
open Figure5LimitedEncoding (bits)
variable {n m r j : ℕ} {A B : Type}

/-! Position maps for two overlapping circuits. The port converter sees
the header spill, address, key, response and its private scratch. The
sparse reader sees the key, response, table, and a clean route workspace.
The original table stays in place, with only its wires renumbered. -/
def plus (e : A ≃ Fin n) (f : B ≃ Fin m) : A ⊕ B ≃ Fin (n+m) :=
  (e.sumCongr f).trans finSumFinEquiv

local infixr:50 " ⊞ " => plus
local notation "idF" => Equiv.refl (Fin _)
@[simp] theorem plus_inl (e : A ≃ Fin n) (f : B ≃ Fin m) (i : A) :
    (e ⊞ f) (.inl i) = Fin.castAdd m (e i) := rfl
@[simp] theorem plus_inr (e : A ≃ Fin n) (f : B ≃ Fin m) (i : B) :
    (e ⊞ f) (.inr i) = Fin.natAdd n (f i) := rfl

abbrev front (p : Profile) (a : ℕ) :=
  Fin (spill p) ⊕ Fin (bits p) ⊕ Fin a ⊕ Fin (Route.extra (spill p))
abbrev Top (p : Profile) (a : ℕ) :=
  (front p a ⊕ Fin 1) ⊕ Fin (panel p a + 3)
def topIx (p : Profile) (a : ℕ) : Top p a ≃ Fin (localSize (panel p a)) :=
  ((idF ⊞ idF ⊞ idF ⊞ idF) ⊞ idF) ⊞ idF

abbrev Blanks (p : Profile) (q a : ℕ) :=
  Val (spill p) ⊕ PartBits (q+2) a (spill p) ⊕ Route.Temp (q+2) a (spill p)
abbrev Reserve (p : Profile) (q a k : ℕ) :=
  (Fin (bits p) ⊕ Fin a ⊕ Fin (Route.extra (spill p))) ⊕
  (Fin 1 ⊕ Fin (panel p a + 3)) ⊕ Blanks p q a ⊕ Fin k

abbrev need (p : Profile) (q a k : ℕ) :=
  signals p a + ((1+(panel p a+3)) + (Fintype.card (Blanks p q a) + k))

abbrev size (p : Profile) (w q a H k : ℕ) :=
  Source.Translate.width p w + (Physical.extra p w a q H (need p q a k) + 1)
abbrev Full (p : Profile) (w q a H k : ℕ) :=
  (Fin (spill p) ⊕ Fin (w+1)) ⊕
    (Fin 1 ⊕ Fin (8*p.secBytes) ⊕ TableWire p a q ⊕ Fin (H*entryWidth p w) ⊕ Reserve p q a k) ⊕ Fin 1

def ix (p : Profile) (w q a H k : ℕ) : Full p w q a H k ≃ Fin (size p w q a H k) :=
  (idF ⊞ idF) ⊞ ((idF ⊞ idF ⊞ tableIndex q a _ ⊞ idF ⊞
    (idF ⊞ idF ⊞ idF) ⊞ (idF ⊞ idF) ⊞ Fintype.equivFin _ ⊞ idF) ⊞ idF)

def reserve (i : Reserve p q a k) : Full p w q a H k :=
  .inr (.inl (.inr (.inr (.inr (.inr i)))))

def upper : Top p a ↪ Full p w q a H k where
  toFun
    | .inl (.inl (.inl i)) => .inl (.inl i)
    | .inl (.inl (.inr i)) => reserve (.inl i)
    | .inl (.inr i) => reserve (.inr (.inl (.inl i)))
    | .inr i => reserve (.inr (.inl (.inr i)))
  inj' := by
    rintro (((i|i)|i)|i) (((j|j)|j)|j) <;> simp [reserve]

abbrev Lower (p : Profile) (q a : ℕ) :=
  Route.Pin (q+2) a (spill p) (Route.extra (spill p))

def lower : Lower p q a ↪ Full p w q a H k where
  toFun
    | .inl i => reserve (.inl (.inr (.inl i)))
    | .inr (.inl i) => reserve (.inr (.inr (.inl (.inl i))))
    | .inr (.inr (.inl i)) => .inr (.inl (.inr (.inr (.inl (tableOrder p q a i)))))
    | .inr (.inr (.inr (.inl i))) => reserve (.inr (.inr (.inl (.inr (.inl i)))))
    | .inr (.inr (.inr (.inr (.inl i)))) => reserve (.inr (.inr (.inl (.inr (.inr i)))))
    | .inr (.inr (.inr (.inr (.inr i)))) => reserve (.inl (.inr (.inr i)))
  inj' := by
    rintro (i|i|i|i|i|i) (j|j|j|j|j|j) <;> simp [reserve]
    exact fun h => (tableOrder p q a).injective h

def sideOne (p : Profile) (w q a H k : ℕ) :=
  (topIx p a).symm.toEmbedding.trans (upper.trans (ix p w q a H k).toEmbedding)

def sideTwo (p : Profile) (w q a H k : ℕ) :=
  (Route.ix (q+2) a (spill p) (Route.extra (spill p))).symm.toEmbedding.trans (lower.trans (ix p w q a H k).toEmbedding)

structure Fixed (p : Profile) (w H : ℕ) where
  work : Bits (w+1)
  use : Bits 1
  reply : Bits (8*p.secBytes)
  history : Bits (H*entryWidth p w)

def view (k : ℕ) (u : Fixed p w H) (t : TableWire p a q → Bool)
    (x : Register p (panel p a)) : Register p (size p w q a H k) :=
  let db : Bits (tableWidth p a q) := t ∘ (tableIndex q a _).symm
  let hw := concat.symm x.2
  (x.1,concat (concat (hw.1,u.work),
    concat (concat (u.use,concat (u.reply,concat (db,concat (u.history,
      concat (hw.2,fun _ => false))))),fun _ => false)))

theorem sideOne_read (k : ℕ) (u : Fixed p w H) (t : TableWire p a q → Bool)
    (x : Register p (panel p a)) (i : Fin (localSize (panel p a))) :
    (pad x false).2 i = (view k u t x).2 (sideOne p w q a H k i) := by
  obtain ⟨i,rfl⟩ := (topIx p a).surjective i
  obtain ⟨x1,x2⟩ := x
  obtain ⟨⟨s,z⟩,rfl⟩ := (concat (a:=spill p) (b:=signals p a)).surjective x2
  simp [sideOne]
  rcases i with (((i|i|i|i)|i)|i) <;>
    simp [view,upper,reserve,ix,pad,HeaderGate.pack,HeaderGate.packed,
      topIx,low,high]

theorem sideOne_off (k : ℕ) (u : Fixed p w H) (t : TableWire p a q → Bool)
    (x y : Register p (panel p a)) (j : Fin (size p w q a H k))
    (off : ∀ i, sideOne p w q a H k i ≠ j) :
    (view k u t x).2 j = (view k u t y).2 j := by
  obtain ⟨j,rfl⟩ := (ix p w q a H k).surjective j
  have exclude (i : Top p a) : upper i ≠ j := by
    have h := off (topIx p a i)
    simpa [sideOne] using h
  rcases j with (i|i)|((i|i|i|i|(i|i|i)|(i|i)|i)|i) <;>
    simp [view,ix,low,high]
  · exact (exclude (.inl (.inl (.inl i))) rfl).elim
  · exact (exclude (.inl (.inl (.inr (.inl i)))) rfl).elim
  · exact (exclude (.inl (.inl (.inr (.inr (.inl i))))) rfl).elim
  · exact (exclude (.inl (.inl (.inr (.inr (.inr i))))) rfl).elim

variable [LinearOrder (Derive p)] (cx : Address (Derive p) a)
local notation "D" => DB (Derive p) (Seed p)

def runView (q k : ℕ) (u : Fixed p w H) (y : Source.Wires p w) (r : D) :=
  view k u (rowBank cx q r) (exit cx (Source.view p w y).1)

theorem sideTwo_read (q k : ℕ) (u : Fixed p w H) (y : Source.Wires p w) (r : D)
    (i : Fin (Measured.bankSize p q a)) :
    (Route.live q (Measured.tag p) cx (Measured.coding p) (Measured.stage y)
      (QuantumSparseStorage.encode r)).2 i =
    (runView cx q k u y r).2 (sideTwo p w q a H k i) := by
  obtain ⟨i,rfl⟩ := (Route.ix (q+2) a (spill p) (Route.extra (spill p))).surjective i
  erw [Route.live,Route.before,Route.at_ix]
  simp [sideTwo]
  rcases i with i|i|i|i|i|i <;>
    simp [runView,view,lower,reserve,ix,exit,low,high]
  all_goals first | rfl | exact (table_bits cx r _).symm

theorem sideTwo_off (q k : ℕ) (u : Fixed p w H) (y : Source.Wires p w) (r : D)
    (y' : Source.Wires p w) (r' : D) (same : y.1 0 = y'.1 0)
    (j : Fin (size p w q a H k)) (off : ∀ i, sideTwo p w q a H k i ≠ j) :
    (runView cx q k u y r).2 j = (runView cx q k u y' r').2 j := by
  obtain ⟨j,rfl⟩ := (ix p w q a H k).surjective j
  have exclude (i : Lower p q a) : lower i ≠ j := by
    have h := off (Route.ix (q+2) a (spill p) (Route.extra (spill p)) i)
    simpa [sideTwo] using h
  have e : (Source.view p w y).1.2.1 = (Source.view p w y').1.2.1 := same
  rcases j with (i|i)|((i|i|i|i|(i|i|i)|(i|i)|i)|i) <;>
    simp [runView,view,exit,ix,low,high,e]
  · obtain ⟨i,rfl⟩ := (tableOrder p q a).surjective i
    exact (exclude (.inr (.inr (.inl i))) rfl).elim
  · exact (exclude (.inl i) rfl).elim
  · exact (exclude (.inr (.inr (.inr (.inr (.inr i))))) rfl).elim

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed
