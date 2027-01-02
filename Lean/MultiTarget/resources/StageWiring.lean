import StageMount

/-! Numbering the retained oracle bank, the source work bank, the free
message test, padded history and clean scratch. The response bits and
the sparse database stay out of the device's input. -/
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

open Hardware Physical.Suffix Routed.Joint QuantumSparseStorage.SlotGates
variable {A B : Type} {m : ℕ}

def two (a : A ↪ Fin n) (b : B ↪ Fin m) : A ⊕ B ↪ Fin (n+m) where
  toFun := Sum.elim (fun i => Fin.castAdd m (a i)) (fun j => Fin.natAdd n (b j))
  inj' := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (a.injective (by simpa using h))
    · exact (Physical.Suffix.ne _ _ h).elim
    · exact (Physical.Suffix.ne _ _ h.symm).elim
    · exact congrArg Sum.inr (b.injective (by simpa using h))

def up (l : ℕ) (a : A ↪ Fin n) : A ↪ Fin (l+n) where
  toFun i := Fin.natAdd l (a i)
  inj' := fun _ _ h => a.injective (by simpa using h)

def down (r : ℕ) (a : A ↪ Fin n) : A ↪ Fin (n+r) where
  toFun i := Fin.castAdd r (a i)
  inj' := fun _ _ h => a.injective (by simpa using h)

def point (j : Fin n) : Unit ↪ Fin n := ⟨fun _ => j,fun _ _ _ => rfl⟩

def reserve [Fintype A] [Rank A] (le : Fintype.card (Header p) + Fintype.card A ≤ k) :
    Header p ⊕ A ↪ Fin k :=
  ((Rank.enum (Header p ⊕ A)).symm.toEmbedding).trans
    ⟨Fin.castLE (by rwa [Fintype.card_sum]),by intro i j h; exact Fin.ext (congrArg (@Fin.val k) h)⟩

abbrev Bus (p : Profile) (w H : ℕ) (A : Type) := Fin (MatrixOracle.slots p) ⊕
  Fin (w+1) ⊕ Unit ⊕ Fin (H * Physical.entryWidth p w) ⊕ Header p ⊕ A

def extend : Raw p w H ↪ Bus p w H A where
  toFun := Sum.map id (Sum.map id (Sum.map id (Sum.map id Sum.inl)))
  inj' := by
    rintro (i|i|i|i|i) (j|j|j|j|j) h <;> simp_all

def right (p : Profile) (w H : ℕ) : A ↪ Bus p w H A where
  toFun i := .inr (.inr (.inr (.inr (.inr i))))
  inj' := by intro i j h; simpa using h

theorem extend_ne (i : Raw p w H) (j : A) : extend i ≠ right p w H j := by
  rcases i with i|i|i|i|i <;> intro h <;> cases h

abbrev size (p : Profile) (w q k : ℕ) := MatrixOracle.slots p + (innerWidth p w q k+1)
abbrev db (p : Profile) (q : ℕ) :=
  Physical.tableWidth p (addressWidth p) (2*(q+q)+Fintype.card (Derive p))

variable [Fintype A] [Rank A] (le : Fintype.card (Header p) + Fintype.card A ≤ k)

def base (w q : ℕ) : Bus p w (2*q) A ↪ Fin (size p w q k) := by
  let top := two (.refl (Fin (2*q*Physical.entryWidth p w))) (reserve le)
  let aux := down 1 (two (point (0 : Fin 1)) (up (8*p.secBytes) (up (db p q) top)))
  let mid := two (up (Source.Translate.spill p) (.refl (Fin (w+1)))) aux
  exact two (.refl (Fin (MatrixOracle.slots p))) mid

def pos (w q : ℕ) : Bus p w (2*q) A ↪ Fin (lastWire p w q k+1) :=
  down (size p w q k+3) (down 1 (base le w q))

def wire (w q : ℕ) : Wiring (Raw p w (2*q)) Unit A (lastWire p w q k+1) where
  src := extend.trans (pos le w q)
  dst := point (Routed.Joint.output p (innerWidth p w q k))
  tmp := (right p w (2*q)).trans (pos le w q)
  apart := by
    intro j i
    exact (down (size p w q k+3) (.refl (Fin (size p w q k+1)))).injective.ne
      (Physical.Suffix.ne (base le w q (extend i)) (0 : Fin 1))
  away := fun i j => (pos le w q).injective.ne (extend_ne i j)
  far := by
    intro i j
    exact (down (size p w q k+3) (.refl (Fin (size p w q k+1)))).injective.ne
      (Physical.Suffix.ne (base le w q (right p w _ j)) (0 : Fin 1)).symm

def heads : Header p ↪ Raw p w H where
  toFun := oneHot
  inj' := by intro i j h; simpa [oneHot] using h


theorem two_left (a : A ↪ Fin n) (b : B ↪ Fin m) (i : A) : two a b (.inl i) = Fin.castAdd m (a i) := rfl
theorem two_right (a : A ↪ Fin n) (b : B ↪ Fin m) (j : B) : two a b (.inr j) = Fin.natAdd n (b j) := rfl
theorem up_eq (l : ℕ) (a : A ↪ Fin n) (i : A) : up l a i = Fin.natAdd l (a i) := rfl
theorem down_eq (r : ℕ) (a : A ↪ Fin n) (i : A) : down r a i = Fin.castAdd r (a i) := rfl

end
end Frodo.Security.SeedOnly.UniformGate.Stage
