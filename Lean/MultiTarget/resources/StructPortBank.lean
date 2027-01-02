import StructPortXor

/-! A concrete live cell, its answer, one enable, one constant and one
temporary bit. No other wire is addressed by the local cell operations. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Cell.Bank
open QuantumPuncture QuantumSparseHadamard
open QROM (wordXor)
open Frodo.KEM (Profile)
open Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly MatrixOracle.Fetch
open QuantumDecapInstrument.Sequence
open scoped Classical
noncomputable section
set_option maxHeartbeats 440000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {R : Type} {b : ℕ} {p : Profile}

abbrev Slot (b : ℕ) := Fin b ⊕ Fin b ⊕ Fin b ⊕ Fin 4
abbrev Width (b : ℕ) := b+(b+(b+4))

def ix (b : ℕ) : Slot b ≃ Fin (Width b) :=
  ((Equiv.refl _).sumCongr (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans
    finSumFinEquiv

def ctl (j : Fin 4) : Slot b := .inr (.inr (.inr j))

def cell (b : ℕ) : Wires b (Width b) where
  bit j := ix b (.inl j)
  temp j := ix b (.inr (.inl j))
  one := ix b (ctl 0)
  flag := ix b (ctl 1)
  apart := by
    constructor <;> simp [ctl,Function.Injective]

def output (b : ℕ) : Answer (cell b) where
  dst j := ix b (.inr (.inr (.inl j)))
  control := ix b (ctl 2)
  inj := by simp [Function.Injective]
  distinct := by simp [ctl]
  separate := by simp [cell]
  disjoint := by simp [cell,ctl]

def bits (en : Bool) (y : Bits b) (o : Option (Word b)) : Slot b → Bool
  | .inl j => digits (o.getD (zero b)) j
  | .inr (.inl _) => false
  | .inr (.inr (.inl j)) => y j
  | .inr (.inr (.inr j)) => if j=0 then true else if j=1 then o.isSome else if j=2 then en else false

def place (r : Header p) (en : Bool) (y : Bits b) (o : Option (Word b)) :
    Register p (Width b) := (r, bits en y o ∘ (ix b).symm)

theorem layout (r : Header p) (en : Bool) (y : Bits b) :
    Layout (cell b) (place r en y) := by
  constructor
  · simp [cell,place,ctl,bits]
  · simp [cell,place,ctl,bits]
  · simp [cell,place,bits]
  · constructor
    · simp [cell,place,bits]
    · intro x z i ne
      obtain ⟨k,rfl⟩ := (ix b).surjective i
      rcases k with k | (k | (k | k))
      · exact (ne k rfl).elim
      all_goals simp [place,bits]
    · intros; rfl
  · refine Prod.ext rfl ?_
    funext i
    obtain ⟨k,rfl⟩ := (ix b).surjective i
    rcases k with k | (k | (k | k))
    all_goals simp [place,setFlag,cell,ctl,Physical.HeaderGate.put,Function.update_apply,bits]
    fin_cases k <;> cases en <;> decide

theorem copy {h : Tape p} {T : Table p} (r : Header p) (en : Bool) (y : Bits b) (o : Option (Word b)) :
    Pull h T (controlledXor (output b) p) (place r en y o)
      (place r en (if en then wordXor y (digits (o.getD (zero b))) else y) o) := by
  refine xor_ok _ _ _ ?_ ?_ ?_
  · rfl
  · intro i ne
    obtain ⟨k,rfl⟩ := (ix b).surjective i
    rcases k with k | (k | (k | k))
    · simp [place,bits]
    · simp [place,bits]
    · exact (ne k rfl).elim
    · simp [place,bits]
  · intro i
    cases en <;> simp [place,output,cell,ctl,bits,wordXor]

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Cell.Bank
