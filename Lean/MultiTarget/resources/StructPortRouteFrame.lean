import StructPortRouteRead

/-! Physical layout of the exposed cell, including the scratch
for decoding and the separate XOR destination. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Route
open NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open QuantumPuncture QuantumSparseHadamard
open Frodo.KEM (Profile)
open Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly MatrixOracle.Fetch
open QuantumDecapInstrument.Sequence
open scoped Classical
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {H X R Z : Type} {q a b c : ℕ} {p : Profile}
abbrev extra (b : ℕ) := b+(b+3)
abbrev extraSlot (b : ℕ) := Fin b ⊕ Fin b ⊕ Fin 3

def addr (b : ℕ) : extraSlot b ≃ Fin (extra b) :=
  ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv

def pad (en : Bool) (y : Bits b) : Bits (extra b) :=
  Sum.elim (fun _=>false) (Sum.elim y (fun k : Fin 3 => if k=0 then true else if k=1 then en else false)) ∘
    (addr b).symm

def ext (q a b : ℕ) (k : Fin 3) := ix q a b (extra b) (rest (addr b (.inr (.inr k))))

def bank (q a b : ℕ) : Cell.Wires b (width q a b (extra b)) where
  bit j := ix q a b _ (part (.inl (.inr j)))
  temp j := ix q a b _ (rest (addr b (.inl j)))
  one := ext q a b 0
  flag := ix q a b _ (part (.inl (.inl ())))
  apart := by constructor <;> simp [ext,part,rest,Function.Injective]

def output (q a b : ℕ) : Cell.Answer (bank q a b) where
  dst j := ix q a b _ (rest (addr b (.inr (.inl j))))
  control := ext q a b 1
  inj := by simp [rest,Function.Injective]
  distinct := by simp [ext,rest]
  separate := by simp [bank,part,rest]
  disjoint := by simp [bank,ext,part,rest]

def frame (r : H) (u : Bits a) (en : Bool) (y : Bits b) (t : TBits q a b) :=
  line r u (pad en y) t

theorem layout (r : H) (u : Bits a) (en : Bool) (y : Bits b) (t : TBits q a b) :
    Cell.Layout (bank q a b) (frame r u en y t) := by
  constructor
  · simp [bank,frame,line,at_ix,part,bit,payload]
  · simp [bank,frame,line,at_ix,ext,rest,bit,pad]
  · simp [bank,frame,line,at_ix,rest,bit,pad]
  · constructor
    · simp [bank,frame,line,at_ix,part,bit,payload]
    · intro x z i ne
      obtain ⟨k,rfl⟩ := (ix q a b (extra b)).surjective i
      rcases k with k | (k | (k | (((k|k)|k) | k)))
      all_goals first | exact (ne k rfl).elim | simp [frame,line,at_ix,bit,payload]
    · intros; rfl
  · unfold frame line
    rw [Cell.setFlag]
    change _ = ((label _ _ _ _ _).1, Physical.HeaderGate.put _ (ix q a b _ (part (.inl (.inl ())))) _)
    rw [put_part]
    congr 1
    funext i
    rcases i with ((k | k) | k) <;> simp [payload]

theorem copy {h : Tape p} {T : Table p} (r : Header p) (u : Bits a) (en : Bool) (y : Bits b)
    (t : TBits q a b) (o : Option (Word b)) :
    Pull h T (Cell.controlledXor (output q a b) p) (frame r u en y t o)
      (frame r u en (if en then QROM.wordXor y (Cell.digits (o.getD (zero b))) else y) t o) := by
  refine Cell.xor_ok _ _ _ ?_ ?_ ?_
  · rfl
  · intro i ne
    obtain ⟨k,rfl⟩ := (ix q a b (extra b)).surjective i
    rcases k with k | (k | (k | (k | (k | k))))
    all_goals simp [frame,line,at_ix,bit]
    obtain ⟨j,rfl⟩ := (addr b).surjective k
    rcases j with j | (j | j)
    · simp [pad]
    · exact (ne j rfl).elim
    · simp [pad]
  · intro i
    cases en <;> simp [frame,line,at_ix,bit,payload,output,bank,ext,rest,part,pad,QROM.wordXor]

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Route
