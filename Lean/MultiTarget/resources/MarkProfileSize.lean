import MarkCompare
import MarkDotSize

/-! Per-slot Boolean formula bounds. A sample uses a 16-bit decision tree,
a message cell uses a b-bit decision tree, and every matrix entry is
computed by a balanced dot product followed by one or two word additions. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (Rank anyOf any_size both eqBit)
variable {p : Profile}

def askBound (p : Profile) := RowCheck.tagWidth p * 2 + 2
def sameBound (p : Profile) := (8*p.secBytes)*2 + 1

def noiseBound := Word.lookupBound 16 0
def messageBound (p : Profile) := Word.lookupBound p.b 0
def coordBound (p : Profile) :=
  Word.addBound p.d (Word.dotBound p.d p.n noiseBound 0) noiseBound
def finalCoordBound (p : Profile) := Word.addBound p.d (coordBound p) (messageBound p)

def leftBound (p : Profile) := (8*p.n)*(Word.eqBound p.d 0 (coordBound p)+2)+1
def rightBound (p : Profile) := (8*8)*(Word.eqBound p.d 0 (finalCoordBound p)+2)+1
def bodyBound (p : Profile) := leftBound p + rightBound p + 1

theorem equalPins_size {n : ℕ} (a b : Fin n → Pin p) :
    (equalPins a b).size ≤ n*2+1 := by
  have h := any_size (d:=1) (fun i => Expr.lut (fun u v _ => u ^^ v)
    (.var (a i)) (.var (b i)) (.bit false)) (fun _ => le_rfl)
  rw [Fintype.card_fin] at h
  exact Nat.add_le_add_right h 1

theorem every_size {I A : Type} [Fintype A] [Rank A] {L : ℕ} (f : A → Expr I)
    (hf : ∀ i, (f i).size ≤ L) : (every f).size ≤ Fintype.card A * (L+2)+1 := by
  have h := any_size (d:=L+1) (fun i => eqBit (f i) false)
    (fun i => Nat.add_le_add_right (hf i) 1)
  exact Nat.add_le_add_right h 1

theorem noise_size (m : Fin (2*(8*p.n)+64)) :
    Word.Bound (noise (p:=p) m) noiseBound := by
  have raw : Word.Bound (fun k : Fin 16 => Expr.var (Pin.noise (p:=p) m k)) 0 :=
    fun _ => le_rfl
  exact raw.lookup (sample p)

theorem message_size (p : Profile) (i j : Fin 8) :
    Word.Bound (message (p:=p) i j) (messageBound p) := by
  have raw : Word.Bound (fun k : Fin p.b => Expr.var (Pin.chunk (p:=p) i j k)) 0 :=
    fun _ => le_rfl
  exact raw.lookup (fun z => (Ietf.ec p (BitVec.ofFin z)).toFin)

private theorem random_size (p : Profile) (i : Fin 8) (j : Fin p.n) :
    Word.Bound (randomRow (p:=p) i j) noiseBound :=
  noise_size (p:=p) (index (p:=p) i j false)

theorem left_size (p : Profile) (i : Fin 8) (j : Fin p.n) :
    Word.Bound (left (p:=p) i j) (coordBound p) := by
  have mat : ∀ t, Word.Bound (matRow (p:=p) j t) 0 := fun _ _ => le_rfl
  exact (Word.dot_size (random_size p i) mat).add
    (noise_size (p:=p) (index (p:=p) i j true))

theorem right_size (p : Profile) (i j : Fin 8) :
    Word.Bound (right (p:=p) i j) (finalCoordBound p) := by
  have key : ∀ t, Word.Bound (keyRow (p:=p) j t) 0 := fun _ _ => le_rfl
  exact ((Word.dot_size (random_size p i) key).add
    (noise_size (p:=p) (tailIndex p i j))).add (message_size p i j)

theorem leftMatch_size (p : Profile) : (leftMatch p).size ≤ leftBound p := by
  have h := every_size (L:=Word.eqBound p.d 0 (coordBound p))
    (fun z : Fin 8 × Fin p.n => Word.eq (lhs (p:=p) z.1 z.2) (left z.1 z.2))
    (fun z => Word.eq_size (fun _ => le_rfl) (left_size p z.1 z.2))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact h

theorem rightMatch_size (p : Profile) : (rightMatch p).size ≤ rightBound p := by
  have h := every_size (L:=Word.eqBound p.d 0 (finalCoordBound p))
    (fun z : Fin 8 × Fin 8 => Word.eq (rhs (p:=p) z.1 z.2) (right z.1 z.2))
    (fun z => Word.eq_size (fun _ => le_rfl) (right_size p z.1 z.2))
  rw [Fintype.card_prod,Fintype.card_fin] at h
  exact h

theorem profile_size (p : Profile) :
    (test p).ask.size ≤ askBound p ∧
    (test p).matchesRow.size ≤ sameBound p ∧
    (test p).ciphertext.size ≤ bodyBound p := by
  refine ⟨?_,equalPins_size _ _,?_⟩
  · simp only [test,asked,both,Expr.size,Nat.zero_add]
    exact Nat.add_le_add_right (equalPins_size (p:=p) .stored .request) 1
  · exact Nat.add_le_add_right (Nat.add_le_add (leftMatch_size p) (rightMatch_size p)) 1

end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
