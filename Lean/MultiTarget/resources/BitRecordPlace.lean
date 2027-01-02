import BitRecord
import RouteEmbedSave

/-! Moving the binary transposition to the shared response and history banks.
The proof treats the remaining data, sparse table and both ports as arbitrary
spectators. The operation carries its own fixed amount of clean scratch. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord
open QuantumPuncture Structural.Control
open StructPort.Route (streamPos bootPos lenPos parsePos)
open Frodo Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly
open Physical.Suffix
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {H : Type} {m b d n a k : ℕ} {p : Profile}
abbrev aux (b : ℕ) := 1 + (3*budget b + 2)
abbrev capacity (n m a d b k : ℕ) := Physical.HistoryGate.size n m a d b k

theorem aux_eq (b : ℕ) : aux b = 12*b+12 := by unfold aux budget; omega

theorem unpack (r : H) (x : Bits m) (v : Fin d → Bits b) :
    frame r x v (fun _ => false) =
      (r,concat (x,concat (Physical.HistoryGate.rows v,zero (aux b)))) := by
  refine Prod.ext rfl ?_
  funext j
  obtain ⟨i,rfl⟩ := (pos m b d).surjective j
  rw [wire]
  rcases i with i | (⟨i,j⟩ | (i | i))
  all_goals simp [pos,finSumFinEquiv,concat,Physical.HistoryGate.rows,zero]

def embed (n m a d b k : ℕ) (h : aux b ≤ k) :
    Fin (span m b d) ↪ Fin (capacity n m a d b k) :=
  ⟨Fin.addCases
    (fun j => Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd _ j))))
    (fun j => Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd m
      (Fin.natAdd a (Fin.castLE (Nat.add_le_add_left h (d*b)) j))))))
  ,by
    intro i j
    revert j
    refine Fin.addCases ?_ ?_ i <;> intro i j <;> refine Fin.addCases ?_ ?_ j <;>
      intro j eq <;> have g := congrArg Fin.val eq <;>
      simp only [Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd,
        Fin.val_castLE] at g ⊢ <;> apply Fin.ext <;>
      simp only [Fin.val_castAdd,Fin.val_natAdd] <;> omega⟩

theorem embed_left (n m a d b k : ℕ) (h : aux b ≤ k) (j : Fin m) :
    embed n m a d b k h (Fin.castAdd _ j) =
      Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd _ j))) := by
  change Fin.addCases (motive:=fun _ => Fin (capacity n m a d b k))
    (fun j : Fin m => Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd _ j))))
    (fun j : Fin (d*b+aux b) => Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd m
      (Fin.natAdd a (Fin.castLE (Nat.add_le_add_left h (d*b)) j))))))
    (Fin.castAdd _ j) = _
  rw [Fin.addCases_left]

theorem embed_right (n m a d b k : ℕ) (h : aux b ≤ k) (j : Fin (d*b+aux b)) :
    embed n m a d b k h (Fin.natAdd m j) =
      Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd m
        (Fin.natAdd a (Fin.castLE (Nat.add_le_add_left h (d*b)) j))))) := by
  change Fin.addCases (motive:=fun _ => Fin (capacity n m a d b k))
    (fun j : Fin m => Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd _ j))))
    (fun j : Fin (d*b+aux b) => Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd m
      (Fin.natAdd a (Fin.castLE (Nat.add_le_add_left h (d*b)) j))))))
    (Fin.natAdd _ j) = _
  rw [Fin.addCases_right]

def bank (r : H) (x : Bits n) (c : Bits 1) (s : Bits m) (t : Bits a)
    (v : Fin d → Bits b) (k : ℕ) : Core H (capacity n m a d b k) :=
  (r,Physical.HistoryGate.frame m a x c s t v (zero k))

theorem insert (r : H) (x : Bits n) (c : Bits 1) (s : Bits m) (t : Bits a)
    (v v' : Fin d → Bits b) (h : aux b ≤ k) :
    Placement.put (embed n m a d b k h) (bank r x c s t v k).2 (frame r s v' (fun _ => false)) =
      bank r x c s t v' k := by
  rw [unpack]
  refine Placement.put_eq _ _ _ _ rfl ?_ ?_
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [bank,Physical.HistoryGate.frame,embed_left,high,low]
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro l
      have e : Fin.castLE (Nat.add_le_add_left h (d*b)) (Fin.castAdd (aux b) l) =
          Fin.castAdd k l := rfl
      simp only [bank,Physical.HistoryGate.frame,embed_right,e,high,low]
    · intro l
      have e : Fin.castLE (Nat.add_le_add_left h (d*b)) (Fin.natAdd (d*b) l) =
          Fin.natAdd (d*b) (Fin.castLE h l) := rfl
      simp only [bank,Physical.HistoryGate.frame,embed_right,e,high,low]
  · intro j
    revert j
    unfold bank Physical.HistoryGate.frame
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro l _; simp only [low]
    intro l
    refine Fin.addCases ?_ ?_ l
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro l _; simp only [low,high]
      intro l
      refine Fin.addCases ?_ ?_ l
      · intro j _; simp only [low,high]
      intro j
      refine Fin.addCases ?_ ?_ j
      · intro l _; simp only [low,high]
      intro l
      refine Fin.addCases ?_ ?_ l
      · intro j outside
        exact (outside (Fin.natAdd m (Fin.castAdd (aux b) j)) (by
          rw [embed_right]
          rfl)).elim
      · intro j _; simp only [low,high]
    · intro j _; simp only [high]

def mounted (p : Profile) (n a : ℕ) (f : Format m b) (i : Fin d) (h : aux b ≤ k) :=
  Placement.lift (embed n m a d b k h) ((code (Header p) f i).map Op.localGate)

theorem resources (p : Profile) (n a : ℕ) (f : Format m b) (i : Fin d)
    (h : aux b ≤ k) (fee : ℕ) :
    (mounted p n a f i h).length ≤ gateBound b ∧
    blockPhysical fee (mounted p n a f i h) ≤ gateBound b + 1 := by
  rw [mounted,Placement.length_lift,List.length_map,Placement.physical_lift,physical_eq]
  have v := budget_ok (Header p) f i (portWidth p)
  exact ⟨v.1,Nat.add_le_add_right v.2 _⟩

theorem mounted_pull (h : Tape p) (T : Table p) (r : Header p) (x : Bits n) (c : Bits 1)
    (s : Bits m) (t : Bits a) (f : Format m b) (i : Fin d) (v : Fin d → Bits b)
    (hk : aux b ≤ k) (ψ : State (Register p (capacity n m a d b k))) :
    let y := Equiv.swap (zero b) (render f s) (v i)
    gate h T (block (mounted p n a f i hk)) ψ (bank r x c s t (Function.update v i y) k) =
      ψ (bank r x c s t v k) := by
  intro y
  let e := embed n m a d b k hk
  let z := (bank r x c s t v k).2
  let φ : State (Register p (span m b d)) := WithLp.toLp 2 fun l => ψ (Placement.put e z l)
  have one := Placement.along h T e z ((code (Header p) f i).map Op.localGate)
    φ ψ (fun _ => rfl) (frame r s (Function.update v i y) (fun _ => false))
  rw [block_eq] at one
  have result := one.trans (action f i r s v φ)
  change gate _ _ _ _ (Placement.put (embed n m a d b k hk) (bank r x c s t v k).2
    (frame r s (Function.update v i y) (fun _ => false))) =
      ψ (Placement.put (embed n m a d b k hk) (bank r x c s t v k).2
        (frame r s v (fun _ => false))) at result
  rw [insert,insert] at result
  exact result

theorem cap_pos (n m a d b k : ℕ) : 0 < capacity n m a d b k := by
  unfold capacity Physical.HistoryGate.size
  omega

def tokensAt (p : Profile) (n a : ℕ) (f : Format m b) (i : Fin d) (h : aux b ≤ k) :=
  streamPos (mounted p n a f i h) (cap_pos n m a d b k)

theorem tokens_bound (p : Profile) (n a : ℕ) (f : Format m b) (i : Fin d) (h : aux b ≤ k) :
    (tokensAt p n a f i h).length ≤ (3*capacity n m a d b k+6)*(gateBound b+1) :=
  (lenPos _ (cap_pos ..)).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (resources p n a f i h 0).1 _))

theorem parsed_at (p : Profile) (n a : ℕ) (f : Format m b) (i : Fin d) (h : aux b ≤ k) :
    bootPos (tokensAt p n a f i h) (cap_pos ..) = block (mounted p n a f i h) :=
  parsePos ..

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord
