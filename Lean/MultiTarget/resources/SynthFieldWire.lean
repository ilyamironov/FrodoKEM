import BitRecordSave

/-! A bit-level transposition of the reply *and* its live/nonblank flag.
The selected endpoint is a wiring diagram over the input wires and literals.
The circuit acts on dirty replies, leaves arbitrary table and history contents
untouched, and restores scratch. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthField
open QuantumPuncture Structural.Control
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion PrivateCoins Rewind Assembly
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Source.Adaptive.Observation Source.Adaptive.Readout
open Physical.Suffix BitRecord
open private Physical.HistoryGate.join_inj from RouteEmbedBank
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {m n a u k b : ℕ}

abbrev width (n m a u k : ℕ) := n + (1+(m+(a+(u+k)))+1)

def cell (n m a u k : ℕ) : Fin (1+m) → Fin (width n m a u k) :=
  Fin.addCases
    (fun j => Fin.natAdd n (Fin.castAdd 1 (Fin.castAdd _ j)))
    (fun j => Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd _ j))))

theorem cell_val (n m a u k : ℕ) (j : Fin (1+m)) :
    (cell n m a u k j).val = n+j.val := by
  refine Fin.addCases ?_ ?_ j <;> intro i <;> simp [cell]

def one (b : ℕ) : Fin (1*b) ≃ Fin b where
  toFun j := (finProdFinEquiv.symm j).2
  invFun i := finProdFinEquiv (0,i)
  left_inv j := by
    have h : ((0 : Fin 1), (finProdFinEquiv.symm j).2) = finProdFinEquiv.symm j :=
      Prod.ext (Subsingleton.elim _ _) rfl
    dsimp only
    rw [h,Equiv.apply_symm_apply]
  right_inv i := by simp

def pin (n m a u k : ℕ) (hk : aux (1+m) ≤ k) :
    Fin (span n (1+m) 1) ↪ Fin (width n m a u k) where
  toFun := Fin.addCases (Fin.castAdd _)
    (Fin.addCases (fun i => cell n m a u k (one (1+m) i))
      (fun i => Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd m
        (Fin.natAdd a (Fin.natAdd u (Fin.castLE hk i))))))))
  inj' := by
    apply Physical.HistoryGate.join_inj
    · intro i j h; simpa using h
    · apply Physical.HistoryGate.join_inj
      · intro i j h
        apply (one (1+m)).injective
        apply Fin.ext
        simpa only [cell_val,Nat.add_left_cancel_iff] using congrArg Fin.val h
      · intro i j h; simpa using h
      · intro i j eq
        have h := congrArg Fin.val eq
        simp only [cell_val,Fin.val_natAdd,Fin.val_castLE,Fin.val_castAdd] at h
        omega
    · intro i j
      refine Fin.addCases ?_ ?_ j <;> intro t eq <;>
        have h := congrArg Fin.val eq <;>
        simp only [Fin.addCases_left,Fin.addCases_right,cell_val,Fin.val_natAdd,
          Fin.val_castLE,Fin.val_castAdd] at h <;> omega

def place (r : Header p) (x : Bits n) (y : Bits (1+m)) (t : Bits a)
    (v : Bits u) (k : ℕ) : Register p (width n m a u k) :=
  (r,concat (x,concat (concat ((concat.symm y).1,concat ((concat.symm y).2,
    concat (t,concat (v,zero k)))),zero 1)))

theorem cell_read (r : Header p) (x : Bits n) (y : Bits (1+m)) (t : Bits a)
    (v : Bits u) (k : ℕ) (i : Fin (1+m)) :
    (place r x y t v k).2 (cell n m a u k i) = y i := by
  obtain ⟨⟨c,b⟩,rfl⟩ := (@concat 1 m).surjective y
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [place,cell,low,high]

theorem insert (r : Header p) (x : Bits n) (y y' : Bits (1+m)) (t : Bits a)
    (v : Bits u) (hk : aux (1+m) ≤ k) :
    Placement.put (pin n m a u k hk) (place r x y t v k).2
      (frame r x (fun _ : Fin 1 => y') (fun _ => false)) =
      place r x y' t v k := by
  rw [unpack]
  refine Placement.put_eq _ _ _ _ rfl ?_ ?_
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [pin,place,low]
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro l
      simp [pin,high,low,cell_read,Physical.HistoryGate.rows,one]
    · intro l
      simp [pin,place,high,low,zero]
  · intro j
    unfold place
    refine Fin.addCases ?_ ?_ j
    · intro l _; simp only [low]
    intro l
    refine Fin.addCases ?_ ?_ l
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro l outside
        exact (outside (Fin.natAdd n (Fin.castAdd (aux (1+m))
          ((one (1+m)).symm (Fin.castAdd m l)))) (by simp [pin,cell])).elim
      intro l
      refine Fin.addCases ?_ ?_ l
      · intro j outside
        exact (outside (Fin.natAdd n (Fin.castAdd (aux (1+m))
          ((one (1+m)).symm (Fin.natAdd 1 j)))) (by simp [pin,cell])).elim
      · intro j _; simp only [low,high]
    · intro j _; simp only [high]

def gates (p : Profile) (a u : ℕ) (f : Format n (1+m)) (hk : aux (1+m) ≤ k) :=
  Placement.lift (pin n m a u k hk)
    ((code (Header p) f (0 : Fin 1)).map Op.localGate)

theorem resources (p : Profile) (a u : ℕ) (f : Format n (1+m))
    (hk : aux (1+m) ≤ k) (fee : ℕ) :
    (gates p a u f hk).length ≤ gateBound (1+m) ∧
    blockPhysical fee (gates p a u f hk) ≤ gateBound (1+m) + 1 := by
  rw [gates,Placement.length_lift,List.length_map,Placement.physical_lift,physical_eq]
  have v := budget_ok (Header p) f (0 : Fin 1) (portWidth p)
  exact ⟨v.1,Nat.add_le_add_right v.2 _⟩

theorem pull (h : Tape p) (T : Table p) (r : Header p) (x : Bits n)
    (y : Bits (1+m)) (t : Bits a) (v : Bits u) (f : Format n (1+m))
    (hk : aux (1+m) ≤ k) (ψ : State (Register p (width n m a u k))) :
    let z := Equiv.swap (zero (1+m)) (render f x) y
    gate h T (block (gates p a u f hk)) ψ (place r x z t v k) = ψ (place r x y t v k) := by
  intro z
  let e := pin n m a u k hk
  let base := (place r x y t v k).2
  let φ : State (Register p (span n (1+m) 1)) :=
    WithLp.toLp 2 fun l => ψ (Placement.put e base l)
  let i : Fin 1 := 0
  let row : Fin 1 → Bits (1+m) := fun _ => y
  have update : Function.update row i z = fun _ => z := by
    funext j; rw [Subsingleton.elim j i, Function.update_self]
  have ep := Placement.along h T e base ((code (Header p) f i).map Op.localGate)
    φ ψ (fun _ => rfl) (frame r x (Function.update row i z) (fun _ => false))
  rw [block_eq] at ep
  have out := ep.trans (action f i r x row φ)
  rw [update] at out
  change gate _ _ _ _ (Placement.put (pin n m a u k hk) (place r x y t v k).2
    (frame r x (fun _ : Fin 1 => z) (fun _ => false))) =
      ψ (Placement.put (pin n m a u k hk) (place r x y t v k).2
        (frame r x (fun _ : Fin 1 => y) (fun _ => false))) at out
  rw [insert,insert] at out
  exact out

/-- The live flag is determined by the *decoded* field. It must be updated
even though zero is a perfectly valid reply and the blank is arbitrary. -/
def stamp (b r : Field p) : Bits (1+8*p.secBytes) :=
  concat ((fun _ : Fin 1 => decide (r ≠ b)),replyBits b r)

theorem stamp_inj (b : Field p) : Function.Injective (stamp b) := by
  intro x y eq
  have h := congrArg Prod.snd (concat.injective eq)
  exact (bytes _).injective (Physical.offset_eq _ _ _ h)

theorem stamp_self (b : Field p) : stamp b b = zero _ := by
  simp [stamp,replyBits,Physical.offset_zero,Physical.concat_zero]

theorem stamp_swap (b y r : Field p) :
    Equiv.swap (zero _) (stamp b y) (stamp b r) = stamp b (Equiv.swap b y r) := by
  rw [←stamp_self b]
  simp only [Equiv.swap_apply_def,(stamp_inj b).eq_iff]
  split_ifs <;> rfl

theorem field_pull (h : Tape p) (T : Table p) (r : Header p) (x : Bits n)
    (b y l : Field p) (t : Bits a) (v : Bits u) (f : Format n (1+8*p.secBytes))
    (hf : render f x = stamp b y) (hk : aux (1+8*p.secBytes) ≤ k)
    (ψ : State (Register p (width n (8*p.secBytes) a u k))) :
    gate h T (block (gates p a u f hk)) ψ (place r x (stamp b l) t v k) =
      ψ (place r x (stamp b (Equiv.swap b y l)) t v k) := by
  have out := pull h T r x (stamp b (Equiv.swap b y l)) t v f hk ψ
  dsimp only at out
  rw [hf,stamp_swap,Equiv.swap_apply_self] at out
  exact out

end
end Frodo.Security.SeedOnly.UniformGate.SynthField
