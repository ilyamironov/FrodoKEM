import ReaderGuardNext

/-! Mixed-radix projection of the key register and its finite-profile
components. The underlying cursor coordinates are read separately. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open MatrixOracle (Packet)
open NormalForm.BitCircuit
open Source.Adaptive.Readout Hardware
open Streaming.Formula (Item)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U C : ℕ → ℕ} {d : ℕ}
variable {W : ℕ → ℕ} {w u c : ℕ}

structure Fixed (p : Profile) where
  reply : Bits (Source.replyWidth p)
  skip : Bool
  latch : Source.Position p → Bool
  zero : Bool
  tags : PairTag p
  someSlot : Bool
  denied : Bool
  data : Source.Adaptive.Readout.Data p
  deriving Fintype

def fixed (z : Key p w u c) : Fixed p :=
  ⟨z.1.reply,z.1.skip,z.1.latch,z.2.1,z.2.2.1,z.2.2.2.1.isSome,z.2.2.2.2.1,z.2.2.2.2.2⟩

abbrev LocalState (p : Profile) :=
  Bits (Source.replyWidth p) × Bool × (Source.Position p → Bool)
abbrev TailData (p : Profile) := Bool × Source.Adaptive.Readout.Data p
abbrev TailSlot (p : Profile) (c : ℕ) := Option (Fin c) × TailData p
abbrev TailTags (p : Profile) (c : ℕ) := PairTag p × TailSlot p c
abbrev TailZero (p : Profile) (c : ℕ) := Bool × TailTags p c
abbrev TailUser (p : Profile) (u : ℕ) := Fin u × LocalState p
abbrev TailRight (p : Profile) (w u : ℕ) := Fin (w+1) × TailUser p u
abbrev TailLeft (p : Profile) (w u : ℕ) := Fin (w+1) × TailRight p w u

def keyCursor (p : Profile) (c k : ℕ) := k / Fintype.card (TailZero p c)
def keyTarget (p : Profile) (w u c k : ℕ) := keyCursor p c k / Fintype.card (TailLeft p w u)
def keyLeft (p : Profile) (w u c k : ℕ) :=
  keyCursor p c k % Fintype.card (TailLeft p w u) / Fintype.card (TailRight p w u)
def keyRight (p : Profile) (w u c k : ℕ) :=
  keyCursor p c k % Fintype.card (TailLeft p w u) %
    Fintype.card (TailRight p w u) / Fintype.card (TailUser p u)
def keyUser (p : Profile) (w u c k : ℕ) :=
  keyCursor p c k % Fintype.card (TailLeft p w u) %
    Fintype.card (TailRight p w u) % Fintype.card (TailUser p u) / Source.localCard p

def keyRaw (p : Profile) (c k : ℕ) := k % Fintype.card (TailZero p c)
def keyTags (p : Profile) (c k : ℕ) := keyRaw p c k % Fintype.card (TailTags p c)
def keyRecords (p : Profile) (c k : ℕ) := keyTags p c k % Fintype.card (TailSlot p c)
def keySlot (p : Profile) (c k : ℕ) := keyRecords p c k / Fintype.card (TailData p)

def keyFixed (p : Profile) (c k : ℕ) : Fixed p :=
  let localState := valueAt (LocalState p) (keyCursor p c k % Source.localCard p)
  let zero := valueAt Bool (keyRaw p c k / Fintype.card (TailTags p c))
  let tags := valueAt (PairTag p) (keyTags p c k / Fintype.card (TailSlot p c))
  let tail := valueAt (TailData p) (keyRecords p c k % Fintype.card (TailData p))
  ⟨localState.1,localState.2.1,localState.2.2,zero,tags,decide (0 < keySlot p c k),tail.1,tail.2⟩

theorem keyCursor_eq (z : Key p w u c) :
    keyCursor p c (Rank.position z) = Rank.position z.1 :=
  (split_rank z.1 z.2).1

theorem keyTarget_eq (z : Key p w u c) :
    keyTarget p w u c (Rank.position z) = z.1.target.val := by
  rw [keyTarget,keyCursor_eq]
  let e := Source.stateEquiv p w u z.1
  exact (split_rank e.1 e.2).1

theorem keyLeft_eq (z : Key p w u c) :
    keyLeft p w u c (Rank.position z) = z.1.left.val := by
  let e := Source.stateEquiv p w u z.1
  rw [keyLeft,keyCursor_eq]
  exact congrArg (· / Fintype.card (TailRight p w u)) (split_rank e.1 e.2).2 |>.trans
    (split_rank e.2.1 e.2.2).1

theorem keyRight_eq (z : Key p w u c) :
    keyRight p w u c (Rank.position z) = z.1.right.val := by
  let e := Source.stateEquiv p w u z.1
  rw [keyRight,keyCursor_eq]
  change Rank.position (e.1,e.2) % Fintype.card (TailLeft p w u) % _ / _ = _
  rw [(split_rank e.1 e.2).2]
  exact congrArg (· / Fintype.card (TailUser p u)) (split_rank e.2.1 e.2.2).2 |>.trans
    (split_rank e.2.2.1 e.2.2.2).1

theorem keyUser_eq (z : Key p w u c) :
    keyUser p w u c (Rank.position z) = z.1.user.val := by
  let e := Source.stateEquiv p w u z.1
  rw [keyUser,keyCursor_eq]
  change Rank.position (e.1,e.2) % Fintype.card (TailLeft p w u) % _ % _ / _ = _
  rw [(split_rank e.1 e.2).2]
  change Rank.position (e.2.1,e.2.2) % Fintype.card (TailRight p w u) % _ / _ = _
  rw [(split_rank e.2.1 e.2.2).2]
  exact congrArg (· / Source.localCard p) (split_rank e.2.2.1 e.2.2.2).2 |>.trans
    (split_rank e.2.2.2.1 e.2.2.2.2).1

theorem keyRaw_eq (z : Key p w u c) :
    keyRaw p c (Rank.position z) = Rank.position z.2 :=
  (split_rank z.1 z.2).2

theorem keyTags_eq (z : Key p w u c) :
    keyTags p c (Rank.position z) = Rank.position z.2.2 := by
  rw [keyTags,keyRaw_eq]
  exact (split_rank z.2.1 z.2.2).2

theorem keyRecords_eq (z : Key p w u c) :
    keyRecords p c (Rank.position z) = Rank.position z.2.2.2 := by
  rw [keyRecords,keyTags_eq]
  exact (split_rank z.2.2.1 z.2.2.2).2

theorem keySlot_eq (z : Key p w u c) :
    keySlot p c (Rank.position z) = Rank.position z.2.2.2.1 := by
  rw [keySlot,keyRecords_eq]
  exact (split_rank z.2.2.2.1 z.2.2.2.2).1

theorem keyLocal_eq (z : Source.Cursors p w u) :
    Rank.position z % Source.localCard p = Rank.position (z.reply,z.skip,z.latch) := by
  change Rank.position (z.target,z.left,z.right,z.user,z.reply,z.skip,z.latch) %
      Fintype.card (LocalState p) = _
  have e {A B : Type} [Fintype A] [Rank A] [Fintype B] [Rank B]
      (i : A) (j : B) (h : Fintype.card (LocalState p) ∣ Fintype.card B) :
      Rank.position (i,j) % Fintype.card (LocalState p) =
        Rank.position j % Fintype.card (LocalState p) := by
    obtain ⟨l,e⟩ := h
    rw [Rank.position_pair,e,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have h₁ : Fintype.card (LocalState p) ∣ Fintype.card (TailUser p u) := by
    simp only [TailUser,Fintype.card_prod]
    exact dvd_mul_left _ _
  have h₂ : Fintype.card (LocalState p) ∣ Fintype.card (TailRight p w u) := by
    unfold TailRight
    simpa only [Fintype.card_prod] using dvd_mul_of_dvd_right h₁ (Fintype.card (Fin (w+1)))
  have h₃ : Fintype.card (LocalState p) ∣ Fintype.card (TailLeft p w u) := by
    unfold TailLeft
    simpa only [Fintype.card_prod] using dvd_mul_of_dvd_right h₂ (Fintype.card (Fin (w+1)))
  rw [e _ _ h₃,e _ _ h₂,e _ _ h₁]
  exact (split_rank z.user (z.reply,z.skip,z.latch)).2

theorem keyFixed_eq (z : Key p w u c) : keyFixed p c (Rank.position z) = fixed z := by
  have e₀ : keyRaw p c (Rank.position z) / Fintype.card (TailTags p c) =
      Rank.position z.2.1 := by
    rw [keyRaw_eq]; exact (split_rank z.2.1 z.2.2).1
  have e₁ : keyTags p c (Rank.position z) / Fintype.card (TailSlot p c) =
      Rank.position z.2.2.1 := by
    rw [keyTags_eq]; exact (split_rank z.2.2.1 z.2.2.2).1
  have e₂ : keyRecords p c (Rank.position z) % Fintype.card (TailData p) =
      Rank.position z.2.2.2.2 := by
    rw [keyRecords_eq]; exact (split_rank z.2.2.2.1 z.2.2.2.2).2
  have slot : decide (0 < keySlot p c (Rank.position z)) = z.2.2.2.1.isSome := by
    rw [keySlot_eq]
    cases z.2.2.2.1 <;> simp
  simp only [keyFixed,e₀,e₁,e₂,keyCursor_eq,keyLocal_eq,valueAt_pos,slot]
  rfl


variable (a : Source.Family p U W) (sz : Sizes U C)
    {k : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
    (index : Counter (packetInput p U C true) d k)

def countSlot (p : Profile) (d : ℕ) : Counter (packetInput p U C true) d
    (fun n _ _ => Fintype.card (TailSlot p (C n))) :=
  (((caps sz d p).add (Counter.const 1)).mul (Counter.const (Fintype.card (TailData p)))).congr
    (by intros; unfold TailSlot; simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin])

def countTags (p : Profile) (d : ℕ) : Counter (packetInput p U C true) d
    (fun n _ _ => Fintype.card (TailTags p (C n))) :=
  ((Counter.const (Fintype.card (PairTag p))).mul (countSlot sz p d)).congr
    (by intros; unfold TailTags; simp only [Fintype.card_prod])

def countZero (p : Profile) (d : ℕ) : Counter (packetInput p U C true) d
    (fun n _ _ => Fintype.card (TailZero p (C n))) :=
  ((Counter.const (Fintype.card Bool)).mul (countTags sz p d)).congr
    (by intros; unfold TailZero; simp only [Fintype.card_prod])

def countUser (p : Profile) (d : ℕ) : Counter (packetInput p U C true) d
    (fun n _ _ => Fintype.card (TailUser p (U n))) :=
  ((users sz d p).mul (Counter.const (Fintype.card (LocalState p)))).congr
    (by intros; unfold TailUser; simp only [Fintype.card_prod,Fintype.card_fin])

def countRight (d : ℕ) : Counter (packetInput p U C true) d
    (fun n _ _ => Fintype.card (TailRight p (W n) (U n))) :=
  ((span a d).mul (countUser sz p d)).congr
    (by intros; unfold TailRight; simp only [Fintype.card_prod,Fintype.card_fin])

def countLeft (d : ℕ) : Counter (packetInput p U C true) d
    (fun n _ _ => Fintype.card (TailLeft p (W n) (U n))) :=
  ((span a d).mul (countRight a sz d)).congr
    (by intros; unfold TailLeft; simp only [Fintype.card_prod,Fintype.card_fin])

def readCursor : Counter (packetInput p U C true) d
    (fun n x r => keyCursor p (C n) (k n x r)) :=
  index.div (countZero sz p d)

def readTarget : Counter (packetInput p U C true) d
    (fun n x r => keyTarget p (W n) (U n) (C n) (k n x r)) :=
  (readCursor sz index).div (countLeft a sz d)

def readLeft : Counter (packetInput p U C true) d
    (fun n x r => keyLeft p (W n) (U n) (C n) (k n x r)) :=
  ((readCursor sz index).mod (countLeft a sz d)).div (countRight a sz d)

def readRight : Counter (packetInput p U C true) d
    (fun n x r => keyRight p (W n) (U n) (C n) (k n x r)) :=
  (((readCursor sz index).mod (countLeft a sz d)).mod (countRight a sz d)).div (countUser sz p d)

def readUser : Counter (packetInput p U C true) d
    (fun n x r => keyUser p (W n) (U n) (C n) (k n x r)) :=
  ((((readCursor sz index).mod (countLeft a sz d)).mod (countRight a sz d)).mod
    (countUser sz p d)).div (Counter.const (Source.localCard p))

def readSlot : Counter (packetInput p U C true) d
    (fun n x r => keySlot p (C n) (k n x r)) :=
  (((index.mod (countZero sz p d)).mod (countTags sz p d)).mod
    (countSlot sz p d)).div (Counter.const (Fintype.card (TailData p)))

def readFixed (_a : Source.Family p U W) (sz : Sizes U C)
    (index : Counter (packetInput p U C true) d k) :
    Read (packetInput p U C true) d (fun n x r => keyFixed p (C n) (k n x r)) :=
  let loc := readValue (LocalState p) ((readCursor sz index).mod (Counter.const (Source.localCard p)))
  let raw := index.mod (countZero sz p d)
  let zero := readValue Bool (raw.div (countTags sz p d))
  let tags := readValue (PairTag p) ((raw.mod (countTags sz p d)).div (countSlot sz p d))
  let someSlot := Read.lt (Counter.const 0) (readSlot sz index)
  let records := (raw.mod (countTags sz p d)).mod (countSlot sz p d)
  let tail := readValue (TailData p) (records.mod (Counter.const (Fintype.card (TailData p))))
  (loc.pair (zero.pair (tags.pair (someSlot.pair tail)))).map (fun v =>
    Fixed.mk v.1.1 v.1.2.1 v.1.2.2 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
