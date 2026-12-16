import FO.Xor

/-!
# Bit strings and a tagged rejection response

The length of the coin string and the length of the session key may differ.
Success XORs the key into the answer word and flips a separate validity bit.
Failure leaves both registers alone, representing the all-zero response.
The address may be any function of the untouched registers.
-/
namespace FO

abbrev Bits (n : ℕ) := Fin n → Bool

def bitsZero (n : ℕ) : Bits n := fun _ => false

private def xorWord {n : ℕ} (x y : Bits n) : Bits n := fun i => Bool.xor (x i) (y i)

private lemma xorWord_inv {n : ℕ} (x : Bits n) : Function.Involutive (xorWord x) := by
  intro y
  funext i
  simp [xorWord]

def bitsXor (n : ℕ) : CoinXor (Bits n) (bitsZero n) where
  act x := (xorWord_inv x).toPerm _
  init x := by funext i; exact Bool.xor_false (x i)
  inv x := xorWord_inv x

lemma bitsXor_apply (n : ℕ) (x y : Bits n) (i : Fin n) :
    (bitsXor n).act x y i = Bool.xor (x i) (y i) := rfl

lemma bitsXor_comm (n : ℕ) (x y z : Bits n) :
    (bitsXor n).act x ((bitsXor n).act y z) =
      (bitsXor n).act y ((bitsXor n).act x z) := by
  funext i
  simp only [bitsXor_apply, ← Bool.xor_assoc, Bool.xor_comm (x i) (y i)]

lemma bitsXor_valid (n : ℕ) :
    ValidAction (bitsZero n) (bitsXor n) (bitsXor n).act :=
  CoinXor.valid _ _ (bitsXor_comm n)

variable {W M R C : Type}

def bitsHash (n : ℕ) (addr : W → M) : Probe M (Bits n) (Bits n × W) :=
  ordinaryHash (bitsZero n) (bitsXor n) addr

lemma bitsHash_valid (n : ℕ) (addr : W → M) :
    ValidAction (bitsZero n) (bitsXor n) (bitsHash n addr).act :=
  (bitsXor_valid n).pair W

private def flipFlag (W : Type) : Equiv.Perm (Bool × W) :=
  Equiv.prodCongr (Function.Involutive.toPerm Bool.not Bool.not_not) (Equiv.refl W)

def bitsDecap (n : ℕ) (addr : W → C) :
    Probe C (Option (Bits n)) (Bits n × Bool × W) where
  addr z := addr z.2.2
  act
    | none => Equiv.refl _
    | some k => Equiv.prodCongr ((bitsXor n).act k) (flipFlag W)
  fixed y _ := by cases y <;> rfl

lemma bitsDecap_failure (n : ℕ) (addr : W → C) (z : Bits n × Bool × W) :
    (bitsDecap n addr).act none z = z := rfl

lemma bitsDecap_success (n : ℕ) (addr : W → C) (k t : Bits n) (b : Bool) (w : W) :
    (bitsDecap n addr).act (some k) (t,b,w) =
      (fun i => Bool.xor (k i) (t i), !b, w) := rfl

lemma bitsDecap_valid (n : ℕ) (addr : W → C) :
    ValidAction (bitsZero n) (bitsXor n) (fun k => (bitsDecap n addr).act (some k)) := by
  rintro y z ⟨t,b,w⟩
  cases b
  · exact congrArg (fun t => (t, true, w)) (bitsXor_valid n y z t)
  · exact congrArg (fun t => (t, false, w)) (bitsXor_valid n y z t)

variable [Fintype W] {n : ℕ}

/-- A shared answer register supports both hash and decapsulation gates.
The other gates and the choice of address at each call are unrestricted. -/
def StandardBits (s : Program M R C (Bits n) (Bits n × Bool × W)) : Prop :=
  ∀ t ∈ s, match t with
    | .hash a => ∃ addr : Bool × W → M, a = bitsHash n addr
    | .decap a => ∃ addr : W → C, a = bitsDecap n addr
    | _ => True

lemma bitsHash_program {s : Program M R C (Bits n) (Bits n × Bool × W)}
    (hs : StandardBits s) :
    ∀ a, Gate.hash a ∈ s → ValidAction (bitsZero n) (bitsXor n) a.act := by
  intro a ha
  obtain ⟨addr,he⟩ : ∃ addr : Bool × W → M, a = bitsHash n addr := hs _ ha
  rw [he]
  exact bitsHash_valid n addr

lemma bitsDecap_program {s : Program M R C (Bits n) (Bits n × Bool × W)}
    (hs : StandardBits s) :
    ∀ a, Gate.decap a ∈ s →
      ValidAction (bitsZero n) (bitsXor n) (fun k => a.act (some k)) := by
  intro a ha
  obtain ⟨addr,he⟩ : ∃ addr : W → C, a = bitsDecap n addr := hs _ ha
  rw [he]
  exact bitsDecap_valid n addr

theorem compile_bits_valid [Fintype M] [DecidableEq M] {l : ℕ}
    (m0 : M) (E : M → Bits l → C) (c0 : C)
    (s : Program M (Bits l) C (Bits n) (Bits n × Bool × W)) (hs : StandardBits s) :
    ∀ a, Passive.hash a ∈ compile (bitsZero l) (bitsXor l) m0 E c0 s →
      ValidAction (bitsZero n) (bitsXor n) a.act :=
  compile_valid _ _ _ _ _ _ _ _ (bitsHash_program hs) (bitsDecap_program hs)

end FO
