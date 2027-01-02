import WidePort
import PackedShadowRun

namespace Frodo.Security.SeedOnly.UniformGate.WidePort
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Figure5LimitedEncoding QuantumLimitedBitCost
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8600
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Simulation PrivateCoins Assembly Physical.Suffix MatrixOracle
variable {p : Profile} {w k u c q : ℕ}

/-! Both address and reply lanes are at their ordinary binary offsets.
The extra width is arbitrary. The physical header and every other
work wire are spectators, including the digest bank and history. -/
abbrev size (p : Profile) (w k : ℕ) := (keyBits p+rowBits p+(bits p+p.secBytes*8)) + w + k

def hashPins (p : Profile) (w k : ℕ) : Bus p (size p w k) where
  addr := ⟨fun i => Fin.castAdd k (Fin.castAdd w
    (Fin.natAdd (keyBits p+rowBits p) (Fin.castAdd (p.secBytes*8) i))),
    by intro i j e; simpa using e⟩
  reply := ⟨fun i => Fin.castAdd k (Fin.castAdd w
    (Fin.natAdd (keyBits p+rowBits p) (Fin.natAdd (bits p) i))),
    by intro i j e; simpa using e⟩
  apart := by
    intro i j eq
    change Fin.castAdd k (Fin.castAdd w (Fin.natAdd (keyBits p+rowBits p)
      (Fin.castAdd (p.secBytes*8) i))) = Fin.castAdd k (Fin.castAdd w
      (Fin.natAdd (keyBits p+rowBits p) (Fin.natAdd (bits p) j))) at eq
    exact ne i j (by simpa using eq)

def encode (r : Register p k) (x : Register p w) : Register p (size p w k) :=
  (r.1,concat (concat (concat (concat (publicAddr p x.1.1.1,x.1.1.2),
    concat (privateAddr p x.1.2.1,x.1.2.2)),x.2),r.2))

def hashOut (h : Tape p) (x : Register p w) : Register p w :=
  ((x.1.1,x.1.2.1,QROM.wordXor x.1.2.2 (privateCode p (h x.1.2.1))),x.2)

variable (r : Register p k) (x : Register p w)

theorem hash_address (i : Fin (bits p)) :
    (encode r x).2 ((hashPins p w k).addr i) = privateAddr p x.1.2.1 i := by
  change concat (binary p w x,r.2) (Fin.castAdd _ (Shadow.address p w i)) = _
  rw [low,Shadow.address_ok]

theorem hash_reply (i : Fin (p.secBytes*8)) :
    (encode r x).2 ((hashPins p w k).reply i) = x.1.2.2 i := by
  change concat (concat (concat (concat (publicAddr p x.1.1.1,x.1.1.2),
    concat (privateAddr p x.1.2.1,x.1.2.2)),x.2),r.2)
      (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd _ (Fin.natAdd _ i)))) = _
  rw [low,low,high,high]

theorem hash_away (h : Tape p) (j : Fin (size p w k))
    (off : ∀ i, (hashPins p w k).reply i ≠ j) :
    (encode r (hashOut h x)).2 j = (encode r x).2 j := by
  refine Fin.addCases ?_ ?_ j off
  · intro l
    refine Fin.addCases ?_ ?_ l
    · intro m
      refine Fin.addCases (m:=keyBits p+rowBits p) (n:=bits p+p.secBytes*8) ?_ ?_ m
      · intro i _; simp [encode,hashOut,low,high]
      · intro a
        refine Fin.addCases ?_ ?_ a
        · intro i _; simp [encode,hashOut,low,high]
        · intro i away; exact (away i rfl).elim
    · intro i _; simp [encode,hashOut,low,high]
  · intro i _; simp [encode,high]

theorem private_action (coins : Coins p q) (ψ : State (Register p (size p w k))) :
    privateGate (hashPins p w k) coins ψ (encode r x) =
      ψ (encode r (hashOut (eval coins) x)) := by
  let bus := hashPins p w k
  have eq : bus.update (answer coins) (encode r x).2 =
      (encode r (hashOut (eval coins) x)).2 := by
    apply bus.update_eq _ _ _ _ (hash_away r x (eval coins))
    rw [show (encode r x).2 ∘ bus.addr = privateAddr p x.1.2.1 from funext (hash_address r x),
      answer_ok]
    intro i
    rw [hash_reply,hash_reply]; rfl
  exact congrArg (fun z => ψ (r.1,z)) eq

theorem private_along (coins : Coins p q) (T : Table p)
    (s : State (Register p w)) (t : State (Register p (size p w k)))
    (agree : ∀ y, t (encode r y) = s y) :
    privateGate (hashPins p w k) coins t (encode r x) =
      gate (eval coins) T (block [.privateHash]) s x := by
  rw [private_action,agree]
  rfl

theorem shadow_private (z : Packet p u c) (coins : Coins p q) (T : Table p)
    (s : State (Register p w)) (t : State (Register p (Shadow.width z w+1)))
    (agree : ∀ y, t (Shadow.before z y) = s y) :
    privateGate (hashPins p w (Shadow.fields p u + (Shadow.tmp z w + 1)))
        coins t (Shadow.before z x) =
      gate (eval coins) T (block [.privateHash]) s x :=
  private_along (initial p (Shadow.fields p u + (Shadow.tmp z w + 1))) x coins T s t agree

end
end Frodo.Security.SeedOnly.UniformGate.WidePort
