import Selector.Frodo
import SecurityProofs.GHSFrodo.SeedSetup
import SecurityProofs.Quantum.GHS5.Rate

/-!
# The same failure event on raw cells, conditioned keys and seeded games

No probability comparison is needed when passing from a fixed seeded
PKE key to the empirical rate over the encryption tag. The event agrees
for every encryption seed, public matrix and message.
-/

open Frodo.Algebraic Frodo.Security Frodo.Security.GHSFrodo
open scoped Classical

noncomputable section
namespace GHS25.Selector.Shift.Frodo
open private dot_sum from Selector.Decode
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 3000
variable {D n : ℕ} {W I R : Type}

def encBlock (D B : ℕ) (m : Block (ZMod (2^B))) : Mat D 8 8 :=
  fun i j => encode D B (m i j)

def decBlock (D B : ℕ) (z : Mat D 8 8) : Block (ZMod (2^B)) :=
  fun i j => decode D B (z i j)

variable (sample : W → Residue D)

def keyTapes (v : Cell W n) : Batch (Residue D) n :=
  fun j => signedPair D n (sample ∘ (v.1 j).1, sample ∘ (v.1 j).2)

def encTapes (w : Cell W n) : Batch (Residue D) n :=
  fun i => Fin.addCases (sample ∘ (w.2 i).1) (sample ∘ (w.2 i).2.1)

def encLast (w : Cell W n) : Block (Residue D) :=
  fun i => sample ∘ (w.2 i).2.2

def failure (B : ℕ) (v w : Cell W n) : ℝ :=
  ind (∃ i j, decode D B (noise (keyTapes sample v j)
    (encTapes sample w i) (encLast sample w i j)) ≠ 0)

theorem binary (B : ℕ) (v w : Cell W n) :
    failure sample B v w = 0 ∨ failure sample B v w = 1 := by
  unfold failure ind
  split <;> simp

private theorem right_signed (s e : Fin n → Residue D) (j : Fin n) :
    -right (signedPair D n (s,e)) j = s j := by
  simp only [signedPair, Equiv.coe_fn_mk, right, Fin.addCases_right]
  exact neg_neg _

/-- The concrete fold-based decryption, rewritten into the signed tape form. -/
theorem raw_recover (B : ℕ) (A : Mat D n n) (v w : Cell W n) (m : Block (ZMod (2^B))) :
    let k := keyPair sample A v.1
    let ct := GHSFrodo.encrypt sample (encBlock D B) k.1 m w.2
    decBlock D B (ct.C - ct.B' * k.2) =
      recover (encode D B) (decode D B) A (keyTapes sample v) m
        (encTapes sample w) (encLast sample w) := by
  funext i j
  apply congrArg (decode D B)
  change PKE.dot (sample ∘ (w.2 i).1)
      (PKE.colFrom A (sample ∘ (v.1 j).1) (sample ∘ (v.1 j).2)) +
      sample ((w.2 i).2.2 j) + encode D B (m i j) -
      PKE.dot (fun k => PKE.dot (sample ∘ (w.2 i).1) (fun a => A a k) + sample ((w.2 i).2.1 k))
        (sample ∘ (v.1 j).1) = decryptCell _ _ _ _ _
  have hr : response (n:=n) A (keyTapes sample v j) =
      PKE.colFrom A (sample ∘ (v.1 j).1) (sample ∘ (v.1 j).2) :=
    signed_response (n:=n) A _ _
  have hs (k : Fin n) : -right (keyTapes sample v j) k = sample ((v.1 j).1 k) :=
    right_signed _ _ k
  simp only [decryptCell, hr, dot_sum]
  simp only [encTapes, encLast, left, right, Fin.addCases_left, Fin.addCases_right]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun s => ((∑ a, sample ((w.2 i).1 a) * A a k) + sample ((w.2 i).2.1 k)) * s) (hs k).symm

variable [Fintype I] [Nonempty I] [Fintype R] [Nonempty R]

omit [Fintype I] [Nonempty I] in
private theorem one_message {PK SK C M : Type} [Fintype M] [Nonempty M]
    (P : STU.Base PK SK C M R) (k : PK × SK) :
    ∃ m, GHS5.singleWorst P k = Seed.empirical
      (fun r => if P.dec k.2 (P.enc k.1 m r) = some m then 0 else 1) := by
  obtain ⟨m,_,e⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
    (AdaptivePCO.loss P (PMF.uniformOfFintype R) k)
  refine ⟨m, ?_⟩
  rw [GHS5.singleWorst, CorrectnessBudget.worstMessage, e, AdaptivePCO.loss,
    ← GHS.mean_failure (fun r => P.dec k.2 (P.enc k.1 m r) = some m)]
  rfl

/-- The worst over messages is the empirical failure probability on this
exact table. The decryption algebra works also when labels repeat. -/
theorem singleWorst_eq {B : ℕ} (hBD : B ≤ D)
    (T : Table W I R n) (A : Mat D n n) (v : Cell W n) :
    GHS5.singleWorst (shortScheme sample (encBlock D B) (decBlock D B) T)
      (keyPair sample A v.1) =
    Seed.empirical (fun r => failure sample B v (T (.inr r))) := by
  let P := shortScheme sample (encBlock D B) (decBlock D B) T
  let k := keyPair sample A v.1
  obtain ⟨m, e⟩ := one_message P k
  refine e.trans ?_
  apply congrArg (Seed.empirical (R := R))
  funext r
  have hreal : P.dec k.2 (P.enc k.1 m r) = some
      (recover (encode D B) (decode D B) A (keyTapes sample v) m
        (encTapes sample (T (.inr r))) (encLast sample (T (.inr r)))) :=
    congrArg some (raw_recover sample B A v (T (.inr r)) m)
  have hh := fails_iff (codec hBD) A (keyTapes sample v) m
    (encTapes sample (T (.inr r))) (encLast sample (T (.inr r)))
  unfold failure ind
  rw [← hh]
  split
  · rename_i ok
    rw [hreal, Option.some.injEq] at ok
    exact (ite_eq_right (not_not.mpr ok)).symm
  · rename_i bad
    rw [hreal, Option.some.injEq] at bad
    exact (ite_eq_left bad).symm

end GHS25.Selector.Shift.Frodo
