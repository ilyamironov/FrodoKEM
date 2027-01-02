import LowHeightWord
import MarkProfileSize

/-! Arithmetic paths have at most eleven additions in a dot product.
The largest remaining depth contribution is the serial disjunction of
the 8*n coordinate mismatches in the first ciphertext component. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (Rank anyOf both eqBit)
variable {I A : Type} {s : ℕ} {p : Profile}

theorem any_le [Fintype A] [Rank A] {f : A → Expr I}
    (hf : ∀ i, height (f i) ≤ s) : height (anyOf f) ≤ s + Fintype.card A := by
  simpa only [anyOf, Rank.length_ordered] using disj_le hf (Rank.ordered A)

theorem every_le [Fintype A] [Rank A] {f : A → Expr I}
    (hf : ∀ i, height (f i) ≤ s) : height (every f) ≤ s+1 + Fintype.card A + 1 := by
  unfold every eqBit
  refine lut_le (any_le ?_) (Nat.zero_le _) (Nat.zero_le _)
  intro i
  exact lut_le (hf i) (Nat.zero_le _) (Nat.zero_le _)

private theorem noise_le (m : Fin (2*(8*p.n)+64)) : Depth (noise (p:=p) m) 16 := by
  have raw : Depth (fun k : Fin 16 => Expr.var (Pin.noise (p:=p) m k)) 0 :=
    fun _ => le_rfl
  exact raw.lookup (sample p)

private theorem message_le (p : Profile) (i j : Fin 8) :
    Depth (message (p:=p) i j) 16 := by
  have raw : Depth (fun k : Fin p.b => Expr.var (Pin.chunk (p:=p) i j k)) 0 :=
    fun _ => le_rfl
  exact (raw.lookup (fun z => (Ietf.ec p (BitVec.ofFin z)).toFin)).mono
    (by unfold Profile.b; cases p.level <;> decide)

private theorem dim_le (p : Profile) : p.n ≤ 1344 := by
  unfold Profile.n
  cases p.level <;> decide

private theorem bits_le (p : Profile) : p.d ≤ 16 := by
  unfold Profile.d
  cases p.level <;> decide

private theorem product_le (i : Fin 8) {b : Fin p.n → Word.Bus (Pin p) p.d}
    (hb : ∀ k, Depth (b k) 16) : Depth (Word.dot (randomRow i) b) 449 := by
  have ha (k : Fin p.n) : Depth (randomRow (p:=p) i k) 16 :=
    noise_le (p:=p) (index (p:=p) i k false)
  refine (dot_le ha hb 11 ((dim_le p).trans (by decide))).mono ?_
  have hd := bits_le p
  have := Nat.mul_le_mul hd hd
  omega

private theorem left_le (p : Profile) (i : Fin 8) (j : Fin p.n) :
    Depth (left (p:=p) i j) 465 := by
  have h : ∀ t, Depth (matRow (p:=p) j t) 16 := fun _ _ => Nat.zero_le _
  have hn := noise_le (p:=p) (index (p:=p) i j true)
  exact ((product_le i h).add (hn.mono (by decide))).mono
    (Nat.add_le_add_left (bits_le p) 449)

private theorem right_le (p : Profile) (i j : Fin 8) :
    Depth (right (p:=p) i j) 481 := by
  have h : ∀ t, Depth (keyRow (p:=p) j t) 16 := fun _ _ => Nat.zero_le _
  have hn := noise_le (p:=p) (tailIndex p i j)
  have partialSum := ((product_le i h).add (hn.mono (by decide))).mono
    (Nat.add_le_add_left (bits_le p) 449)
  exact (partialSum.add ((message_le p i j).mono (by decide))).mono
    (Nat.add_le_add_left (bits_le p) 465)

theorem leftMatch_le (p : Profile) : height (leftMatch p) ≤ 11237 := by
  have h := every_le (s:=465+1+p.d+1)
    (f:=fun z : Fin 8 × Fin p.n => Word.eq (lhs (p:=p) z.1 z.2) (left z.1 z.2))
    (fun z => eq_le (fun _ => Nat.zero_le _) (left_le p z.1 z.2))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact h.trans (by have := bits_le p; have := dim_le p; omega)

theorem rightMatch_le (p : Profile) : height (rightMatch p) ≤ 565 := by
  have h := every_le (s:=481+1+p.d+1)
    (f:=fun z : Fin 8 × Fin 8 => Word.eq (rhs (p:=p) z.1 z.2) (right z.1 z.2))
    (fun z => eq_le (fun _ => Nat.zero_le _) (right_le p z.1 z.2))
  rw [Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (by have := bits_le p; omega)

theorem ciphertext_bound (p : Profile) : height (test p).ciphertext ≤ 11238 :=
  lut_le (leftMatch_le p) ((rightMatch_le p).trans (by decide)) (Nat.zero_le _)

theorem profile_depth (p : Profile) :
    height (test p).ask ≤ 1542 ∧ height (test p).matchesRow ≤ 513 ∧
    height (test p).ciphertext ≤ 11238 := by
  obtain ⟨ha, hm, _⟩ := profile_size p
  refine ⟨(height_le_size _).trans (ha.trans ?_), (height_le_size _).trans (hm.trans ?_),
    ciphertext_bound p⟩
  · rcases p with ⟨l,v,g⟩
    cases l <;> cases v <;> cases g <;> decide
  · rcases p with ⟨l,v,g⟩
    cases l <;> cases v <;> cases g <;> decide

theorem test_bound (p : Profile) :
    height (test p).ask ≤ 50000 ∧ height (test p).matchesRow ≤ 50000 ∧
    height (test p).ciphertext ≤ 50000 := by
  obtain ⟨ha, hm, hc⟩ := profile_depth p
  exact ⟨ha.trans (by decide), hm.trans (by decide), hc.trans (by decide)⟩

end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
