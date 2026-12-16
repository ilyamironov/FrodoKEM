import FO.Adaptive

/-!
# Main bit-string theorem, with intermediate measurements

The adversary's workspace has an n-bit key register, a validity bit,
an ℓ-bit randomness register and an arbitrary remaining finite register.
Reversible register rearrangements cost no queries. The time bound in
`FO.Prices` charges the cost of local operations.
-/
noncomputable section
namespace FO.Adaptive
variable {P S M C W : Type} {ℓ n : ℕ}

abbrev Registers (ℓ n : ℕ) (W : Type) := Bits n × Bool × Bits ℓ × W

def coinsProbe (ℓ n : ℕ) (addr : Bits n × Bool × W → M) :
    Probe M (Bits ℓ) (Registers ℓ n W) where
  addr z := addr (z.1,z.2.1,z.2.2.2)
  act y := (Equiv.refl (Bits n)).prodCongr ((Equiv.refl Bool).prodCongr
    (((bitsXor ℓ).act y).prodCongr (Equiv.refl W)))
  fixed _ _ := rfl

variable [Fintype W]

def standard : CGate M (Bits ℓ) C (Bits n) (Registers ℓ n W) → Prop
  | .hash a => ∃ f, a = bitsHash n f
  | .decap a => ∃ f, a = bitsDecap n f
  | .coins a => ∃ f, a = coinsProbe ℓ n f
  | .localOp _ _ => True

def Within (A : Attacker P M (Bits ℓ) C (Bits n) (Registers ℓ n W))
    (qG qH qD : ℕ) : Prop :=
  ∀ pub c k, let t := (A pub c k).code
             t.cost CGate.isG ≤ qG ∧ t.cost CGate.isH ≤ qH ∧
             t.cost CGate.isD ≤ qD ∧ t.All standard

theorem valid (t : Tree (CGate M (Bits ℓ) C (Bits n) (Registers ℓ n W))
    (Registers ℓ n W)) (h : t.All standard) :
    t.All (CGate.Valid (bitsZero n) (bitsXor n)) := by
  induction t with
  | stop => trivial
  | step a s ih =>
    rw [Tree.All] at h
    rw [Tree.All]
    refine ⟨?_, ih h.2⟩
    cases a with
    | hash a =>
      obtain ⟨f,rfl⟩ : ∃ f, a = bitsHash n f := h.1
      exact bitsHash_valid _ f
    | decap a =>
      obtain ⟨f,rfl⟩ : ∃ f, a = bitsDecap n f := h.1
      exact bitsDecap_valid _ f
    | _ => trivial
  | branch p a b ha hb =>
    rw [Tree.All] at h
    exact ⟨ha h.1, hb h.2⟩

variable [Fintype M] [DecidableEq M] [Nonempty M] [Fintype S] [Nonempty S]

/-- Explicit CCA from the common passive challenge in the ordinary QROM.
The three budgets are path bounds, including any adaptive choices of
the next query type. The spread hypothesis is mean peak probability ≤ s². -/
theorem bitstring_security (pk : S → P) (E : P → M → Bits ℓ → C) (D : S → C → Option M)
    {delta s : ℝ} (par : Parameters pk E D delta s)
    (A : Attacker P M (Bits ℓ) C (Bits n) (Registers ℓ n W))
    {qG qH qD : ℕ} (ha : Within A qG qH qD) :
    ∃ B : PassiveAdversary P M (Bits ℓ) C (Bits n) (Registers ℓ n W),
      budget B (2*qG) (qH+qD) ∧
      explicitAdv pk E D A ≤
        implicitAdv (bitsZero n) (bitsXor n) (bitsZero ℓ) (bitsXor ℓ) pk E B +
        16 * (qG:ℝ)^2 * delta + 2 * Real.sqrt 2 * (qD:ℝ) * s := by
  let m0 := Classical.choice ‹Nonempty M›
  have h : allowed (bitsZero n) (bitsXor n) A qG qH qD := by
    intro pub c k
    obtain ⟨hg,hh,hd,hv⟩ := ha pub c k
    exact ⟨hg,hh,hd,valid _ hv⟩
  exact ⟨compiler _ (bitsXor n) _ (bitsXor ℓ) m0 E A,
    compiler_budget _ _ _ _ _ _ _ h,
    security pk E D par _ _ _ _ _ _ h⟩

end FO.Adaptive
