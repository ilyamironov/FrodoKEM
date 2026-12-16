import FO.Main
import FO.Bits

/-!
# Ordinary bit-string oracles

This instance of the comparison uses an ℓ-bit encryption coin string and
an n-bit key. It needs no algebraic assumptions on responses. The hash
and decapsulation probes are specified by their actual gate encodings.
-/
namespace FO

variable {P S M C W : Type} [Fintype W] {ℓ n : ℕ}

/-- The word, the explicit validity bit and the rest of the workspace.
A hash gate writes just the word. A decapsulation gate also writes the bit.
Local gates can freely change registers between calls. -/
abbrev BitWorkspace (n : ℕ) (W : Type) := Bits n × Bool × W

def StandardCProgram (s : CProgram M (Bits ℓ) C (Bits n) (BitWorkspace n W)) : Prop :=
  ∀ t ∈ s, match t with
    | .hash a => ∃ addr : Bool × W → M, a = bitsHash n addr
    | .decap a => ∃ addr : W → C, a = bitsDecap n addr
    | _ => True

def BitstringBounded (A : QuantumCCA P M (Bits ℓ) C (Bits n) (BitWorkspace n W))
    (qG qH qD : ℕ) : Prop :=
  ∀ pub c k, let s := (A pub c k).code
             s.countP CGate.isG ≤ qG ∧ s.countP CGate.isH ≤ qH ∧
             s.countP CGate.isD ≤ qD ∧ StandardCProgram s

lemma BitstringBounded.admissible
    {A : QuantumCCA P M (Bits ℓ) C (Bits n) (BitWorkspace n W)}
    {qG qH qD : ℕ} (ha : BitstringBounded A qG qH qD) :
    Admissible (bitsZero n) (bitsXor n) A qG qH qD := by
  intro pub c k
  obtain ⟨hg,hh,hd,hs⟩ := ha pub c k
  refine ⟨hg,hh,hd,?_,?_⟩
  · intro a h
    obtain ⟨addr,he⟩ : ∃ addr : Bool × W → M, a = bitsHash n addr := hs _ h
    rw [he]
    exact bitsHash_valid n addr
  · intro a h
    obtain ⟨addr,he⟩ : ∃ addr : W → C, a = bitsDecap n addr := hs _ h
    rw [he]
    exact bitsDecap_valid n addr

variable [Fintype S] [Nonempty S] [Fintype M] [DecidableEq M] [Nonempty M]

/-- The passive adversary makes at most 2 qG coin XOR calls and qH + qD key
XOR calls. The spread parameter s is the square root of the peak bound. -/
theorem bitstring_security (pk : S → P) (E : P → M → Bits ℓ → C) (D : S → C → Option M)
    {delta s : ℝ} (par : Parameters pk E D delta s)
    (A : QuantumCCA P M (Bits ℓ) C (Bits n) (BitWorkspace n W))
    {qG qH qD : ℕ} (ha : BitstringBounded A qG qH qD) :
    ∃ B : XorCPA P M (Bits ℓ) C (Bits n) (DB M (Bits ℓ) × BitWorkspace n W × Bool),
      XorBounded B (2 * qG) (qH + qD) ∧
      quantumExplicit pk E D A ≤
        xorImplicit (bitsZero n) (bitsXor n) (bitsZero ℓ) (bitsXor ℓ) pk E B +
        16 * (qG : ℝ)^2 * delta + 2 * Real.sqrt 2 * (qD : ℝ) * s :=
  explicit_from_implicit pk E D par (bitsZero n) (bitsXor n) (bitsZero ℓ) (bitsXor ℓ)
    (Classical.choice ‹Nonempty M›) A ha.admissible

end FO
