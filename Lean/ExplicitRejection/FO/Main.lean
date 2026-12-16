import FO.Security
import FO.Complex
import FO.XorRun

/-!
# Complex adversaries, with only ordinary XOR calls on the passive side

The real coordinate added by the compiler is internal to the simulation.
The output is a circuit over real orthogonal operations, a subclass of
quantum circuits. Local operations do not have access to the random oracles.
-/
noncomputable section
open scoped Classical
namespace FO

variable {P S M R C K W I : Type}

structure QuantumAttack (M R C K W : Type) [Fintype W] where
  init : CVec W
  unit : cmass init = 1
  code : CProgram M R C K W
  guess : W → Bool

abbrev QuantumCCA (P M R C K W : Type) [Fintype W] :=
  P → C → K → QuantumAttack M R C K W

variable [Fintype W]

/-- Count actual oracle gates, with uniform bounds for every public input.
The two action laws hold for standard XOR answers, including a success tag. -/
def Admissible (k0 : K) (hx : CoinXor K k0) (A : QuantumCCA P M R C K W)
    (q h n : ℕ) : Prop :=
  ∀ pk c k, let s := (A pk c k).code
            s.countP CGate.isG ≤ q ∧ s.countP CGate.isH ≤ h ∧ s.countP CGate.isD ≤ n ∧
            (∀ a, CGate.hash a ∈ s → ValidAction k0 hx a.act) ∧
            (∀ a, CGate.decap a ∈ s → ValidAction k0 hx (fun y => a.act (some y)))

def quantumTrial (E : M → R → C) (D : C → Option M)
    (A : C → K → QuantumAttack M R C K W) (g : M → R) (m : M) (ρ : Coins M K) : ℝ :=
  let c := E m (g m)
  let a := A c (presented m ρ)
  cmass (ccut (fun w => a.guess w = ρ.2.1)
    (cexecute a.code (crawGate g ρ.1 (explicitAns E D c g ρ.1)) a.init))

def toReal (A : QuantumCCA P M R C K W) : CCA P M R C K (W × Bool) :=
  fun pk c k =>
    let a := A pk c k
    { init := realify a.init
      unit := by rw [realify_mass, a.unit]
      code := realProgram a.code
      guess := fun w => a.guess w.1 }

lemma toReal_cost {k0 : K} {hx : CoinXor K k0} {A : QuantumCCA P M R C K W}
    {q h n : ℕ} (ha : Admissible k0 hx A q h n) : bounded (toReal A) q h n := by
  intro pk c k
  obtain ⟨h₁,h₂,h₃,_⟩ := ha pk c k
  simp only [toReal, realProgram_countG, realProgram_countH, realProgram_countD]
  exact ⟨h₁,h₂,h₃⟩

lemma toReal_trial (E : M → R → C) (D : C → Option M) (A : QuantumCCA P M R C K W)
    (pub : P) (g : M → R) (m : M) (ρ : Coins M K) :
    explicitTrial E D (toReal A pub) g m ρ = quantumTrial E D (A pub) g m ρ :=
  realProgram_prob _ _ _ _ _ (fun w => (A pub (E m (g m)) (presented m ρ)).guess w = ρ.2.1)

structure XorAttack (M R K I : Type) [Fintype R] [Fintype K] [Fintype I] where
  init : Vec (K × R × I)
  unit : mass init = 1
  code : List (XorGate M R K I)
  guess : K × R × I → Bool

abbrev XorCPA (P M R C K I : Type) [Fintype R] [Fintype K] [Fintype I] :=
  P → C → K → XorAttack M R K I

variable [Fintype R] [Fintype K] [Fintype I]

def XorBounded (B : XorCPA P M R C K I) (q h : ℕ) : Prop :=
  ∀ pk c k, let s := (B pk c k).code
            s.countP XorGate.isG ≤ q ∧ s.countP XorGate.isH ≤ h

def xorTrial (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (E : M → R → C) (B : C → K → XorAttack M R K I)
    (g : M → R) (m : M) (ρ : Coins M K) : ℝ :=
  let b := B (E m (g m)) (presented m ρ)
  mass (cut (fun w => b.guess w = ρ.2.1)
    (execute b.code (xorGate k0 hx r0 gx g ρ.1) b.init))

variable [Fintype S] [Fintype M] [DecidableEq M]

def quantumExplicit (pk : S → P) (E : P → M → R → C) (D : S → C → Option M)
    (A : QuantumCCA P M R C K W) : ℝ :=
  advantage (fun i => quantumTrial (E (pk i)) (D i) (A (pk i)))

def xorImplicit (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (pk : S → P) (E : P → M → R → C) (B : XorCPA P M R C K I) : ℝ :=
  advantage (fun i => xorTrial k0 hx r0 gx (E (pk i)) (B (pk i)))

variable [Nonempty R] [Nonempty K]

/-- Only the public encryption algorithm and the attack are compiler inputs
besides register conventions and a dummy message for a missed hash lookup. -/
def simulator (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : P → M → R → C) (A : QuantumCCA P M R C K W) :
    XorCPA P M R C K (DB M R × W × Bool) := fun pub c k =>
  let a := toReal A pub c k
  { init := uniformScratch (inject0 r0 (blank a.init))
    unit := by rw [uniformScratch_mass, mass_inject, blank_mass, a.unit]
    code := xorCompile k0 hx r0 gx m0 (E pub) c a.code
    guess := fun z => a.guess z.2.2.2 }

theorem simulator_budget (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : P → M → R → C) (A : QuantumCCA P M R C K W)
    {q h n : ℕ} (ha : Admissible k0 hx A q h n) :
    XorBounded (simulator k0 hx r0 gx m0 E A) (2*q) (h+n) := by
  intro pub c k
  obtain ⟨hg,hh,hd⟩ := toReal_cost ha pub c k
  simp only [simulator, xorCompile_g, xorCompile_h]
  exact ⟨Nat.mul_le_mul_left 2 hg, Nat.add_le_add hh hd⟩

theorem simulator_trial (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : P → M → R → C) (A : QuantumCCA P M R C K W)
    {q h n : ℕ} (ha : Admissible k0 hx A q h n)
    (pub : P) (g : M → R) (m : M) (ρ : Coins M K) :
    xorTrial k0 hx r0 gx (E pub) (simulator k0 hx r0 gx m0 E A pub) g m ρ =
      passiveTrial (E pub) (reduce r0 gx m0 E (toReal A) pub) g m ρ := by
  let c := E pub m (g m)
  let k := presented m ρ
  let a := toReal A pub c k
  obtain ⟨_,_,_,hh,hd⟩ := ha pub c k
  have h₁ := realProgram_validH k0 hx (A pub c k).code hh
  have h₂ := realProgram_validD k0 hx (A pub c k).code hd
  have he := xorCompile_correct k0 hx r0 gx m0 (E pub) c a.code h₁ h₂ g ρ.1 (blank a.init)
  simp only [xorTrial, simulator, passiveTrial, reduce]
  rw [he, cut_uniform (fun z : Big M R (W × Bool) => a.guess z.2.2 = ρ.2.1),
      uniformScratch_mass, compile_correct]

variable [Nonempty S] [Nonempty M]

/-- The explicit advantage is bounded by that of this specific passive
adversary. The user's square-root spread parameter is s = 2^(-γ/2). -/
theorem main_bound (pk : S → P) (E : P → M → R → C) (D : S → C → Option M)
    {delta s : ℝ} (par : Parameters pk E D delta s)
    (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0) (m0 : M)
    (A : QuantumCCA P M R C K W) {q h n : ℕ} (ha : Admissible k0 hx A q h n) :
    quantumExplicit pk E D A ≤
      xorImplicit k0 hx r0 gx pk E (simulator k0 hx r0 gx m0 E A) +
        16 * (q:ℝ)^2 * delta + 2 * Real.sqrt 2 * (n:ℝ) * s := by
  have hz := security pk E D par r0 gx m0 (toReal A) (toReal_cost ha)
  unfold explicitCCA implicitCPA advantage at hz
  unfold quantumExplicit xorImplicit advantage
  simp_rw [fun pub g m => funext (simulator_trial k0 hx r0 gx m0 E A ha pub g m)]
  simp_rw [fun i g m => funext (toReal_trial (E (pk i)) (D i) A (pk i) g m)] at hz
  exact hz

/-- Full comparison with both external query counts, for complex-amplitude
chosen-ciphertext adversaries and a passive circuit with just XOR oracles. -/
theorem explicit_from_implicit (pk : S → P) (E : P → M → R → C) (D : S → C → Option M)
    {delta s : ℝ} (par : Parameters pk E D delta s)
    (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0) (m0 : M)
    (A : QuantumCCA P M R C K W) {q h n : ℕ} (ha : Admissible k0 hx A q h n) :
    ∃ B : XorCPA P M R C K (DB M R × W × Bool), XorBounded B (2*q) (h+n) ∧
      quantumExplicit pk E D A ≤ xorImplicit k0 hx r0 gx pk E B +
        16 * (q:ℝ)^2 * delta + 2 * Real.sqrt 2 * (n:ℝ) * s :=
  ⟨simulator k0 hx r0 gx m0 E A, simulator_budget k0 hx r0 gx m0 E A ha,
    main_bound pk E D par k0 hx r0 gx m0 A ha⟩

end FO
