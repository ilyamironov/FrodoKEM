import FO.Time
import FO.MachineProof
import FO.Bridge

/-!
# A passive simulator with an explicit polynomial resource bound

The compiler accepts public data, a source controller and a fixed public
dummy message. The machine has a finite tape, a second work tape, response
registers, and a cache. The local temporary histories used by the reversible
circuits are restored. No full random table is a register of this machine.
-/
noncomputable section
open scoped Classical
namespace FO.Poly
open FO.Adaptive
variable {P S M C W : Type} {ℓ n q : ℕ} [Fintype W]

/-- The pulses and the measurements actually run by the simulator. -/
def compileCode (s : Tree (CGate M (Bits ℓ) C (Bits n) W) W) :=
  ((realTree s).bindGates emit).bindGates expand

theorem query_counts (s : Tree (CGate M (Bits ℓ) C (Bits n) W) W) :
    (compileCode s).cost Pulse.isG = 2 * s.cost CGate.isG ∧
    (compileCode s).cost Pulse.isH ≤ s.cost CGate.isH + s.cost CGate.isD := by
  induction s with
  | stop => exact ⟨rfl, le_rfl⟩
  | step t s ih =>
    unfold compileCode at *
    rw [realTree, Tree.cost, Tree.cost, Tree.cost]
    cases t <;> simp only [realGate, Tree.bindGates, emit, expand, List.foldr_cons,
      List.foldr_nil, Tree.cost, Pulse.isG, Pulse.isH, CGate.isG, CGate.isH, CGate.isD,
      Bool.false_eq_true, ↓reduceIte] <;> omega
  | branch p a b ha hb =>
    simp only [compileCode, realTree, Tree.bindGates, Tree.cost] at *
    omega

variable [Fintype M] [LinearOrder M] [DecidableEq C]

def emptyBank (M : Type) (ℓ q : ℕ) : Bank M (Bits ℓ) q :=
  (zeroBox M (Bits ℓ) q, zeroBox M (Bits ℓ) q)

def start (M : Type) [LinearOrder M] (ℓ n q : ℕ) (v : CVec W) :
    Vec (Label M (W × Bool) ℓ n q) :=
  fresh (clean M ℓ) (Prepare.run (Prepare.prepare n)
    (inject0 (bitsZero n) (inject0 (bitsZero ℓ) (fresh (emptyBank M ℓ q) (realify v)))))

omit [Fintype W] in
lemma start_eq (ℓ n q : ℕ) (v : CVec W) :
    start M ℓ n q v = fresh (clean M ℓ)
      (uniformScratch (inject0 (bitsZero ℓ) (embed q (blank (realify v))))) := by
  rw [start, Prepare.prepare_correct, embed_blank]
  refine congrArg (fresh _) (congrArg uniformScratch (congrArg (inject0 _) ?_))
  funext z
  by_cases h : z.1 = (zeroBox M (Bits ℓ) q,zeroBox M (Bits ℓ) q) <;> simp [fresh,emptyBank,h]

theorem start_mass (ℓ n q : ℕ) (v : CVec W) : mass (start M ℓ n q v) = cmass v := by
  rw [start, fresh_mass, Prepare.prepare_correct, uniformScratch_mass,
    mass_inject, fresh_mass, realify_mass]

/-- The target's input vector and final test are supplied by the source.
Zero allocation and the n one-qubit Hadamards are part of evaluation. -/
structure Device (M C W : Type) [Fintype W] (ℓ n : ℕ) where
  input : CVec W
  unit : cmass input = 1
  program : Tree (Pulse M C (W × Bool) ℓ n) (W × Bool)
  guess : W → Bool

def build (a : Source M (Bits ℓ) C (Bits n) W) : Device M C W ℓ n :=
  ⟨a.init,a.unit,compileCode a.code,a.guess⟩

/-- Includes one source preparation and one final test. -/
def runtime (q : ℕ) (b : Device M C W ℓ n) : ℕ :=
  2 + (Prepare.prepare n).length + duration (gates q) b.program

def passiveTrial (q : ℕ) (m0 : M) (E : M → Bits ℓ → C)
    (B : C → Bits n → Device M C W ℓ n)
    (g : M → Bits ℓ) (m : M) (ρ : Coins M (Bits n)) : ℝ :=
  let c := E m (g m)
  let b := B c (presented m ρ)
  b.program.eval (hardware q m0 E c g ρ.1) (fun z => z.2.2.2.2)
    (fun w => b.guess w.1 = ρ.2.1) (start M ℓ n q b.input)

/-- Pointwise equality, before taking any averages over the challenge. -/
theorem trial_eq (m0 : M) (E : M → Bits ℓ → C)
    (A : Attacker P M (Bits ℓ) C (Bits n) W) {qG qH qD : ℕ}
    (ha : allowed _ (bitsXor n) A qG qH qD) (pub : P)
    (g : M → Bits ℓ) (m : M) (ρ : Coins M (Bits n)) :
    passiveTrial (qG+2) m0 E (fun c k => build (A pub c k)) g m ρ =
      fastTrial E (A pub) g m ρ := by
  let c := E m (g m)
  let a := A pub c (presented m ρ)
  let win := fun z : W × Bool => a.guess z.1 = ρ.2.1
  obtain ⟨hg,_,_,hv⟩ := ha pub c (presented m ρ)
  have hs : (realTree a.code).cost Gate.isG ≤ qG := (realTree_costG _).trans_le hg
  have hl := realTree_valid _ (bitsXor n) a.code hv
  simp only [passiveTrial, build, compileCode, hardware_eq, start_eq]
  rw [machine_eval, bankTree_correct _ _ _ _ _ _ _ _ _ hl]
  exact bank_eval E c g ρ.1 (realTree a.code) win _ (sparse_blank (realify a.init)) (by omega)

variable [Fintype S]

def passiveAdv (q : ℕ) (m0 : M) (pk : S → P) (E : P → M → Bits ℓ → C)
    (B : P → C → Bits n → Device M C W ℓ n) : ℝ :=
  advantage (fun i => passiveTrial q m0 (E (pk i)) (B (pk i)))

def resources (B : P → C → Bits n → Device M C W ℓ n) (q qG qH time : ℕ) : Prop :=
  ∀ pub c k, let b := B pub c k
             b.program.cost Pulse.isG ≤ qG ∧ b.program.cost Pulse.isH ≤ qH ∧
             runtime q b ≤ time

variable [Nonempty M] [Nonempty S]

/-- Single challenge. Same device for the game, the XOR counts and the
polynomial worst-case execution bound. Each unit is a reversible word
primitive, a bounded source or interface block, or a bounded-arity gate. -/
theorem polynomial_security (pk : S → P) (E : P → M → Bits ℓ → C) (D : S → C → Option M)
    {delta s : ℝ} (par : Parameters pk E D delta s) (m0 : M)
    (A : Attacker P M (Bits ℓ) C (Bits n) (Registers ℓ n W))
    {qG qH qD T : ℕ} (ha : Within A qG qH qD)
    (ht : ∀ pub c k, depth (A pub c k).code ≤ T) :
    let B := fun pub c k => build (A pub c k)
    resources B (qG+2) (2*qG) (qH+qD) (timeBound ℓ n qG qD T) ∧
    explicitAdv pk E D A ≤ passiveAdv (qG+2) m0 pk E B +
      16 * (qG:ℝ)^2 * delta + 2 * Real.sqrt 2 * (qD:ℝ) * s := by
  have h : allowed _ (bitsXor n) A qG qH qD := by
    intro pub c k
    obtain ⟨hg,hh,hd,hv⟩ := ha pub c k
    exact ⟨hg,hh,hd,Adaptive.valid _ hv⟩
  constructor
  · intro pub c k
    obtain ⟨hg,hh,hd,_⟩ := ha pub c k
    obtain ⟨eg,eh⟩ := query_counts (A pub c k).code
    exact ⟨eg.trans_le (Nat.mul_le_mul_left _ hg),eh.trans (Nat.add_le_add hh hd),
      execution_time _ hg hd (ht pub c k)⟩
  · have e : (fun i => passiveTrial (qG+2) m0 (E (pk i)) (fun c k => build (A (pk i) c k))) =
        (fun i => fastTrial (E (pk i)) (A (pk i))) := by
      funext i g m ρ
      exact trial_eq m0 _ A h _ g m ρ
    unfold passiveAdv
    rw [e]
    exact fast_security pk E D par _ (bitsXor n) A h

end FO.Poly
