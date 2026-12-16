import SecurityProofs.Figure5.MatchingCCA
import SecurityProofs.Figure5.ResidualCPA

/-! Separate the public oracle tables and the fallback words from the
PKE key pairs in the reference experiment. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp Figure5Game Figure5MatchingWatch DeferredSampling
open UCCAAverage (expect mean_expect)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

abbrev Tape (u : ℕ) (b : Finset Bits) (D R SS K : Type) :=
  (b → D) × (b → R) × (b → SS) × (Fin u → K) × (b → K)

def defaultD (D : Type) [Nonempty D] : Bits → D :=
  fun _ => Classical.choice inferInstance

def defaultR (R K : Type) [Nonempty R] [Nonempty K] : Bits → R :=
  fun _ => (Classical.choice (inferInstance : Nonempty (R × K))).1

variable {u : ℕ} {b : Finset Bits} {PK SK C M S D R SS K : Type}

def digestAt [Nonempty D] (x : Tape u b D R SS K) : Bits → D :=
  extend b (defaultD D) x.1

def coinsAt [Nonempty R] [Nonempty K] (x : Tape u b D R SS K) : Bits → R :=
  extend b (defaultR R K) x.2.1

def finalAt [Nonempty SS] (x : Tape u b D R SS K) : Bits → SS :=
  extend b (defaultD SS) x.2.2.1

def keyAt [Nonempty R] [Nonempty K] (x : Tape u b D R SS K) : Bits → K :=
  extend b (fun _ => (Classical.choice (inferInstance : Nonempty (R × K))).2) x.2.2.2.2

open private Figure5Matching.reference Figure5Matching.rows Figure5Matching.avg
  Figure5Matching.trace from SecurityProofs.Figure5.MatchingCCA

private theorem avg_eq_expect {X : Type} [Fintype X] (p : ProbComp X) (f : X → ℝ) :
    Figure5Matching.avg p f = expect p f := by
  unfold Figure5Matching.avg expect
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  rw [(probOutput_eq_zero_iff' p x).mpr hx, ENNReal.toReal_zero, zero_mul]

open private Figure5DecapGuessROM.asTables Figure5DecapGuessROM.cover Figure5DecapGuessROM.join
  from SecurityProofs.Figure5.DecapGuessROM in
private theorem fixed_components [Nonempty D] [Nonempty R] [Nonempty K] [Nonempty SS]
    (x : Tape u b D R SS K) :
    let T := fixedRows (K:=K) b x.1 x.2.1 x.2.2.1
    T.G₁ = digestAt x ∧ (fun y => (T.G₂ y).1) = coinsAt x ∧ T.F = finalAt x ∧
      extend b (fun y => (T.G₂ y).2) x.2.2.2.2 = keyAt x := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext y <;> by_cases h : y ∈ b <;>
    simp [digestAt, coinsAt, finalAt, keyAt, defaultD, defaultR, extend, fixedRows,
      Figure5DecapGuessROM.assemble, Figure5DecapGuessROM.asTables, ROMExt.complete,
      Figure5DecapGuessROM.cover, Figure5DecapGuessROM.join, h] <;> rfl

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M]
  [Fintype SS] [Nonempty SS] [Nonempty D] [Nonempty R] [Nonempty K]

def build (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) {b : Finset Bits}
    (x : Tape u b D R SS K) (ps : Fin u → PK × SK) : Tree C S K :=
  compile P w (digestAt x) (coinsAt x) (finalAt x)
    (fun i => ((ps i).1, (ps i).2, (ps i).1, x.2.2.2.1 i, digestAt x (w.pk (ps i).1)))
    (A fun i => (ps i).1) (Hist.empty : Hist u cap (C × S))

variable [Fintype PK] [Fintype SK] [Fintype S] [Nonempty S]
  [Fintype D] [Fintype R] [Fintype K] [SelectableType SS]

/-- A single uniform tape fixes the three oracle replies and each user's
fallback word. Base key pairs are sampled by the ordinary CPA challenger. -/
theorem reference_eq (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) (test : (Bits → K) → Tree C S K → ℝ) :
    let b := Figure5Matching.rows P w u cap A
    Figure5Matching.reference P w u cap A test =
      mean (fun x : Tape u b D R SS K => expect (STEventTrace.keys P.keygen u) fun ps =>
        test (keyAt x) (build P w u cap A x ps)) := by
  intro b
  unfold Figure5Matching.reference
  dsimp only
  simp only [mean_prod]
  apply congrArg mean
  funext d
  apply congrArg mean
  funext r
  apply congrArg mean
  funext f
  rw [avg_eq_expect, Figure5ResidualCPA.split_keys]
  apply congrArg mean
  funext fb
  rw [mean_expect]
  apply congrArg (expect _)
  funext ps
  apply congrArg mean
  funext k
  obtain ⟨hd, hr, hf, hk⟩ := fixed_components (u:=u) (b:=b) (D:=D) (R:=R) (SS:=SS) (K:=K)
    (d,r,f,fb,k)
  dsimp only at hd hr hf hk
  unfold Figure5Matching.trace build
  rw [hk, hd, hr, hf]

end
end Frodo.Security.Figure5Matching
