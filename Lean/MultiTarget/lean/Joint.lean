import QueryCount

/-! The conditional comparison on the repository's parallel source.
The seed oracle is still averaged exactly. All other coins are fixed here.
-/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open QuantumDecapInstrument.Sequence Figure5MeasuredMulti
open Frodo.KEM (Profile)
open Games
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u c n : ℕ} {W : Type} [Fintype W]
    [NeZero u] [LinearOrder (Derive p)] (pr : Ietf.Primitives) (cfg : Config p u c)

def listed (i : Fin u) := (digest cfg i,secKey cfg i)
def failure := GHS5.worst (registered pr cfg) (listed cfg)

def runSim (k : Derive p → Field p) (b : Bool) (z : Seed p)
    (t : Parallel.Program p W n u) (ψ : State (Parallel.Work p W n)) :=
  simulator (tabs cfg k) (digest cfg) (salts cfg) (messages cfg) (randomKeys cfg) b
    (registered pr cfg).enc z
    (emit cfg.g (Parallel.compile t) (Hist.empty : History p u c)) ψ

theorem branch (inj : Function.Injective (digest cfg)) (k : Derive p → Field p)
    (b : Bool) (z : Seed p) (t : Parallel.Program p W n u)
    (ψ : State (Parallel.Work p W n)) (unit : ‖ψ‖ = 1)
    (Q d : ℕ) (ok : Bounded (emit cfg.g (Parallel.compile t)
      (Hist.empty : History p u c)) Finset.univ Q Q d)
    (ε : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1)
    (spr : ∀ i, GHS5.Spread (registered pr cfg) (digest cfg i) ε) :
    |(randomSeedMean (X := Derive p) fun G =>
      Parallel.batched pr cfg b (SeedOnly.join G k) t Hist.empty ψ) -
        runSim pr cfg k b z t ψ| ≤
    GHS5.failurePrice Q d (failure pr cfg) ε (GHS5.peak (salts cfg)) +
      GHS5.jointPrice ε Q d (GHS5.peak (salts cfg)) := by
  have proof := decapsulation (tabs cfg k) (registered pr cfg) (salts cfg) (messages cfg)
    (randomKeys cfg) b (listed cfg) inj z _ ψ unit Q Q d ok _ ε (GHS5.worst_nonneg _ _)
    lo hi spr (GHS5.failureSet_le _ _ inj)
  have he (G : Derive p → Seed p) :
      SeedOnly.direct (tabs cfg k) (GHS5.pub (listed cfg)) (registered pr cfg)
        (GHS5.sec (listed cfg)) (salts cfg) (messages cfg) (randomKeys cfg) b
        (SeedOnly.join G (tabs cfg k).pre)
        (emit cfg.g (Parallel.compile t) (Hist.empty : History p u c)) [] ψ =
      Parallel.batched pr cfg b (SeedOnly.join G k) t Hist.empty ψ :=
    (same pr cfg inj k (SeedOnly.join G k) b (Parallel.compile t) Hist.empty []
      (by intro i ct; simp [Hist.empty]) ψ).trans
      (Parallel.compile_direct pr cfg b (SeedOnly.join G k) t Hist.empty ψ)
  simp only [he] at proof
  exact proof

open Figure5MixtureSecurity SHAKEMatrix

private theorem split_mean {X R K : Type} [LinearOrder X] [Fintype X]
    [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
    (f : (X → R × K) → ℝ) :
    mean (flat (X → R × K)) f =
      mean (flat (X → K)) (fun k => randomSeedMean (fun G => f (SeedOnly.join G k))) := by
  simp only [randomSeedMean,Rewind.Public.uniform_mean]
  exact split_average f

/-- Average the whole paired oracle. Public keys and shared expansion,
G₁, F, fallback secrets and the challenge tapes remain fixed. -/
theorem figure5_to_sim (inj : Function.Injective (digest cfg))
    (b : Bool) (z : Seed p) (t : Parallel.Program p W n u)
    (ψ : State (Parallel.Work p W n)) (unit : ‖ψ‖ = 1)
    (D Q d : ℕ) (fit : Parallel.Fits t D Q d)
    (ε : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1)
    (spr : ∀ i, GHS5.Spread (registered pr cfg) (digest cfg i) ε) :
    |(randomSeedMean (X := Derive p) (R := Pair p) fun h =>
       Parallel.batched pr cfg b h t Hist.empty ψ) -
      (randomSeedMean (X := Derive p) fun k => runSim pr cfg k b z t ψ)| ≤
    GHS5.failurePrice Q d (failure pr cfg) ε (GHS5.peak (salts cfg)) +
      GHS5.jointPrice ε Q d (GHS5.peak (salts cfg)) := by
  have point := fun k => branch pr cfg inj k b z t ψ unit Q d
    (parallel_bound cfg t D Q d fit) ε lo hi spr
  have aux {X R K : Type} [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R]
      [Fintype K] [Nonempty K] (a : (X → R × K) → ℝ) (s : (X → K) → ℝ) (v : ℝ)
      (h : ∀ k, |randomSeedMean (fun G => a (SeedOnly.join G k)) - s k| ≤ v) :
      |randomSeedMean a - randomSeedMean s| ≤ v := by
    unfold randomSeedMean
    rw [split_mean]
    apply (mean_abs_diff _ _ _).trans
    exact (mean_mono _ (g := fun _ => v) (fun k _ => h k)).trans_eq (const_mean _ v)
  exact aux (X := Derive p) (R := Seed p) (K := Field p)
    (fun h => Parallel.batched pr cfg b h t Hist.empty ψ)
    (fun k => runSim pr cfg k b z t ψ) _ point

end
end Frodo.Security.SeedOnly.Wire
