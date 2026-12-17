import WireInit

/-! Average the actual parallel Figure 5 source over its private tape,
paired derivation oracle and final hash. The public keys, digest table,
fallback secrets and expansion are fixed throughout this comparison. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix
open Figure5MeasuredCCA (mean_switch)
open Frodo.KEM (Profile)
open Games
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 150000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
section
attribute [local instance 2000] Classical.typeDecidableEq
private theorem regroup' {T F V S X R M : Type}
    [Fintype T] [Nonempty T] [Fintype F] [Nonempty F] [Fintype V] [Nonempty V]
    [Fintype S] [Nonempty S] [Fintype X] [LinearOrder X]
    [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
    (e : V × V × S ≃ T) (a : T → F → (X → R) → ℝ) (g : T → F → (X → M) → ℝ) (loss : S → ℝ)
    (point : ∀ f v m s, |randomSeedMean (a (e (v,m,s)) f) - randomSeedMean (g (e (v,m,s)) f)| ≤ loss s) :
    |(mean (flat T) fun t => mean (flat F) fun f => mean (flat (X → R)) (a t f)) -
       (mean (flat (X → M)) fun k => mean (flat F) fun f => mean (flat V) fun v =>
         mean (flat V) fun m => mean (flat S) fun s => g (e (v,m,s)) f k)| ≤
      mean (flat S) loss := by
  refine regroup e a g loss ?_
  intro f v m s
  rw [ordinary,ordinary]
  exact point f v m s
end

variable {p : Profile} {u c n : ℕ} {W : Type} [Fintype W]
local notation "J" => GHS5.Slot u c
local notation "Fv" => GHS5.Slot u c → Field p
local notation "Sv" => GHS5.Slot u c → Salt p
local notation "Work" => Parallel.Work p W n
local notation "Program" => Parallel.Program p W n u
variable (pr : Ietf.Primitives) (cfg : Config p u c)
variable [NeZero u] [LinearOrder (Derive p)]
theorem figure5_mean (inj : Function.Injective (digest cfg))
    (b : Bool) (z : Seed p) (t : Program) (ψ : State Work) (unit : ‖ψ‖ = 1)
    (D Q d : ℕ) (fit : Parallel.Fits t D Q d)
    (ε : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1)
    (spr : ∀ i, GHS5.Spread (registered pr cfg) (digest cfg i) ε) :
    |actualMean pr cfg b t ψ - simMean pr cfg b z t ψ| ≤ priceMean pr cfg Q d ε := by
  let : ∀ (A : Type), DecidableEq A := Classical.typeDecidableEq
  refine regroup' (F:=F p) (X:=Derive p) (R:=Pair p) (M:=Field p) (tapeIso p u c)
    (fun tape f h => Parallel.batched pr {cfg with tape,f} b h t Hist.empty ψ)
    (fun tape f g => runSim pr {cfg with tape,f} g b z t ψ)
    (fun s => GHS5.failurePrice Q d (failure pr cfg) ε (GHS5.peak s) +
      GHS5.jointPrice ε Q d (GHS5.peak s)) ?_
  intro f v m s
  exact figure5_to_sim pr {cfg with tape := tapeIso p u c (v,m,s),f} inj b z t ψ unit
    D Q d fit ε lo hi spr

end
end Frodo.Security.SeedOnly.Wire
