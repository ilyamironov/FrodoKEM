import Joint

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

/-- The mean is insensitive to the enumeration used by a function type. -/
theorem flat_eq_enum {I : Type} [Nonempty I] (e₁ e₂ : Fintype I) (f : I → ℝ) :
    @mean I e₁ (@flat I e₁ _ ) f = @mean I e₂ (@flat I e₂ _) f := by
  cases Subsingleton.elim e₁ e₂
  rfl

private theorem triple {A B C T : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype T] [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty T]
    (e : A × B × C ≃ T) (f : T → ℝ) :
    mean (flat T) f =
      mean (flat A) (fun a => mean (flat B) (fun b => mean (flat C) (fun c => f (e (a,b,c))))) := by
  simp only [Rewind.Public.uniform_mean]
  rw [←Equiv.sum_comp e f, ←Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,
      Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,←Finset.sum_div,div_div,Nat.cast_mul]
  congr 1
  ring

private theorem rotate {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] (a : PMF A) (b : PMF B) (c : PMF C) (d : PMF D) (e : PMF E)
    (g : A → B → C → D → E → ℝ) :
    (mean a fun i => mean b fun j => mean c fun l => mean d fun m => mean e (g i j l m)) =
    (mean e fun k => mean a fun i => mean b fun j => mean c fun l => mean d fun m => g i j l m k) := by
  rw [mean_switch e a]
  apply congrArg (mean a)
  funext i
  rw [mean_switch e b]
  apply congrArg (mean b)
  funext j
  rw [mean_switch e c]
  apply congrArg (mean c)
  funext l
  exact mean_switch d e (g i j l)

private theorem push {I : Type} [Fintype I] (μ : PMF I) {f g : I → ℝ} (b : ℝ)
    (h : ∀ i, |f i - g i| ≤ b) : |mean μ f - mean μ g| ≤ b :=
  (mean_abs_diff μ f g).trans ((mean_mono μ (fun i _ => h i)).trans_eq (const_mean μ b))


theorem regroup {T F V S G H : Type}
    [Fintype T] [Nonempty T] [Fintype F] [Nonempty F] [Fintype V] [Nonempty V]
    [Fintype S] [Nonempty S] [Fintype G] [Nonempty G] [Fintype H] [Nonempty H]
    (e : V × V × S ≃ T) (a : T → F → H → ℝ) (g : T → F → G → ℝ) (loss : S → ℝ)
    (point : ∀ f v m s, |mean (flat H) (a (e (v,m,s)) f) - mean (flat G) (g (e (v,m,s)) f)| ≤ loss s) :
    |(mean (flat T) fun t => mean (flat F) fun f => mean (flat H) (a t f)) -
       (mean (flat G) fun k => mean (flat F) fun f => mean (flat V) fun v =>
         mean (flat V) fun m => mean (flat S) fun s => g (e (v,m,s)) f k)| ≤
      mean (flat S) loss := by
  rw [mean_switch _ (flat F)]
  rw [←rotate (flat F) (flat V) (flat V) (flat S) (flat G)]
  apply push
  intro f
  rw [triple e]
  apply push
  intro v
  apply push
  intro m
  apply (mean_abs_diff _ _ _).trans
  apply mean_mono
  exact fun s _ => point f v m s

variable {p : Profile} {u c n : ℕ} {W : Type} [Fintype W]
local notation "J" => GHS5.Slot u c
local notation "Fv" => GHS5.Slot u c → Field p
local notation "Sv" => GHS5.Slot u c → Salt p
local notation "Work" => Parallel.Work p W n
local notation "Program" => Parallel.Program p W n u

def tapeIso (p : Profile) (u c : ℕ) :
    ((GHS5.Slot u c → Field p) × (GHS5.Slot u c → Field p) × (GHS5.Slot u c → Salt p)) ≃
      Tape p u c where
  toFun := fun ⟨v,m,s⟩ i j => (m (i,j), s (i,j), v (i,j))
  invFun := fun t => (fun j => (t j.1 j.2).2.2,fun j => (t j.1 j.2).1,fun j => (t j.1 j.2).2.1)
  left_inv _ := rfl
  right_inv _ := rfl

attribute [local instance 2000] Classical.typeDecidableEq

variable (pr : Ietf.Primitives) (cfg : Config p u c)

/-- Refresh only the tape and final hash of the fixed configuration. -/
def actualMean (b : Bool) (t : Program) (ψ : State Work) : ℝ :=
  mean (flat (Tape p u c)) fun tape => mean (flat (F p)) fun f => mean (flat (G₂ p)) fun h =>
    Parallel.batched pr {cfg with tape, f} b h t Hist.empty ψ

variable [NeZero u] [LinearOrder (Derive p)]

def simMean (b : Bool) (z : Seed p) (t : Program) (ψ : State Work) : ℝ :=
  mean (flat (Derive p → Field p)) fun g => mean (flat (F p)) fun f =>
    mean (flat Fv) fun v => mean (flat Fv) fun m => mean (flat Sv) fun s =>
      runSim pr {cfg with tape := tapeIso p u c (v,m,s),f} g b z t ψ

def priceMean (Q d : ℕ) (ε : ℝ) : ℝ :=
  mean (flat Sv) fun s =>
    GHS5.failurePrice Q d (failure pr cfg) ε (GHS5.peak s) +
      GHS5.jointPrice ε Q d (GHS5.peak s)

theorem ordinary {X R : Type} [Fintype X] [LinearOrder X] [Fintype R] [Nonempty R]
    (f : (X → R) → ℝ) : mean (flat (X → R)) f = randomSeedMean f := by
  unfold randomSeedMean
  exact flat_eq_enum _ _ f

end
end Frodo.Security.SeedOnly.Wire
