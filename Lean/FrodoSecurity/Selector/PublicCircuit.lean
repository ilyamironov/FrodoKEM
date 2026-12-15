import Selector.PublicLaw

/-! # Public selection from a factorization of the actual circuit -/

namespace GHS25.Selector.SeedPrefix
open Shift
open Shift.Law (uniform)
open scoped Classical
noncomputable section

variable {Ω U I R V H : Type} [Fintype Ω] [Fintype U] [Fintype I]
    [Fintype R] [Fintype V] [Fintype H] [Nonempty V]
    {qXOF : ℕ} {B δ₁ : ℝ} {M : Model Ω U I R V H qXOF B δ₁}
    {X P Y : Type} [Fintype X] [Fintype P] [Nonempty P] {N : ℕ}
    [DecidableEq U] {E : Experiment U (Fin 8) P (Fin N → X) Y}
    {p : Tapes U X N → U → ℝ}

/-- A structural version of the public-law hypothesis. The same circuit is
run on the public key in both experiments. The auxiliary randomness of
the reference execution splits into the independent public matrices and
any remaining public simulator tapes. -/
structure PublicCircuit (Z : Type) [Fintype Z] (M : Model Ω U I R V H qXOF B δ₁)
    (E : Experiment U (Fin 8) P (Fin N → X) Y) (p : Tapes U X N → U → ℝ) where
  keyRow : V → Fin 8 → Fin N → X
  rows : ∀ row, (uniform V).avg (fun v => if keyRow v = row then 1 else 0) =
    ∏ c, E.χ.mass (row c)
  rates : ∀ v i, M.p (v i) = p (tapes keyRow v) i
  aux : Law Z
  draw : (U → P) → Z → Ω
  split : ∀ f, M.μ.avg f = ((uniform P).iid U).avg (fun A => aux.avg (fun z => f (draw A z)))
  circuit : (U → P) → (U × Fin 8 → Y) → Z → Budget.Table I R V → Multiplex.Unitary H
  init : (U → P) → (U × Fin 8 → Y) → Z → H
  output : (U → P) → (U × Fin 8 → Y) → Z → H → Option U
  kernel : ∀ A D i, E.choose A D i = (uniform (I → V)).avg (fun T =>
    aux.avg (fun z => ((uniform V).iid R).avg (fun B =>
      Budget.outcome (circuit A D z) (init A D z) (output A D z) B T i)))
  sameCircuit : ∀ A z v, M.circuit (draw A z) v = circuit A (E.columns A (tapes keyRow v)) z
  sameInit : ∀ A z v, M.init (draw A z) v = init A (E.columns A (tapes keyRow v)) z
  sameOutput : ∀ A z v, M.output (draw A z) v = output A (E.columns A (tapes keyRow v)) z

/-- Equality of the actual gates, initial basis state and output map
suffices for the public conditional law. No averaged score is assumed. -/
def PublicCircuit.toPublic {Z : Type} [Fintype Z] (h : PublicCircuit Z M E p) :
    Public M E p where
  keyRow := h.keyRow
  rows := h.rows
  rates := h.rates
  publicLaw v i := by
    simp only [mass, h.split, choose, h.sameCircuit, h.sameInit, h.sameOutput, h.kernel]
    rw [Law.avg_comm]

end
end GHS25.Selector.SeedPrefix
