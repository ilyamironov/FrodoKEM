import Selector.ClassicalReal

/-!
# A public selector implemented by adaptive classical table calls

The procedure takes public keys and independent coins. The only way to
use the tagged table is through the lookup nodes of the resulting tree.
The procedure can be compared to the public simulation pointwise, before
averaging public matrices or conditioning on key labels.
-/

open Frodo.Algebraic
open GHS25.Selector
open scoped Classical

namespace Frodo.Security.GHSFrodo.ClassicalTable
open private GHS25.Selector.SeedPrefix.unif_E GHS25.Selector.SeedPrefix.mean_congr
  from Selector.Actual
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 10000

/-- Independent coins select an adaptive tree on each public input.
Only tagged calls may access the key portion of the table. -/
structure Procedure (Ω I R V PK U : Type) [Fintype Ω] [Fintype U] (qXOF extra : ℕ) where
  μ : Seed.Law Ω
  path : Ω → (U → PK) → ClassicalAccess.Tree I R V U qXOF extra

namespace Procedure

variable {Ω I R V PK U W : Type} [Fintype Ω] [Fintype U]
    {qXOF extra d n u : ℕ} {B δ₁ : ℝ}

/-- The reporting probability at a fixed table and public key list. -/
def output (proc : Procedure Ω I R V PK U qXOF extra)
    (T : I ⊕ R → V) (pk : U → PK) (i : U) : ℝ :=
  Seed.E proc.μ fun w => (proc.path w pk).choose (fun a => T (.inl a)) (fun r => T (.inr r)) i

variable [Fintype R] [Fintype W] [Nonempty W]
    (proc : Procedure Ω I R (Cell W n) (PKE.Design d n) (Fin u) qXOF extra)
    (noise : ClassicalAccess.Noise (Fin u) (Cell W n) B δ₁) (fit : Fin u ↪ I)
    (sample : W → Residue d)

/-- Draw the public matrices independently of the procedure's coins.
The tree sees only the resulting public keys, with all table use counted. -/
def model : ClassicalAccess.Model ((Fin u → Mat d n n) × Ω) (Fin u) I R (Cell W n)
    qXOF (min (Fintype.card R) (qXOF + extra)) B δ₁ where
  toNoise := noise
  μ := Seed.joint (Shift.Law.uniform (Fin u → Mat d n n)) proc.μ
  fit := fit
  choose w v := (proc.path w.2 (fun j => (keyPair sample (w.1 j) (v j).1).1)).choose
  valid w v := (proc.path w.2 (fun j => (keyPair sample (w.1 j) (v j).1).1)).valid
  reads w v := (proc.path w.2 (fun j => (keyPair sample (w.1 j) (v j).1).1)).reads

/-- Pointwise agreement with the public selector implies agreement after
averaging public matrices, for every fixed key tape vector and table. -/
theorem «matches» (f : Table W I R n → (Fin u → PKE.Design d n) → Fin u → ℝ)
    (he : ∀ T pk i, proc.output T pk i = f T pk i) :
    Matches (proc.model noise fit sample) sample f := by
  intro T v i
  simp only [model, fromTapes, Seed.joint_avg, GHS25.Selector.SeedPrefix.unif_E]
  refine GHS25.Selector.SeedPrefix.mean_congr ?_
  intro A
  exact he T (fun j => (keyPair sample (A j) (v j).1).1) i

end Procedure
end
end Frodo.Security.GHSFrodo.ClassicalTable
