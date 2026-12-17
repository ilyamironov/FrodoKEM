import SelTransferTable
import Selector.ColumnFresh
import Selector.ColumnPMF

/-! One ordinary seeded column for fixed matrix generation. The selector
may be a quantum procedure. Only its public output distribution enters
the expectation. The absolute gap is taken after the contrast mixture. -/

open Frodo.Algebraic Frodo.Security
open Frodo.Security.DeferredSampling (mean mean_const)
open scoped Classical
noncomputable section
namespace GHS25.Selector.Shift.Frodo

variable {Z V : Type} [Fintype Z] [Nonempty Z] [Fintype V]
  {D B n L u : ℕ} [NeZero u] {χ : Law (Residue D)}
  (Q : SeedRule (Fin u) Z D n) (A : Z → Design (Residue D) n)
  (F : Certificate χ (Fintype.card (Fin u)) B L)

/-- The master seed and its column are inputs. All other draws and the
choice of frequency are made by this single decision procedure. -/
def fixedContrast : Z → PKE.Vec D n → ℝ :=
  contrast (fun _ : Unit => Q.experiment A χ) F.shifts (F.estimate n).mix ()

theorem fixedContrast_bounds (z : Z) (y : PKE.Vec D n) :
    0 ≤ fixedContrast Q A F z y ∧ fixedContrast Q A F z y ≤ 1 := by
  have hu : 0 < (Fintype.card (Fin u) : ℝ) := by exact_mod_cast Fintype.card_pos
  exact contrast_bounds _ _ _ ((F.estimate n).mix_nn hu) ((F.estimate n).mix_sum hu) () z y

theorem fixed_one_column
    (read : V → Fin 8 → Tape (Residue D) n) (rate : V → ℝ)
    (law : ∀ f, mean (fun v => f (read v)) = ((χ.iid (Fin (n+n))).iid (Fin 8)).avg f)
    (bound : ∀ v, rate v ≤ 8 * ∑ j, cellRate χ (decode D B) (read v j)) :
    mean (fun z : Fin u → Z => mean (fun v : Fin u → V =>
      ∑ i, Q.choose z (fun k => response (A (z k.1)) (read (v k.1) k.2)) i * rate (v i))) ≤
      (1 + 2 * Fintype.card (Fin u) * seedColumnGap A χ (fixedContrast Q A F)) *
        (F.estimate n).delta := by
  let cost := fun (t : Tapes (Fin u) (Residue D) (n+n)) (i : Fin u) =>
    8 * ∑ j, cellRate χ (decode D B) (t (i,j))
  have joint := fresh_contrast (Law.uniform Unit) (fun _ => Q.experiment A χ)
    (F.estimate n) (fun _ => rfl) (fun _ z => response_add (A z)) cost (fun _ _ => le_rfl)
  have column := selected_joint_of_risk (χ:=χ) (B:=B) (fun _ : Unit => Q) (fun _ => A)
    read rate law bound _ joint
  rw [← Q.gap_eq A F.symm]
  have con : contrast (fun _ : Unit => Q.experiment A χ) (F.estimate n).shifts (F.estimate n).mix =
      (fun _ : Unit => fixedContrast Q A F) := rfl
  simp only [mean_const, jointGap, con, Law.avg_const] at column
  exact column
end GHS25.Selector.Shift.Frodo

namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5Expansion Figure5Matching
open Frodo.KEM (Profile)
open Frodo.Ietf (Bytes Primitives)
open GHS25.Selector.Shift.Frodo (fixedContrast fixedContrast_bounds seedColumnGap fixed_one_column)
open scoped GHS25.Selector.Shift.Frodo
set_option maxRecDepth 8500
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

variable (p : Profile) (base : Primitives) (u : ℕ)
  (f : RawTable p → (Fin u → Pub p) → Fin u → ℝ)
  (valid : ∀ pk, GHS25.Selector.Seed.IsSelection (averagedVisits f pk))
  {grid : ℕ} (F : FrequencyData p u grid)

def pickRule : PublicRule p u where
  choose z Y := averagedVisits f (fun i => published p base (z i) (fun j => Y (i,j)))
  nonneg _ _ := (valid _).nonneg
  total _ _ := (valid _).total

variable [NeZero u]

def pickGap : ℝ :=
  seedColumnGap (design p base) (wordLaw p)
    (fixedContrast (pickRule p base u f valid) (design p base) F)

/-- Equivalent form as a randomized Boolean test in the FrodoPKE
single-column decision game. The matrix is generated from the supplied
master seed by the specified map, with no programming assumption. -/
theorem pickGap_eq :
    pickGap p base u f valid F =
      Figure5FreshMatrix.colAdv (wordPMF p) (PMF.uniformOfFintype (Bytes 16)) (design p base)
        (columnCoin (fixedContrast (pickRule p base u f valid) (design p base) F)
          (fixedContrast_bounds _ _ _)) :=
  seedColumnGap_eq_colAdv p _ _ _

theorem pickGap_nonneg : 0 ≤ pickGap p base u f valid F := abs_nonneg _

theorem pick_bound :
    freshScore (displayed p base) (bufferRate p) f ≤
      (1 + 2*(u:ℝ)*pickGap p base u f valid F)*(F.estimate p.n).delta := by
  have ans := fixed_one_column (χ:=wordLaw p) (u:=u) (B:=p.b) (L:=grid)
    (n:=p.n) (D:=p.d) (Z:=Bytes 16) (V:=Buffers p)
    (pickRule p base u f valid) (design p base) F
    (readKey p) (bufferRate p) (read_law p) (rate_bound p)
  have num : (u:ℝ) = Fintype.card (Fin u) := by simp
  rw [num]
  exact ans

end Frodo.Security.SeedOnly.Wire
end
