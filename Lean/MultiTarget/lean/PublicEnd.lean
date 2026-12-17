import PublicJoint
import PublicDLWE
import PublicProgram
import PublicXor
import PublicPrefixAverage
import PublicMatrix
import PublicRowLaw
import Coherent640
import PublicWorst

/-!
# A single public experiment for the two quantum CPA reductions

The adversary gives a source program for each public setup. The only read
budget assumed here is the one on that source. Neither the selector's
coherent access nor any independence between the selector and the public
noise table is a premise of these theorems.
-/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Algebraic Figure5Profile Figure5QuantumCPA Figure5MeasuredMulti
open Figure5Expansion QuantumPuncture Rewind
open Frodo.Ietf (Bytes Primitives)
open Frodo.KEM (Profile)
open GHS25.Selector.Shift (Law)
open GHS25.Selector.Shift.Frodo (matrixSetup)
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 10000
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)] [Fintype (Setup p u)]

section Matrix
variable {H S : Type} [Fintype H] [Fintype S] [DecidableEq S]
    (μ : Law H) (h : H → Bytes 16 → S)
    (base : MatrixWorld p H S → Primitives)
    (gen : ∀ x z, Figure5Matching.design p (base x) z = x.2 (h x.1 z))
    (A : MatrixWorld p H S → Table p → Parallel.Strategy p W n u)
    (c D Q d : ℕ) [NeZero c]
    (fit : ∀ x T pk, Parallel.Fits ((A x T).play pk) D Q d)
    {grid : ℕ} (F : Figure5Matching.FrequencyData p u grid)
    {b : ℕ} {B : ℝ} (reads : ∀ x, SourceCounted (A x) b)

local notation "Ω" => matrixSetup μ S (Mat p.d p.n p.n)
local notation "picks" => (fun x => publicPick (base x) (A x) c Q)
local notation "valid" => (fun x => publicPick_valid (base x) (A x) c D Q d (fit x))

/-- The concrete column gap for the induced selector, averaged over the
same public experiment as the CCA adversary. -/
def chooserGap : ℝ := publicGap μ h base picks valid F

def chooserRate (b : ℕ) (B : ℝ) : ℝ :=
  min (publicWorst p u) (dlweRate μ h base picks valid F b B)

include gen reads in
theorem publicChooser_nfDLWE (room : Fin u ↪ Seed p) (noise : FreshMax p u B) :
    publicJointFail (Ω) base A c D Q d fit ≤ chooserRate μ h base A c D Q d fit F b B :=
  publicSelection_nfDLWE μ h base gen picks valid F room
    (fun x => publicPick_coherentAccess (base x) (A x) c Q ((reads x).compile c)) noise

include gen reads in
/-- Equations (3) and (4) together. Q bounds active transform queries
across the layers. b bounds direct reads that can touch the key domain.
The same selector serves both modes, independently of L. -/
theorem publicCCA_nfDLWE (room : Fin u ↪ Seed p) (noise : FreshMax p u B)
    (large : 4 ≤ Fintype.card (Seed p)) (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2) :
    publicJointAdv (Ω) base A c ≤ publicLoss (Ω) p base u c Q d L hL
      (chooserRate μ h base A c D Q d fit F b B) (publicJointCPA (Ω) base A c D Q d fit) :=
  publicCCA_joint (Ω) base A c D Q d fit large L hL size _
    (publicChooser_nfDLWE μ h base gen A c D Q d fit F reads room noise)

section Standard640
variable (level : p.level = .l640) (variant : p.variant = .standard) (hu : u = 2^32)
local notation "cert" => Figure5Matching.frequency640 p level variant u hu
local notation "gap640" => chooserGap μ h base A c D Q d fit cert

include gen reads in
/-- Rounded worst-user input used for the 137.35-bit entry. -/
theorem publicChooser640 (hb : b ≤ 2^96 + 3*2^64)
    (noise : FreshMax p u (1/2^118)) (he : gap640 ≤ 1/2^33) :
    publicJointFail (Ω) base A c D Q d fit ≤ 1/(2:ℝ)^(137.35:ℝ) := by
  have est := publicChooser_nfDLWE μ h base gen A c D Q d fit cert reads
    (fit640 p level variant u hu) noise
  exact (est.trans (min_le_right _ _)).trans
    (coherent_selected640 p level variant u b hu hb gap640 (abs_nonneg _) he)

include gen reads in
/-- No numerical worst-user premise is needed for this alternative. -/
theorem publicChooser640_union (hb : b ≤ 2^96 + 3*2^64) (he : gap640 ≤ 1/2^33) :
    publicJointFail (Ω) base A c D Q d fit ≤ 1/(2:ℝ)^(135.9:ℝ) := by
  have est := publicChooser_nfDLWE μ h base gen A c D Q d fit cert reads
    (fit640 p level variant u hu) (freshMax_union p u)
  exact (est.trans (min_le_right _ _)).trans
    (coherent_union640 p level variant u b hu hb gap640 (abs_nonneg _) he)

include gen reads in
/-- A smaller key-domain budget recovers the sharper exponent using
only the union estimate, even with unrestricted encryption reads. -/
theorem publicChooser640_small (hb : b ≤ 2^90) (he : gap640 ≤ 1/2^33) :
    publicJointFail (Ω) base A c D Q d fit ≤ 1/(2:ℝ)^(137.35:ℝ) := by
  have est := publicChooser_nfDLWE μ h base gen A c D Q d fit cert reads
    (fit640 p level variant u hu) (freshMax_union p u)
  exact (est.trans (min_le_right _ _)).trans
    (coherent_union_small640 p level variant u b hu hb gap640 (abs_nonneg _) he)
end Standard640
end Matrix

section SHAKE
variable (method : p.generator = .shake) (h : Figure5Matching.SeedMap)
    (A : SHAKEMatrix.High p × SHAKEMatrix.Matrices p → Table p → Parallel.Strategy p W n u)
    (c D Q d : ℕ) [NeZero c]
    (fit : ∀ x T pk, Parallel.Fits ((A x T).play pk) D Q d)
    {grid : ℕ} (F : Figure5Matching.FrequencyData p u grid)
    {b : ℕ} {B : ℝ} (reads : ∀ x, SourceCounted (A x) b)
local notation "μ₀" => Law.uniform (SHAKEMatrix.High p)
local notation "Ω₀" => matrixSetup μ₀ SHAKEMatrix.Seed (Mat p.d p.n p.n)
local notation "base₀" => shakeBase p h

/-- The CCA advantage in the SHAKE corollary is exactly the advantage
averaged over one uniform raw table of rows. All repeated accesses,
including access to discarded bits, use this same table. -/
theorem publicJointAdv_raw :
    publicJointAdv (Ω₀) base₀ A c =
      |Figure5MixtureSecurity.mean (SHAKEMatrix.flat (SHAKEMatrix.RawOracle p)) (fun r =>
        let x := (SHAKEMatrix.paddedRows p).symm r
        publicSource (base₀ x) (A x) c true - publicSource (base₀ x) (A x) c false)| := by
  exact congrArg (fun a : ℝ => |a|) (SHAKEMatrix.matrixSetup_mean p (fun x =>
    publicSource (base₀ x) (A x) c true - publicSource (base₀ x) (A x) c false))

include method reads in
/-- SHAKE row oracle. The random high bits and matrix entries encode
one uniform raw oracle via SHAKEMatrix.paddedRows. -/
theorem publicCCA_shake (room : Fin u ↪ Seed p) (noise : FreshMax p u B)
    (large : 4 ≤ Fintype.card (Seed p)) (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2) :
    publicJointAdv (Ω₀) base₀ A c ≤ publicLoss (Ω₀) p base₀ u c Q d L hL
      (chooserRate μ₀ (shakeAddress p h) base₀ A c D Q d fit F b B)
      (publicJointCPA (Ω₀) base₀ A c D Q d fit) :=
  publicCCA_nfDLWE μ₀ (shakeAddress p h) base₀ (shakeBase_design p method h)
    A c D Q d fit F reads room noise large L hL size
end SHAKE

end
end Frodo.Security.SeedOnly.Wire
