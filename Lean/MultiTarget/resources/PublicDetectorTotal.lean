import PublicPrepare
import PublicPrepareCost
import PublicDirectCost

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 180000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! Generate and decode one preparation, address and decision image for
each detector, including the terminal test. We allow simultaneous retention
of all images. The preparation space already covers the Horner workspace. -/
namespace Detector
open Source.Adaptive.Readout.PackedDetector (A F)
open QuantumLimitedBitCost
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
local notation "X" => ofFamily a sz
local notation "M" => Prepare.script a sz
local instance (i : ℕ) : NeZero ((ofFamily a sz).u i) := hu i
local instance (i : ℕ) : NeZero ((ofFamily a sz).c i) := hc i

def query (p : Profile) (t : ℕ) :=
  2 * reversibleGates (Figure5LimitedEncoding.basis p) (2*t) + p.secBytes*8

theorem query_eq {t : ℕ} (coin : Coins p t) (x : Bits (A p)) (y : Bits (F p)) :
    (WidePort.machine coin x y).2 = query p t := (WidePort.measured coin x y).2

variable (D : ℕ → ℕ)
def rowTime (i : ℕ) :=
  Prepare.time a sz M D i + Address.time X i + queryWork (D i) (A p) + Decision.time X i
def rowSpace (i : ℕ) :=
  Prepare.space a sz M D i + Address.space X i + Wide.extra p + Decision.space X i

def totalTime (i : ℕ) := SynthReader.Detector.count (Q i) * rowTime a sz D i
def totalSpace (i : ℕ) := SynthReader.Detector.count (Q i) * rowSpace a sz D i

variable (i : ℕ) (z : Packet p (U i) (C i))
variable (j : Fin (SynthReader.Detector.count (a.uniform.time i)))

def spentRow :=
  Prepare.spent a sz M D i z j + Address.spent X i z (D i) + query p (D i) + Decision.spent X i z (D i)
def liveRow :=
  Prepare.live a sz M D i z j + Address.live X i z + Wide.extra p + Decision.liveCost X i z

theorem row_charged :
    spentRow a sz D i z j ≤ rowTime a sz D i ∧ liveRow a sz D i z j ≤ rowSpace a sz D i := by
  obtain ⟨pt,ps⟩ := Prepare.charged a sz M D i z j
  obtain ⟨atime,aspace⟩ := Address.total_charged X i z (D i)
  obtain ⟨dt,ds⟩ := Decision.total_charged X i z (D i)
  exact ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add pt atime) (UniformGate.hash_cost p (D i))) dt,
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ps aspace) _) ds⟩

def spent := ∑ j, spentRow a sz D i z j
def live := ∑ j, liveRow a sz D i z j

private theorem sum_le {n b : ℕ} (f : Fin n → ℕ) (h : ∀ j, f j ≤ b) : ∑ j, f j ≤ n*b := by
  refine (Finset.sum_le_sum (s:=Finset.univ) fun j _ => h j).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem charged : spent a sz D i z ≤ totalTime a sz D i ∧ live a sz D i z ≤ totalSpace a sz D i :=
  ⟨sum_le _ (fun j => (row_charged a sz D i z j).1),
    sum_le _ (fun j => (row_charged a sz D i z j).2)⟩

theorem total_poly {D : ℕ → ℕ} (hD : Poly D) :
    Poly (totalTime a sz D) ∧ Poly (totalSpace a sz D) := by
  have c : Poly (fun i => SynthReader.Detector.count (Q i)) := (Expr.rows.good (fixed_input X)).value
  have work : Poly (fun i => queryWork (D i) (A p)) :=
    ((Poly.const 2).mul (((Poly.const 2).mul hD).mul (Poly.const _))).add (Poly.const _)
  obtain ⟨pt,ps,_⟩ := Prepare.polynomial a sz M hD
  obtain ⟨atime,aspace,_⟩ := Address.polynomial X
  obtain ⟨dt,ds,_⟩ := Decision.polynomial X
  exact ⟨c.mul (((pt.add atime).add work).add dt),
    c.mul (((ps.add aspace).add (Poly.const (Wide.extra p))).add ds)⟩

end Detector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
