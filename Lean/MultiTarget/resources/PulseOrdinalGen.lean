import PulseOrdinalGenArithmetic
import DispatchAdaptivePoly
import PulseMount

/-! A finite generator for the number of dispatch alternatives. The
construction follows the sum/product decomposition of the primitive
alphabet and includes the independent bounded position and the idle
alternative. The source width, number of users, and actual source clock
are obtained from their own unary machines. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open UniformCircuit.Routine.Streaming (UnaryPlan)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def localOrdinals (p : Profile) {W : ℕ → ℕ} (hw : UnaryPlan W) :
    UnaryPlan (fun i => Fintype.card (Local (Frame p) (W i + 1))) := by
  simp only [← Fintype.card_congr (Local.proxyTypeEquiv _ _),
    Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    smul_eq_mul]
  have h := hw.add (UnaryPlan.const 1)
  have f := UnaryPlan.const (Fintype.card (Frame p))
  exact h.add ((h.mul h).add ((h.mul (h.mul h)).add (h.add (h.add (h.add
    ((f.mul h).add (f.mul (f.mul h))))))))

def codeOrdinals (p : Profile) {W U : ℕ → ℕ} (hw : UnaryPlan W) (hu : UnaryPlan U) :
    UnaryPlan (fun i => Fintype.card (Code p (W i) (U i))) := by
  simp only [← Fintype.card_congr (Code.proxyTypeEquiv _ _ _),
    Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    smul_eq_mul]
  have h := hw.add (UnaryPlan.const 1)
  have unit := UnaryPlan.const (Fintype.card Unit)
  exact (localOrdinals p hw).add (unit.add (unit.add (unit.add (unit.add (unit.add
    (h.add ((hu.mul (UnaryPlan.const _)).add (unit.add ((hu.mul (UnaryPlan.const _)).add
      (UnaryPlan.const _))))))))))

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse

namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation UniformCircuit Source.Adaptive.Readout
open UniformCircuit.Routine.Streaming (UnaryPlan)
open Frodo.KEM (Profile)
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)

def ordinalGen :
    Uniform (fun _ (_ : Unit) => [])
      (fun n _ => List.replicate (Fintype.card (Choice p (W n) (U n) (a.uniform.time n))) true) := by
  apply UnaryPlan.uniform
  unfold Choice
  simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  have codes := Pulse.codeOrdinals p (UnaryPlan.ofUniform a.widthGen) (UnaryPlan.ofUniform sz.users)
  have width := ((UnaryPlan.const 4).mul (UnaryPlan.ofUniform a.boundGen)).add (UnaryPlan.const 1)
  exact (codes.mul width).add (UnaryPlan.const 1)

theorem ordinalGen_ok (n : ℕ) :
    (ordinalGen a sz).machine.emits n [] ((ordinalGen a sz).time n)
      (List.replicate (Fintype.card (Choice p (W n) (U n) (a.uniform.time n))) true) :=
  (ordinalGen a sz).generates n ()

theorem ordinalGen_poly :
    Poly (ordinalGen a sz).time ∧ Poly (fun n => (ordinalGen a sz).space n 0) :=
  ⟨(ordinalGen a sz).polynomial, (ordinalGen a sz).space_poly (Poly.const 0)⟩
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch
