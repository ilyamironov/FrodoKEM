import DispatchAdaptive
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open Control.Structural (Pass Inst tick)

theorem local_poly (p : Profile) {W : ℕ → ℕ} (hw : Poly W) :
    Poly fun i => Fintype.card (Local (Frame p) (W i + 1)) := by
  simp only [← Fintype.card_congr (Local.proxyTypeEquiv _ _),
    Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    smul_eq_mul]
  have h := hw.add (Poly.const 1)
  have f := Poly.const (Fintype.card (Frame p))
  exact h.add ((h.mul h).add ((h.mul (h.mul h)).add (h.add (h.add (h.add
    ((f.mul h).add (f.mul (f.mul h))))))))

theorem code_poly (p : Profile) {W U : ℕ → ℕ} (hw : Poly W) (hu : Poly U) :
    Poly fun i => Fintype.card (Code p (W i) (U i)) := by
  simp only [← Fintype.card_congr (Code.proxyTypeEquiv _ _ _),
    Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    smul_eq_mul]
  have h := hw.add (Poly.const 1)
  have unit := Poly.const (Fintype.card Unit)
  exact (local_poly p hw).add (unit.add (unit.add (unit.add (unit.add (unit.add
    (h.add ((hu.mul (Poly.const _)).add (unit.add ((hu.mul (Poly.const _)).add (Poly.const _))))))))))
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
