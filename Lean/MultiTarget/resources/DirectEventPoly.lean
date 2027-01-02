import DirectEventEmit

/-! Polynomial bounds are uniform in the source clock and widths for
each fixed profile. The constants include the full finite alphabets of
the latch, reply and staged response. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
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
open NormalForm.BitCircuit
variable {k d : ℕ}

variable (p : Profile) {W U C T : ℕ → ℕ}

theorem width_poly (hw : Poly W) (hu : Poly U) (hc : Poly C) (ht : Poly T) :
    Poly fun i => widthBound p (W i) (U i) (C i) (T i) := by
  have ca : Poly fun i => Fintype.card (Address p (U i) (C i)) := by
    unfold Address Slot GHS5.Slot
    simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact ((hu.mul hc).add (hu.mul (Poly.const _))).add (Poly.const _)
  have cp : Poly fun i => Fintype.card (PortBit p (W i) (U i) (C i)) := by
    unfold PortBit
    rw [show (fun i => Fintype.card ((Address p (U i) (C i) × Data p) ⊕
        (Slot (U i) (C i) × (Derive p ⊕ Final p)) ⊕ Flag p ⊕ Fin (W i+1) ⊕ Unit)) =
      (fun i => Fintype.card (Address p (U i) (C i))*Fintype.card (Data p) +
        (U i*C i*Fintype.card (Derive p ⊕ Final p) +
          (Fintype.card (Flag p) + ((W i+1) + Fintype.card Unit)))) by
      funext i
      simp only [Slot,GHS5.Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]]
    exact (ca.mul (Poly.const _)).add (((hu.mul hc).mul (Poly.const _)).add
      ((Poly.const _).add ((hw.add (Poly.const 1)).add (Poly.const _))))
  have hr := (((hw.add (Poly.const 1)).pow 3).mul hu).mul (Poly.const (localCard p))
  have hz := ((hw.add (Poly.const 1)).add (Poly.const (Fintype.card (Flag p)+1))).add
    (Poly.const 1)
  have hl := (((Poly.const 2).mul ht).add (Poly.const 2)).mul
    (Poly.const (Fintype.card (Option (Tag p))))
  unfold widthBound CellSum
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,cut_card,state_card,
    Fintype.card_option] at cp hz hl ⊢
  exact cp.add (hz.add (hr.add (hl.add ((ht.add (Poly.const 1)).add
    ((Poly.const _).add ((hu.mul (hc.add (Poly.const 1))).add (hu.mul (Poly.const _))))))))

theorem terminal_poly (hw : Poly W) (hu : Poly U) (hc : Poly C) :
    Poly fun i => terminalBound p (W i) (U i) (C i) := by
  have hl := (hu.mul hc).mul (Poly.const 2)
  have h := ((Poly.const 1).add hl).add ((Poly.const (Fintype.card (Flag p))).mul
    ((hl.add (Poly.const 1)).add (Poly.const 1)))
  have ht := (h.add (Poly.const 1)).add (Poly.const 1)
  have hr := (((hw.add (Poly.const 1)).pow 3).mul hu).mul (Poly.const (localCard p))
  have hz := ((hw.add (Poly.const 1)).add (Poly.const (Fintype.card (Flag p)+1))).add
    (Poly.const 1)
  simp only [terminalBound,testBound,state_card,cut_card]
  exact ((hz.mul ht).add ((hr.mul ht).add (Poly.const 1))).add (Poly.const 1)

theorem physical_poly (hw : Poly W) (hu : Poly U) (hc : Poly C) (ht : Poly T) :
    (Poly fun i => gateBudget p (W i) (U i) (C i) (T i)) ∧
    (Poly fun i => extraBudget p (W i) (U i) (C i) (T i)) := by
  have h := width_poly p hw hu hc ht
  have a := ((key_poly p hw hu hc).mul (Poly.const 11)).add (Poly.const 1)
  have s := h.mul (((Poly.const 2).mul a).add (Poly.const 1))
  have r := ((Poly.const 2).mul (terminal_poly p hw hu hc)).add (Poly.const 1)
  exact ⟨(ht.mul ((Poly.const 2).mul ((Poly.const 78).mul s))).add ((Poly.const 78).mul r),
    (ht.mul ((((Poly.const 3).mul s).add (Poly.const 2)).add h)).add
      (((Poly.const 3).mul r).add (Poly.const 2))⟩

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
