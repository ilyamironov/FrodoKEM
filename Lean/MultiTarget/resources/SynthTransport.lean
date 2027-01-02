import SynthTransportScript

/-! On embedded basis inputs the image accounts for the entire norm.
Therefore even events containing arbitrary extra labels outside the
image have the same measurement law. This remains true for every
amplification draw. -/

namespace Frodo.Security.SeedOnly.UniformGate.SynthTransport
open Frodo Figure5Expansion QuantumPuncture Rewind RewindAmplify Assembly PrivateCoins
open Physical.HeaderGate (Along no_escape)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {p : Profile} {I K J : Type} [Fintype I] [Fintype K] [Fintype J]

open private Shared.Monitor.measure_eq from SharedReadout

variable {e : I → K} {A : Finset I} {B : Finset K}

theorem mass (inj : Function.Injective e) (mem : ∀ i, e i ∈ B ↔ i ∈ A)
    (x : State I) (y : State K) (agree : ∀ i, y (e i) = x i) (norm : ‖y‖ = ‖x‖) :
    QROM.acceptMass B y = QROM.acceptMass A x := by
  have sub : A.image e ⊆ B := by
    intro k hk
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hk
    exact (mem i).mpr h
  unfold QROM.acceptMass
  rw [← Finset.sum_subset sub,Finset.sum_image inj.injOn]
  · exact Finset.sum_congr rfl fun i _ => by rw [agree]
  · intro k hk absent
    have off : ¬ ∃ i, e i = k := by
      rintro ⟨i,rfl⟩
      exact absent (Finset.mem_image.mpr ⟨i,(mem i).mp hk,rfl⟩)
    rw [no_escape e inj x y agree norm k off]
    simp

theorem amplified_eq {U : Unitary I} {V : Unitary K} (ok : Along e U V)
    (inj : Function.Injective e) (mem : ∀ i, e i ∈ B ↔ i ∈ A) (i : I) (n : ℕ) :
    ∀ j, amplified V (e i) B n (e j) = amplified U i A n j := by
  have refl : Along e (reflectPrepared U i) (reflectPrepared V (e i)) :=
    ((adjoint ok).then_gate (phase_along (A:={i}ᶜ) (B:={e i}ᶜ)
      (fun k => by simp [inj.eq_iff]))).then_gate ok
  induction n with
  | zero => exact ok _ _ (fun k => by simp [inj.eq_iff])
  | succ n ih => exact refl _ _ (phase_along mem _ _ ih)

theorem monitor_output (s : Shared.Monitor p I) (r : Shared.Monitor p K)
    (T : Table p) (inj : Function.Injective e) (init : r.initial = e s.initial)
    (ok : Along e (s.code.run T) (r.code.run T))
    (mem : ∀ i, e i ∈ r.hits ↔ i ∈ s.hits) (mode : Public.Mode) :
    r.output T mode = s.output T mode := by
  have eq (n : ℕ) : r.trial T n = s.trial T n := by
    unfold Shared.Monitor.trial
    apply Shared.Monitor.measure_eq
    rw [Shared.Monitor.execute,Shared.Monitor.execute,Shared.Circuit.amplify_run,
      Shared.Circuit.amplify_run,init]
    exact mass inj mem _ _ (amplified_eq ok inj mem s.initial n) (by simp)
  cases mode <;> simp only [Shared.Monitor.output,eq]

theorem Rel.output {h : Tape p} {T : Table p} {s : Script p I} {r : Script p K}
    (ok : Rel h T e s r) (inj : Function.Injective e) (n : ℕ) (mode : Public.Mode) :
    ((r.compile n).atTape h).output T mode = ((s.compile n).atTape h).output T mode := by
  have inj' : Function.Injective (flagged e (Fin (2*n+1))) := by
    rintro ⟨j,i⟩ ⟨k,l⟩ eq
    change (j,e i) = (k,e l) at eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    exact Prod.ext h₁ (inj h₂)
  refine monitor_output ((s.compile n).atTape h) ((r.compile n).atTape h)
    T inj' ?_ (ok.compile n) ?_ mode
  · exact congrArg (fun i => ((none : Option (Fin (2*n+1))),i)) ok.initial
  · change ∀ y, flagged e (Fin (2*n+1)) y ∈ Flag.hits _ _ ↔ y ∈ Flag.hits _ _
    simp [Flag.hits,flagged]

end
end Frodo.Security.SeedOnly.UniformGate.SynthTransport
