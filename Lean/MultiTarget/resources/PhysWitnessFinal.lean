import PhysWitness
import PhysGenTable
import PhysSetupWitness

/-! For each Frodo profile a fixed three-instruction source separates
two public primitive implementations. Since the compiled monitor has
no input for this choice, no single schedule can satisfy Corresponds
for both, even with unbounded width. -/
namespace Frodo.Security.SeedOnly.UniformGate.Witness
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Games Rewind Assembly
open QuantumChallengeCell QuantumDecapInstrument.Sequence
open Frodo.KEM (Profile)
open Source
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9200
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 6800
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
local notation "J" => GHS5.Slot 1 1

open Physical.Example

def source (p : Profile) := family (ct p,salt p) (j p)

def material (p : Profile) : J → Wire.Rich p :=
  fun _ => (pub p,table p,fun _ => msg p,fb p)

def scenario (p : Profile) (b : Bool) : Env p :=
  Transport.context (fun _ => msg p) (fun _ => fb p)
    (fun _ => (pke p (primitives p (base b) (table p))).encrypt (pub p))
    TwoMarks.pad (fun _ => salt p) (coins p) (fun _ => ct p)

variable (p : Profile) [LinearOrder (Derive p)]

local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

def score (b : Bool) : ℝ :=
  Decision.value (Transport.realize (scenario p b) (main (ct p,salt p) (j p)) []) (emptyInit (init p))

theorem score_eq (b : Bool) (n : ℕ) :
    decision (base b) ((source p).strategy n) 1 (material p)
      (fun _ => salt p) (coins p) (fun _ => ct p) = score p b :=
  reference (ct p,salt p) (j p) (table p) (fun _ => msg p) (scenario p b)

private theorem terminal (b : Bool) (k : Field p)
    (φ : State (Source.Wires p 0 × DB (Derive p) (Seed p)))
    (off : ∀ w d, read w = true → φ (w,d) = 0) :
    Decision.value (Transport.realize (scenario p b) (finish (j p) (some k)) []) φ =
      @ite ℝ _ (Classical.typeDecidableEq Bool (decapBits (some k) (j p)) true) (‖φ‖ ^ 2) 0 := by
  rw [finish_score _ _ _ _ off]
  congr 1

theorem miss : score p true = 0 :=
  Decision.first_miss (scenario p true) (seedQuery p) (finalQuery p)
    0 (ct p) (salt p) (finish (j p)) (init p) (blank p 0) read
    (fun k => decapBits (some k) (j p))
    (fun _ _ => rfl) init_off rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (terminal p true) (no p) (different p)

theorem hit : 0 < score p false := by
  let _ := many p
  exact Decision.first_hit (scenario p false) (seedQuery p) (finalQuery p)
    0 (ct p) (salt p) (finish (j p)) (init p) (blank p 0) read
    (fun k => decapBits (some k) (j p))
    (fun _ _ => rfl) init_off rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (terminal p false) (no p) (by simp [init])
    (seedQuery_write _) (msg p) (seed p) rfl (yes p) rfl

theorem separation (n : ℕ) :
    decision (base true) ((source p).strategy n) 1 (material p)
      (fun _ => salt p) (coins p) (fun _ => ct p) <
    decision (base false) ((source p).strategy n) 1 (material p)
      (fun _ => salt p) (coins p) (fun _ => ct p) := by
  rw [score_eq, score_eq, miss]
  exact hit p

theorem impossible (n : ℕ) {width : ℕ → ℕ}
    (schedule : UniformGate.Schedule p (fun _ => 1) (fun _ => 1) width) :
    ¬ Corresponds (source p) schedule base n := by
  intro ok
  have eq := ok.forward_eq false true (material p) (fun _ => salt p) (coins p) (fun _ => ct p)
  exact (separation p n).ne' eq

end
end Frodo.Security.SeedOnly.UniformGate.Witness
