import AddressLimitReach

/-! Each reachable private address is the initial one or is named
literally in the gate list. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressLimit
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open PrivateCoins RewindAmplify Assembly
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}

open AddressSupport

theorem step_names (s : Finset (Pair p)) (g : Op p w) (x : Pair p)
    (hx : x ∈ step s g) : x ∈ s ∨ x.2 ∈ names g := by
  cases g with
  | localGate l =>
    cases l with
    | swap u v i =>
      simp only [step,cross] at hx
      split at hx
      · rcases Finset.mem_insert.mp hx with rfl|m
        · right
          simp [addr,names,literals]
        · exact .inl m
      split at hx
      · rcases Finset.mem_insert.mp hx with rfl|m
        · right
          simp [addr,names,literals]
        · exact .inl m
      · exact .inl hx
    | _ => exact .inl hx
  | _ => exact .inl hx

theorem reach_names (s : Finset (Pair p)) (gs : List (Op p w)) (x : Pair p)
    (hx : x ∈ reach s gs) : x ∈ s ∨ x.2 ∈ support gs := by
  induction gs generalizing s with
  | nil => exact .inl hx
  | cons g gs ih =>
    rw [support,List.flatMap_cons,List.mem_append,←support]
    rcases ih (step s g) hx with l|r
    · rcases step_names s g x l with l|r
      · exact .inl l
      · exact .inr (.inl r)
    · exact .inr (.inr r)

theorem touched_subset (gs : List (Op p w)) :
    ∀ a ∈ (touched gs).image Prod.snd, a = (blank p).2 ∨ a ∈ AddressSupport.support gs := by
  intro a m
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp m
  rcases reach_names {blank p} gs x hx with he|hs
  · exact .inl (congrArg Prod.snd (Finset.mem_singleton.mp he))
  · exact .inr hs


end
end Frodo.Security.SeedOnly.UniformGate.AddressLimit
