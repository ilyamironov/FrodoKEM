import PackedSupport
import PrepLift
import MatHeaderAlong

/-! The only physical instruction that changes either address field is
the controlled transposition of two literal headers. Starting from a
set of possible address pairs, retain all old pairs and add at most one
new pair per transposition. -/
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

abbrev Pair (p : Profile) := Shared.Address p × Figure5QuantumCPA.Addr p
def addr (v : Header p) : Pair p := (v.1.1,v.2.1)
def blank (p : Profile) : Pair p := addr (initial p 0).1

def cross (s : Finset (Pair p)) (u v : Header p) :=
  if addr u ∈ s then insert (addr v) s else
    if addr v ∈ s then insert (addr u) s else s

theorem cross_subset (s : Finset (Pair p)) (u v : Header p) : s ⊆ cross s u v := by
  unfold cross
  split
  · exact Finset.subset_insert _ _
  split
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _

theorem cross_mem [DecidableEq (Header p)] (s : Finset (Pair p)) (u v x : Header p) (hx : addr x ∈ s) :
    addr (Equiv.swap u v x) ∈ cross s u v := by
  by_cases hu : x = u
  · subst x
    simp [cross,hx]
  by_cases hv : x = v
  · subst x
    rw [Equiv.swap_apply_right]
    by_cases h : addr u ∈ s
    · exact cross_subset _ _ _ h
    simp [cross,h,hx]
  rw [Equiv.swap_apply_of_ne_of_ne hu hv]
  exact cross_subset _ _ _ hx

def step (s : Finset (Pair p)) : Op p w → Finset (Pair p)
  | .localGate (.swap u v _) => cross s u v
  | _ => s

def weight : Op p w → ℕ
  | .localGate (.swap ..) => 1
  | _ => 0

def swaps (gs : List (Op p w)) := (gs.map weight).sum

def reach (s : Finset (Pair p)) (gs : List (Op p w)) := gs.foldl step s
def touched (gs : List (Op p w)) := reach {blank p} gs

theorem step_subset (s : Finset (Pair p)) (g : Op p w) : s ⊆ step s g := by
  cases g with
  | localGate l => cases l <;> first | exact Finset.Subset.refl _ | exact cross_subset ..
  | _ => exact Finset.Subset.refl _

theorem step_size (s : Finset (Pair p)) (g : Op p w) :
    (step s g).card ≤ s.card + weight g := by
  cases g with
  | localGate l =>
    cases l <;> try exact le_rfl
    simp only [step,weight,cross]
    split
    · exact Finset.card_insert_le _ _
    split
    · exact Finset.card_insert_le _ _
    · omega
  | _ => exact le_rfl

theorem reach_subset (s : Finset (Pair p)) (gs : List (Op p w)) : s ⊆ reach s gs := by
  induction gs generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons g gs ih => exact (step_subset s g).trans (ih _)

theorem reach_append (s : Finset (Pair p)) (xs ys : List (Op p w)) :
    reach s (xs ++ ys) = reach (reach s xs) ys := List.foldl_append

theorem reach_size (s : Finset (Pair p)) (gs : List (Op p w)) :
    (reach s gs).card ≤ s.card + swaps gs := by
  induction gs generalizing s with
  | nil => exact le_rfl
  | cons g gs ih =>
    refine (ih _).trans ?_
    rw [swaps,swaps,List.map_cons,List.sum_cons,← Nat.add_assoc]
    exact Nat.add_le_add_right (step_size s g) _

theorem touched_size (gs : List (Op p w)) : (touched gs).card ≤ 1 + swaps gs := by
  simpa only [touched,Finset.card_singleton] using reach_size {blank p} gs

theorem swaps_le (gs : List (Op p w)) : swaps gs ≤ gs.length := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    have h : weight g ≤ 1 := by
      cases g with
      | localGate l => cases l <;> simp [weight]
      | _ => exact Nat.zero_le _
    rw [swaps,List.map_cons,List.sum_cons,List.length_cons,Nat.add_comm gs.length]
    exact Nat.add_le_add h ih

end
end Frodo.Security.SeedOnly.UniformGate.AddressLimit
