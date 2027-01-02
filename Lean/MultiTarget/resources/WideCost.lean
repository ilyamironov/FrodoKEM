import WideGate
import WideBoot

/-! Explicit control, primitive and bit counts for the wide translation.
Only header equality and transposition require a longer local list. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

def expansion (p : Profile) := 17*portWidth p + 15

theorem one_length (g : Local (Header p) n) : (one g).length ≤ expansion p := by
  cases g with
  | read v i =>
    rw [one,testGate,Physical.HeaderGate.physical,List.length_map]
    exact (get_bound ..).trans (by unfold expansion;omega)
  | swap v u i =>
    rw [one,swapGate,Physical.HeaderGate.physical,List.length_map]
    exact move_bound ..
  | _ => change 1 ≤ _;unfold expansion;omega

theorem part_length (g : Op p n) : (localPart g).length ≤ expansion p := by
  cases g with
  | localGate x => exact one_length x
  | _ => change 1 ≤ _;unfold expansion;omega

theorem emit_length (xs : List (Op p n)) :
    (emit xs).length ≤ expansion p * xs.length := by
  induction xs with
  | nil => simp [emit]
  | cons x xs ih =>
    rw [emit,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,
      Nat.add_comm _ (expansion p)]
    exact Nat.add_le_add (part_length x) ih

theorem physical_local (xs : List (Atom (Header p) n)) :
    IsLocal (Physical.HeaderGate.physical xs) := by
  intro g hg
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  exact ⟨a.lower,rfl⟩

theorem one_local (g : Local (Header p) n) : IsLocal (one g) := by
  cases g with
  | read | swap => exact physical_local _
  | _ => intro x hx;obtain rfl := List.mem_singleton.mp hx;exact ⟨_,rfl⟩

theorem emit_local (xs : List (Op p n)) (ok : IsLocal xs) : IsLocal (emit xs) := by
  intro g hg
  obtain ⟨a,h,ha⟩ := List.mem_flatMap.mp hg
  obtain ⟨b,rfl⟩ := ok a h
  exact one_local b g ha

theorem start_length (xs : List (Op p n)) :
    (start xs).length ≤ portWidth p + xs.length := by
  rw [start,List.length_append,Placement.length_lift]
  exact Nat.add_le_add_right (prefix_price p n 0).1 _

theorem start_price (xs : List (Op p n)) (q : ℕ) :
    blockPhysical q (start xs) ≤ portWidth p + blockPhysical q xs := by
  have extra : ((setPort p n).map (Op.physical q)).sum ≤ portWidth p :=
    Nat.le_of_succ_le_succ (prefix_price p n q).2.1
  rw [start,← Placement.physical_lift (pin p n) q xs]
  simp only [blockPhysical,List.map_append,List.sum_append,Nat.add_assoc]
  exact Nat.add_le_add_right extra _

theorem start_calls (xs : List (Op p n)) :
    (block (start xs)).calls = (block xs).calls := by
  rw [start,Program.weighted_calls,Placement.cat_calls,Placement.weighted_lift,
    ← Program.weighted_calls,← Program.weighted_calls,(prefix_price p n 0).2.2,zero_add]

def encodedBound (p : Profile) (n l : ℕ) := (3*(span p n)+6)*(l+1)*(23+2*portWidth p)

theorem encoded_le (xs : Routed.Ops p (span p n)) (l : ℕ) (h : xs.length ≤ l) :
    (Demand.Binary.encode (Placement.tokens xs)).length ≤ encodedBound p n l := by
  rw [Demand.Binary.encoded_size]
  exact Nat.mul_le_mul_right _ ((Placement.tokens_le xs).trans
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)))

theorem emit_bits (xs : List (Op p n)) :
    (Demand.Binary.encode (Placement.tokens (emit xs))).length ≤
      encodedBound p n (expansion p * xs.length) := encoded_le _ _ (emit_length xs)

theorem start_bits (xs : List (Op p n)) :
    (Demand.Binary.encode (Placement.tokens (start xs))).length ≤
      encodedBound p n (portWidth p + xs.length) := encoded_le _ _ (start_length xs)

/- An ordinary gate in the expansion costs one physical gate. Only
the fixed number of outer port comparisons and the port swap pay
the port-width multiplier. -/
section
variable {H : Type} {a : ℕ}
private def charge (P : ℕ) (xs : List (Atom H n)) :=
  (xs.map fun g => g.lower.gates P).sum

private theorem cat (P : ℕ) (xs ys : List (Atom H n)) :
    charge P (xs ++ ys) = charge P xs + charge P ys := by
  simp only [charge,List.map_append,List.sum_append]

private theorem ladder_charge (P : ℕ) (H : Type) (f g : Fin a → Fin n)
    (e t : Fin n) (y : Word a) : charge P (Physical.HeaderGate.ladder H f g e t y) ≤ 4*a+1 := by
  induction a generalizing e with
  | zero => exact Nat.le_refl 1
  | succ a ih =>
    rw [Physical.HeaderGate.ladder,cat,cat]
    have h : charge P (check H e (f 0) (g 0) (y 0)) ≤ 2 := by
      cases y 0
      · exact Nat.le_refl 2
      · exact (show 1 ≤ 2 by decide)
    have step := ih (f ∘ Fin.succ) (g ∘ Fin.succ) (g 0) (y ∘ Fin.succ)
    omega

private theorem match_charge (P : ℕ) (f g : Fin a → Fin n) (e t : Fin n)
    (v : H × Word a) : charge P (matchFrame f g e t v) ≤ 4*a+12*P+7 := by
  rw [matchFrame,cat,cat]
  have read : charge P ([.read v.1 e] : List (Atom H n)) = 6*P+3 := rfl
  have l := ladder_charge P H f g e t v.2
  omega

private theorem fan_charge (P : ℕ) (H : Type) (f : Fin a → Fin n) (e : Fin n)
    (u v : Word a) : charge P (fan H f e u v) ≤ a := by
  induction a with
  | zero => exact Nat.le_refl 0
  | succ a ih =>
    rw [fan,cat]
    have step := ih (f ∘ Fin.succ) (u ∘ Fin.succ) (v ∘ Fin.succ)
    split
    · exact Nat.le_succ_of_le (by simpa [charge] using step)
    · exact Nat.add_le_add (Nat.le_refl 1) step |>.trans_eq (Nat.add_comm _ _)

private theorem exchange_charge (P : ℕ) (s : Pins a n) (u v : H × Word a) :
    charge P (s.exchange u v) ≤ 17*a+73*P+34 := by
  simp only [Pins.exchange,Pins.mark,cat]
  have c : charge P ([.ccx s.c s.t s.r] : List (Atom H n)) = 1 := rfl
  have m : charge P ([.swap u.1 v.1 s.r] : List (Atom H n)) = 25*P+4 := rfl
  have x := match_charge P s.f s.g s.e s.t u
  have y := match_charge P s.f s.g s.e s.t v
  have f := fan_charge P H s.f s.r u.2 v.2
  omega

private theorem charge_eq (xs : List (Atom (Header p) n)) (q : ℕ) :
    ((Physical.HeaderGate.physical xs).map (Op.physical q)).sum =
       charge (portWidth p) xs := by
  rw [Physical.HeaderGate.physical,List.map_map]
  rfl

end

private theorem port_ge (p : Profile) : 2 ≤ portWidth p := by
  unfold portWidth
  rw [BitContract.row_length]
  omega

theorem one_price (g : Local (Header p) n) (q : ℕ) :
    ((one g).map (Op.physical q)).sum ≤ 4 * g.gates (portWidth p) := by
  cases g with
  | read v i =>
    rw [one,testGate,charge_eq,Physical.HeaderGate.get,Local.gates]
    exact (match_charge ..).trans (by omega)
  | swap u v i =>
    rw [one,swapGate,charge_eq,move,Local.gates,localRate]
    have := port_ge p
    exact (exchange_charge ..).trans (by omega)
  | _ => exact (show 1 ≤ 4 by decide)

theorem part_price (g : Op p n) (q : ℕ) :
    ((localPart g).map (Op.physical q)).sum ≤ 4 * g.physical q := by
  cases g with
  | localGate x => exact one_price x q
  | _ =>
    simp only [localPart,List.map_singleton,List.sum_singleton,Placement.physical_op]
    omega

theorem emit_price (xs : List (Op p n)) (q : ℕ) :
    blockPhysical q (emit xs) ≤ 4 * blockPhysical q xs := by
  induction xs with
  | nil => exact (show 1 ≤ 4 by decide)
  | cons x xs ih =>
    rw [show emit (x :: xs) = localPart x ++ emit xs from List.flatMap_cons]
    simp only [blockPhysical,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
    have := part_price x q
    omega

end
end Frodo.Security.SeedOnly.UniformGate.Wide
