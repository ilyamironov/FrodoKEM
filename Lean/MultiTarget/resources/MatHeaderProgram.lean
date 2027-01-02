import MatHeaderAmplitude
import MatHeaderAlong
import PhysSuffix

/-! Compact physical blocks for work gates, shared calls, frame reads
and controlled frame transpositions. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source PrivateCoins Assembly
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a n k w u c : ℕ}

open Source.Translate

def route (r : Bits k) (z : Wires p w) := Suffix.append r (reorder p w z)

theorem merge_eq (x : Bits a) (y : Bits n) : merge x y = concat (x,y) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j; rw [lo,Suffix.low]
  · intro j; rw [hi,Suffix.high]

theorem repartition (r : Bits k) (z : Wires p w) :
    inject (divide p) r (view p w z) = route r z := by
  simp only [inject,pack,packed,merge_eq]
  rfl

theorem route_injective (p : Profile) (w : ℕ) (r : Bits k) :
    Function.Injective (route (p:=p) (w:=w) r) := by
  intro x y eq
  apply (reorder p w).injective
  simp only [route,Suffix.append,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at eq
  exact Prod.ext eq.1 eq.2.1

def physical (l : List (Atom (Header p) n)) : List (Op p n) :=
  l.map fun g => .localGate g.lower

theorem physical_eval (h : Tape p) (T : Table p) (l : List (Atom (Header p) n))
    (v : State (Register p n)) : gate h T (block (physical l)) v = eval l v := by
  induction l generalizing v with
  | nil => rfl
  | cons g gs ih => exact ih (g.lower.run v)

theorem physical_along (h : Tape p) (T : Table p) (r : Bits k)
    (l : Local (Frame p) (w+1)) (ops : List (Atom (Header p) (Translate.width p w + k)))
    (pull : ∀ (s : State (Core (Frame p) (w+1))) (t : State (Register p (Translate.width p w+k))),
      (∀ z, t (inject (divide p) r z) = s z) → ∀ z, eval ops t (inject (divide p) r z) = l.run s z) :
    Along (route r) (localGate l) (gate h T (block (physical ops))) := by
  intro s t eq z
  let D := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (view p w)
  have aug (x : Core (Frame p) (w+1)) : t (inject (divide p) r x) = D s x := by
    obtain ⟨y,rfl⟩ := (view p w).surjective x
    rw [repartition,eq]
    change _ = s ((view p w).symm (view p w y))
    rw [Equiv.symm_apply_apply]
  rw [physical_eval,←repartition,localGate,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.piLpCongrLeft_symm]
  exact pull (D s) t aug (view p w z)

inductive Cmd (p : Profile) (w : ℕ)
  | basic (g : Translate.Command w)
  | read (v : Frame p) (i : Fin (w+1))
  | swap (u v : Frame p) (i : Fin (w+1))

variable (j : Scratch (spill p) k)

def lower : Cmd p w → List (Op p (Translate.width p w+k))
  | .basic g => [Suffix.push p k g]
  | .read v i => physical (get j (divide p v) i)
  | .swap u v i => physical (move j (divide p u) (divide p v) i)

def meaning (T : Table p) : Cmd p w → Unitary (Wires p w)
  | .basic g => Translate.meaning T g
  | .read v i => localGate (.read v i)
  | .swap u v i => localGate (.swap u v i)

theorem lower_ok (h : Tape p) (T : Table p) (r : Bits k) (free : clean j r) (g : Cmd p w) :
    Along (route r) (meaning T g) (gate h T (block (lower j g))) := by
  cases g with
  | basic g =>
    intro s t eq z
    let v : State (Register p (Translate.width p w)) := WithLp.toLp 2 fun x => t (Suffix.append r x)
    exact (Suffix.step r h T g v t (fun _ => rfl) (reorder p w z)).trans
      (Translate.one h T g s v eq z)
  | read v i => exact physical_along h T r _ _ (read_amplitude (divide p) j r free v i)
  | swap u v i => exact physical_along h T r _ _ (swap_amplitude (divide p) j r free u v i)

def ops (xs : List (Cmd p w)) := xs.flatMap (lower j)

def total (T : Table p) : List (Cmd p w) → Unitary (Wires p w)
  | [] => LinearIsometryEquiv.refl ℂ _
  | g::gs => (meaning T g).trans (total T gs)

theorem concat_gate (h : Tape p) (T : Table p) (xs ys : List (Op p n)) :
    gate h T (block (xs++ys)) = (gate h T (block xs)).trans (gate h T (block ys)) := by
  apply LinearIsometryEquiv.ext
  intro v
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih => exact ih (gate h T x.lower v)

theorem ops_ok (h : Tape p) (T : Table p) (r : Bits k) (free : clean j r)
    (xs : List (Cmd p w)) : Along (route r) (total T xs) (gate h T (block (ops j xs))) := by
  induction xs with
  | nil => exact fun _ _ eq => eq
  | cons g gs ih =>
    simp only [total,ops,List.flatMap_cons]
    erw [concat_gate h T (lower j g) (ops j gs)]
    exact (lower_ok j h T r free g).then_gate ih

theorem lower_size (x : Cmd p w) : (lower j x).length ≤ 17*spill p+15 := by
  cases x with
  | basic g => simp [lower]
  | read v i =>
    simp only [lower,physical,List.length_map]
    have := get_bound j (divide p v) i
    omega
  | swap u v i =>
    simp only [lower,physical,List.length_map]
    exact move_bound ..

theorem ops_size (xs : List (Cmd p w)) :
    (ops j xs).length ≤ (17*spill p+15)*xs.length := by
  unfold ops
  induction xs with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (lower_size j g)

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
