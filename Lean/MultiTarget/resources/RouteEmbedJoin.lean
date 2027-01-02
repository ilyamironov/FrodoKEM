import RouteEmbedPack
import RouteEmbedAction
import MatJoin

/-! Keep the fetched oracle bits, detector flag and comparison workspace
as spectators. The emitted block contains exactly the original operations
on renumbered wires, and its code is independent of the oracle values. -/
namespace Frodo.Security.SeedOnly.UniformGate.Placement
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle Physical.Suffix
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9100
set_option maxHeartbeats 185000
set_option synthInstance.maxSize 8200
set_option pp.maxSteps 450
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a b w n k d q H : ℕ}

/-- The final `+1` in `Routed.Ops` is part of the detector scratch. -/
abbrev outerWidth (a w : ℕ) := (a+w+1)+1+(a+w+1+2)

def middle (a w : ℕ) : Fin (w+1) ↪ Fin (outerWidth a w + 1) where
  toFun i := Fin.castAdd (a+(w+1)+3) (Fin.castAdd 1 (Fin.natAdd a i))
  inj' := by intro i j h; simpa using h

def pad (s : Bits a) (w : ℕ) : Bits (outerWidth a w + 1) :=
  @concat (a+(w+1)+1) (a+(w+1)+3) (concat (concat (s,fun _ : Fin (w+1) => false),fun _ : Fin 1 => false),
    fun _ : Fin (a+(w+1)+3) => false)

theorem middle_put (s : Bits a) (x : Register p (w+1)) :
    put (middle a w) (pad s w) x = Detect.extend (Fetch.view p a w (s,x)) := by
  apply put_eq
  · rfl
  · intro i
    change x.2 i = concat (concat (concat (s,x.2),fun _ : Fin 1 => false),
      fun _ : Fin (a+(w+1)+3) => false)
      (Fin.castAdd _ (Fin.castAdd 1 (Fin.natAdd a i)))
    rw [low,low,high]
  · intro j
    revert j
    change ∀ j : Fin ((a+(w+1))+1+(a+(w+1)+3)), _ → pad s w j =
      concat (concat (concat (s,x.2),fun _ : Fin 1 => false),
        fun _ : Fin (a+(w+1)+3) => false) j
    intro j
    unfold pad
    refine Fin.addCases ?_ ?_ j
    · intro l
      refine Fin.addCases ?_ ?_ l
      · intro h
        refine Fin.addCases ?_ ?_ h
        · intro i _; rw [low,low,low,low,low,low]
        · intro i off; exact (off i rfl).elim
      · intro i _; simp only [low,high]
    · intro i _; simp only [high]

def outer (a : ℕ) (xs : Routed.Ops p w) : Routed.Ops p (outerWidth a w) :=
  lift (middle a w) xs

@[simp] theorem outer_length (a : ℕ) (xs : Routed.Ops p w) : (outer a xs).length = xs.length :=
  length_lift _ _

@[simp] theorem outer_physical (a tariff : ℕ) (xs : Routed.Ops p w) :
    blockPhysical tariff (outer a xs) = blockPhysical tariff xs :=
  physical_lift _ _ _

theorem weighted_lift (f : Fin n ↪ Fin w) (xs : List (Op p n)) (v x y : ℕ) :
    (block (lift f xs)).weighted v x y = (block xs).weighted v x y := by
  induction xs with
  | nil => rfl
  | cons g gs ih =>
    have price : (op f g).lower.weighted v x y = g.lower.weighted v x y := by cases g <;> rfl
    exact congrArg₂ Nat.add price ih

@[simp] theorem outer_weighted (a : ℕ) (xs : Routed.Ops p w) (v x y : ℕ) :
    (block (outer a xs)).weighted v x y = (block xs).weighted v x y :=
  weighted_lift _ _ _ _ _

variable {I : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}
    (e : Fin a ≃ Fetch.Location p) (t : Tape p) (T : Table p)
    (L : Layout wt B (Register p (w+1)))

theorem outer_label (i : I) :
    (Circuit.layout e t T L).label i = put (middle a w) (pad (Fetch.saved e t T) w) (L.label i) :=
  (middle_put _ _).symm

theorem outer_atom {R S : I → Prop} {U : Unitary I} {xs : Routed.Ops p w}
    (ok : Routed.Atom L t T R S U xs) :
    Routed.Atom (w:=outerWidth a w) (Circuit.layout e t T L) t T R S U (outer a xs) :=
  lift_atom_fixed t T L (Circuit.layout e t T L) (middle a w) (pad (Fetch.saved e t T) w)
    ok (outer_label e t T L)

open Physical QuantumSparseStorage.SlotGates QuantumChallengeCell
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

abbrev inner (p : Profile) (w b q H k : ℕ) :=
  Source.Translate.width p w + Physical.extra p w b q H k

def action (a b q : ℕ) (m : HeaderGate.Scratch (entryWidth p w) k) (z : Entry p w)
    (cap : d ≤ H) (x : RoutedGate.Action p w d) : Routed.Ops p (outerWidth a (inner p w b q H k)) :=
  outer (w:=inner p w b q H k) a (RoutedGate.emit b q m z cap x)

theorem outer_action (cx : Address (Derive p) b) (q : ℕ)
    (m : HeaderGate.Scratch (entryWidth p w) k) (m₀ : Field p) (z : Entry p w)
    (cap : d ≤ H) (x : RoutedGate.Action p w d) :
    Routed.Atom (w:=outerWidth a (inner p w b q H k))
      (Circuit.layout (w:=inner p w b q H k) e t T (Physical.layout cx q H k m₀ z cap))
      t T (fun y => Physical.cost p w d y ≤ q) (fun y => Physical.cost p w d y ≤ q)
      ((RoutedGate.inst T x).eval z) (action a b q m z cap x) :=
  outer_atom (w:=inner p w b q H k) e t T _ (RoutedGate.atom t T cx q m m₀ z cap x)

theorem action_price (a b q : ℕ) (m : HeaderGate.Scratch (entryWidth p w) k)
    (z : Entry p w) (cap : d ≤ H) (x : RoutedGate.Action p w d) (tariff : ℕ) :
    (action a b q m z cap x).length ≤ RoutedGate.bound p w ∧
    blockPhysical tariff (action a b q m z cap x) ≤ RoutedGate.bound p w := by
  erw [action,outer_length,outer_physical]
  exact RoutedGate.price b q m z cap x tariff

end
end Frodo.Security.SeedOnly.UniformGate.Placement
