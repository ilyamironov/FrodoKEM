import RouteEmbedJoin

/-! Physical prices for a stream of direct commands and unconditional
saves in the combined layout. Only expansion commands issue shared
queries. No operation in this stream rereads the private oracle. -/
namespace Frodo.Security.SeedOnly.UniformGate.Placement
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle Physical Physical.RoutedGate
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9100
set_option maxHeartbeats 155000
set_option synthInstance.maxSize 8200
set_option pp.maxSteps 450
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a b w n k d q H : ℕ}

def expansions : Action p w d → ℕ
  | .cmd (.basic .expand) => 1
  | _ => 0

private theorem no_calls {A : Type} (f : A → Local (Header p) n) (l : List A) (v x : ℕ) :
    (block (l.map (fun i => Op.localGate (f i)))).weighted v x 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (0 + ·) ih).trans (Nat.zero_add _)

private theorem command_calls (m : HeaderGate.Scratch (Source.Translate.spill p) k)
    (g : HeaderGate.Cmd p w) (b q H v x d : ℕ) :
    (block (CommandGate.stream m g b q H)).weighted v x 0 =
      expansions (d:=d) (.cmd g) * x := by
  unfold CommandGate.stream
  cases g with
  | basic g =>
    cases g with
    | expand =>
      change x + 0 = 1 * x
      simp
    | action g => change 0 + 0 = 0 * x; simp
  | read v' i =>
    rw [HeaderGate.lower,expansions,Nat.zero_mul]
    exact no_calls HeaderGate.Atom.lower (HeaderGate.get _ _ _) _ _
    simp
  | swap u v' i =>
    rw [HeaderGate.lower,expansions,Nat.zero_mul]
    exact no_calls HeaderGate.Atom.lower (HeaderGate.move _ _ _ _) _ _
    simp

open Source.Adaptive.Observation
attribute [local irreducible] Record.atoms

theorem action_calls (a b q : ℕ) (m : HeaderGate.Scratch (entryWidth p w) k)
    (z : Entry p w) (cap : d ≤ H) (g : Action p w d) (v x : ℕ) :
    (block (action a b q m z cap g)).weighted v x 0 = expansions g * x := by
  erw [action,outer_weighted]
  cases g with
  | nop => change 0 = 0 * x; simp
  | cmd g => exact command_calls _ _ _ _ _ _ _ _
  | save out target i =>
    erw [RoutedGate.emit,HistoryGate.stream,HistoryGate.circuit,weighted_lift,expansions,Nat.zero_mul]
    exact no_calls (Record.lower p) _ _ _
    simp

theorem cat_calls (xs ys : List (Op p n)) (v x : ℕ) :
    (block (xs ++ ys)).weighted v x 0 = (block xs).weighted v x 0 + (block ys).weighted v x 0 := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons g xs ih =>
    rw [List.cons_append,block,block,Program.weighted,Program.weighted,ih,add_assoc]

variable (a b q : ℕ) (m : HeaderGate.Scratch (entryWidth p w) k)
    (z : Entry p w) (cap : d ≤ H)

def sequence (l : List (Action p w d)) := l.flatMap (action a b q m z cap)

theorem sequence_calls (l : List (Action p w d)) (v x : ℕ) :
    (block (sequence a b q m z cap l)).weighted v x 0 = (l.map expansions).sum * x := by
  induction l with
  | nil => change 0 = 0*x; simp
  | cons g l ih =>
    rw [sequence,List.flatMap_cons,←sequence,cat_calls,action_calls,ih,
      List.map_cons,List.sum_cons,Nat.add_mul]

variable [LinearOrder (Derive p)]

theorem sequence_price (l : List (Action p w d)) (tariff : ℕ) :
    (sequence a b q m z cap l).length ≤ l.length * bound p w ∧
      blockPhysical tariff (sequence a b q m z cap l) ≤ l.length * bound p w + 1 := by
  induction l with
  | nil => simp [sequence,blockPhysical]
  | cons g l ih =>
    obtain ⟨al,ac⟩ := action_price a b q m z cap g tariff
    obtain ⟨ll,lc⟩ := ih
    rw [sequence,List.flatMap_cons,←sequence,List.length_append,List.length_cons,
      Nat.succ_mul,Nat.add_comm (l.length * _)]
    refine ⟨Nat.add_le_add al ll,?_⟩
    rw [blockPhysical,List.map_append,List.sum_append,Nat.add_assoc,Nat.add_assoc (bound p w)]
    exact Nat.add_le_add ((Nat.le_succ _).trans ac) lc

/-- Maximum reusable local scratch, in addition to the actual register. -/
def primitiveScratch : Op p n → ℕ
  | .localGate g => g.scratch (portWidth p)
  | _ => 0

theorem primitive_bound (g : Op p n) : primitiveScratch g ≤ portWidth p + 1 := by
  cases g with
  | localGate g => exact (Local.price _ g).2.1
  | shared | privateHash | tap | drive => exact Nat.zero_le _

def spaceBill (p : Profile) (a b w q H k : ℕ) :=
  portWidth p + (outerWidth a (inner p w b q H k) + 1) + (portWidth p + 1)

theorem space_le (l : List (Action p w d)) :
    portWidth p + (outerWidth a (inner p w b q H k) + 1) +
        ((sequence a b q m z cap l).map primitiveScratch).foldr max 0 ≤
      spaceBill p a b w q H k := by
  apply Nat.add_le_add_left
  generalize sequence a b q m z cap l = xs
  induction xs with
  | nil => exact Nat.zero_le _
  | cons g gs ih => exact max_le (primitive_bound g) ih

theorem sequence_poly (p : Profile) {fetched addr work cells depth scratch count : ℕ → ℕ}
    (hf : Poly fetched) (ha : Poly addr) (hw : Poly work) (hq : Poly cells)
    (hd : Poly depth) (hk : Poly scratch) (hc : Poly count) :
    Poly (fun i => count i * bound p (work i) + 1) ∧
    Poly (fun i => spaceBill p (fetched i) (addr i) (work i) (cells i) (depth i) (scratch i)) := by
  have cost := (RoutedGate.polynomial p hw ha hq hd).1
  have innerSize : Poly (fun i => inner p (work i) (addr i) (cells i) (depth i) (scratch i)) :=
    (allocated_poly p hw ha hq hd hk).of_le (fun _ => Nat.le_succ _)
  have front := (hf.add innerSize).add (Poly.const 1)
  have outerSize := ((front.add (Poly.const 1)).add (front.add (Poly.const 2))).add (Poly.const 1)
  exact ⟨(hc.mul cost).add (Poly.const 1),((Poly.const _).add outerSize).add (Poly.const _)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Placement
