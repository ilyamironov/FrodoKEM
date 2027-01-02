import RouteEmbedCost

/-! The actual parser recovers the placed sequence. Its boot block acts on
arbitrary packed states satisfying the sparse occupancy bound. -/
namespace Frodo.Security.SeedOnly.UniformGate.Placement
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle Physical Physical.RoutedGate
open QuantumChallengeCell QuantumSparseStorage.SlotGates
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

section Generic
variable {I : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}
    (L : Layout wt B (Register p (w+1))) (t : Tape p) (T : Table p)

theorem cat_atom {R S Q : I → Prop} {U V : Unitary I} {xs ys : Routed.Ops p w}
    (x : Routed.Atom L t T R S U xs) (y : Routed.Atom L t T S Q V ys) :
    Routed.Atom L t T R Q (U.trans V) (xs ++ ys) := by
  intro i hi
  obtain ⟨eq,h⟩ := x i hi
  rw [HeaderGate.concat_gate,LinearIsometryEquiv.trans_apply,eq]
  exact Routed.Atom.apply L t T y _ h

end Generic

def listing (xs : Routed.Ops p w) : Assembler.Listing p w := ⟨xs,[],[],0⟩

def tokens (xs : Routed.Ops p w) : List (Token p) := Assembler.emit (listing xs)

theorem parsed (xs : Routed.Ops p w) : (parse w (tokens xs)).boot = block xs := by
  rw [tokens,Assembler.parse_emit]
  rfl

theorem tokens_le (xs : Routed.Ops p w) :
    (tokens xs).length ≤ (3*w+6)*(xs.length+1) := by
  simpa [tokens,Assembler.size,listing] using Assembler.emit_le (listing xs)

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

def total (T : Table p) (z : Entry p w) : List (Action p w d) → Unitary (Label p w d)
  | [] => LinearIsometryEquiv.refl ℂ _
  | x::xs => ((RoutedGate.inst T x).eval z).trans (total T z xs)

variable (e : Fin a ≃ Fetch.Location p) (t : Tape p) (T : Table p)
    (cx : Address (Derive p) b) (q : ℕ)
    (m : HeaderGate.Scratch (entryWidth p w) k) (m₀ : Field p) (z : Entry p w)
    (cap : d ≤ H)

def joinedLayout :=
  Circuit.layout (w:=inner p w b q H k) e t T (Physical.layout cx q H k m₀ z cap)

theorem sequence_atom (xs : List (Action p w d)) :
    Routed.Atom (w:=outerWidth a (inner p w b q H k))
      (joinedLayout (k:=k) e t T cx q m₀ z cap)
      t T (fun y => Physical.cost p w d y ≤ q) (fun y => Physical.cost p w d y ≤ q)
      (total T z xs) (sequence a b q m z cap xs) := by
  induction xs with
  | nil => exact fun i hi => ⟨rfl,Routed.single_on i hi⟩
  | cons x xs ih =>
    rw [total,sequence,List.flatMap_cons]
    exact cat_atom _ t T (outer_action e t T cx q m m₀ z cap x) ih

theorem run_parsed (xs : List (Action p w d)) (v : State (Label p w d))
    (hv : SparseDB.Within (Physical.cost p w d) q v) :
    let L := joinedLayout (k:=k) e t T cx q m₀ z cap
    let l := sequence a b q m z cap xs
    gate t T (parse (outerWidth a (inner p w b q H k)) (tokens l)).boot (L.pack v) =
        L.pack (total T z xs v) ∧
      SparseDB.Within (Physical.cost p w d) q (total T z xs v) := by
  dsimp only
  rw [parsed]
  have ready : Routed.On (fun i => Physical.cost p w d i ≤ q) v :=
    fun i h => Nat.le_of_not_gt (fun bad => h (hv i bad))
  obtain ⟨eq,supp⟩ := Routed.Atom.apply _ t T (sequence_atom e t T cx q m m₀ z cap xs) v ready
  exact ⟨eq,fun i h => Classical.byContradiction fun hi => (Nat.not_le_of_lt h) (supp i hi)⟩

theorem token_price (a b : ℕ) (xs : List (Action p w d)) :
    (tokens (sequence a b q m z cap xs)).length ≤
      (3*outerWidth a (inner p w b q H k)+6)*(xs.length * bound p w+1) :=
  (tokens_le _).trans (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (sequence_price a b q m z cap xs 0).1))

theorem tokens_poly (p : Profile) {fetched addr work cells depth scratch count : ℕ → ℕ}
    (hf : Poly fetched) (ha : Poly addr) (hw : Poly work) (hq : Poly cells)
    (hd : Poly depth) (hk : Poly scratch) (hc : Poly count) :
    Poly (fun i =>
      (3*outerWidth (fetched i) (inner p (work i) (addr i) (cells i) (depth i) (scratch i))+6)*
        (count i * bound p (work i)+1)) := by
  obtain ⟨time,space⟩ := sequence_poly p hf ha hw hq hd hk hc
  have width : Poly (fun i => outerWidth (fetched i)
      (inner p (work i) (addr i) (cells i) (depth i) (scratch i))) :=
    space.of_le (fun _ => by unfold spaceBill; omega)
  exact (((Poly.const 3).mul width).add (Poly.const 6)).mul time

end
end Frodo.Security.SeedOnly.UniformGate.Placement
