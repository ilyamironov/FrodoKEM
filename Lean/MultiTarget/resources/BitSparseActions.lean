import BitSparseLayout
import RouteEmbedRun

/-! # Direct commands and observations without loading an oracle table

These emitted operations work even on the larger support inside a post
pass. The code does not depend on either oracle completion. One explicit
expansion instruction yields exactly one shared-port request.
-/
namespace Frodo.Security.SeedOnly.UniformGate.BitSparse
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical Physical.RoutedGate PrivateCoins
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 270000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 550
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d : ℕ}

def scratch (le : entryWidth p w + 3 ≤ k) : HeaderGate.Scratch (entryWidth p w) k :=
  ⟨Fin.castLE le,fun _ _ h => Fin.ext (congrArg (fun i : Fin k => i.val) h)⟩

variable (q : ℕ) (m : HeaderGate.Scratch (entryWidth p w) k) (le : d ≤ 2*q)

def opcode (g : Action p w d) : Routed.Ops p (width p w q k) :=
  RoutedGate.emit (addressWidth p) (2*(q+q)) m (emptyEntry p w) le g

def commands (xs : List (Action p w d)) : Routed.Ops p (width p w q k) :=
  xs.flatMap (opcode q m le)

theorem calls (xs : List (Action p w d)) (v x : ℕ) :
    (block (commands q m le xs)).weighted v x 0 = (xs.map Placement.expansions).sum * x := by
  induction xs with
  | nil => change 0 = 0*x; simp
  | cons g l ih =>
    rw [commands,List.flatMap_cons,← commands,Placement.cat_calls,ih,
      List.map_cons,List.sum_cons,Nat.add_mul]
    have h := Placement.action_calls 0 (addressWidth p) (2*(q+q)) m (emptyEntry p w) le g v x
    erw [Placement.action,Placement.outer_weighted] at h
    exact congrArg (· + _) h

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
section
open Physical.HistoryGate Source.Adaptive.Observation
attribute [local irreducible] HistoryGate.stream

private theorem save_for {a H : ℕ} (t : Tape p) (T : Table p)
    (cx : Address (Derive p) a) (q : ℕ)
    (m : HeaderGate.Scratch (entryWidth p w) k) (m₀ : Field p) (z : Entry p w)
    (out : Bool → Entry p w) (target : Fin (Source.Translate.width p w)) (i : Fin d)
    (cap : d ≤ H) (r : ℕ) :
    Routed.Atom (w:=Source.Translate.width p w + extra p w a q H k)
      (Physical.layout cx q H k m₀ z cap) t T (fun x => Physical.cost p w d x ≤ r) (fun x => Physical.cost p w d x ≤ r)
      ((save (observed out target) d i).eval z)
      (stream a q m z out target (Fin.castLE cap i)) := by
  let f := observed out target
  rw [save_eval]
  refine Record.perm_columns (Physical.layout cx q H k m₀ z cap) (fun x => Physical.cost p w d x ≤ r)
    (savePerm z f d i) ?_ (Assembly.gate t T (block (stream a q m z out target (Fin.castLE cap i))))
    (Physical.label cx q H k m₀ z) rfl ?_
  · intro x hx
    unfold Physical.cost SparseDB.recordWeight
    rw [Function.comp_apply,save_visible]
    exact hx
  · intro x ψ
    exact HistoryGate.pull t T cx q m m₀ z out target (Fin.castLE cap i) x (savePerm z f d i x)
      (save_visible z f d i x) (save_history z f d i x)
      (fun j hj => save_other z f d i x j (fun e => hj (Fin.ext e))) ψ

end

variable (cx : Address (Derive p) (addressWidth p)) (h : Tape p) (T : Table p)

/-- The read and write commands never change the database. This fact
also holds when the lower frame contains the extra occupied slot. -/
theorem one (g : Action p w d) (r : ℕ) :
    Routed.Atom (w:=width p w q k) (frame cx w q k le) h T
      (fun y => Physical.cost p w d y ≤ r) (fun y => Physical.cost p w d y ≤ r)
      ((RoutedGate.inst T g).eval (emptyEntry p w))
      (RoutedGate.emit (addressWidth p) (2*(q+q)) m (emptyEntry p w) le g) := by
  let m₀ := Classical.arbitrary (Field p)
  let z := emptyEntry p w
  let B := 2*(q+q)
  let C := frame cx w q k le
  cases g with
  | nop => exact fun y hy => ⟨rfl,Routed.single_on y hy⟩
  | cmd g =>
    let a := RoutedGate.shared p w m
    let u := CommandGate.work T g d
    intro x hx
    constructor
    · let b := CommandGate.suffix cx B (2*q) k m₀ z x
      have free : HeaderGate.clean (CommandGate.bank p w (addressWidth p) B (2*q) a) b :=
        CommandGate.bank_clean a _ _ _ _
      have eq := CommandGate.pack_column C
        (CommandGate.replace d x) (HeaderGate.route b)
        (CommandGate.replace_injective x) (HeaderGate.route_injective p w b)
        (CommandGate.route_label cx B m₀ z (2*q) k x) (HeaderGate.meaning T g) u
        (Assembly.gate h T (block (HeaderGate.lower
          (CommandGate.bank p w (addressWidth p) B (2*q) a) g)))
        (CommandGate.replace_along x (HeaderGate.meaning T g)) (HeaderGate.lower_ok _ h T b free g)
        (Control.visible _ _ d x).2.1
      rw [CommandGate.replace_self] at eq
      exact eq
    · intro j hj
      by_contra bad
      apply hj
      refine (CommandGate.support T g d).go r _ ?_ j (Nat.lt_of_not_ge bad)
      intro l hl
      have ne : l ≠ x := by intro e; subst l; omega
      simp [ne]
  | save out target i => exact save_for h T cx B m m₀ z out target i le r

theorem atom (xs : List (Action p w d)) (r : ℕ) :
    Routed.Atom (w:=width p w q k) (frame cx w q k le) h T
      (fun y => Physical.cost p w d y ≤ r) (fun y => Physical.cost p w d y ≤ r)
      (Placement.total T (emptyEntry p w) xs) (commands q m le xs) := by
  induction xs with
  | nil => exact fun y hy => ⟨rfl,Routed.single_on y hy⟩
  | cons x xs ih =>
    rw [Placement.total,commands,List.flatMap_cons]
    exact Placement.cat_atom _ h T (one q m le cx h T x r) ih

theorem parsed (xs : List (Action p w d)) (v : State (Label p w d))
    (hv : SparseDB.Within (Physical.cost p w d) (2*(q+q)+1) v) :
    let L := frame cx w q k le
    let U := Placement.total T (emptyEntry p w) xs
    gate h T (parse (width p w q k) (Placement.tokens (commands q m le xs))).boot (L.pack v) =
      L.pack (U v) ∧ SparseDB.Within (Physical.cost p w d) (2*(q+q)+1) (U v) := by
  dsimp only
  rw [Placement.parsed]
  have ready : Routed.On (fun i => Physical.cost p w d i ≤ 2*(q+q)+1) v :=
    fun i e => Nat.le_of_not_gt (fun bad => e (hv i bad))
  obtain ⟨eq,supp⟩ := Routed.Atom.apply _ h T (atom q m le cx h T xs _) v ready
  exact ⟨eq,fun i e => Classical.byContradiction fun hi => (Nat.not_le_of_lt e) (supp i hi)⟩

theorem price (xs : List (Action p w d)) (tariff : ℕ) :
    (commands q m le xs).length ≤ xs.length * RoutedGate.bound p w ∧
      blockPhysical tariff (commands q m le xs) ≤ xs.length * RoutedGate.bound p w + 1 := by
  induction xs with
  | nil => simp [commands,blockPhysical]
  | cons g xs ih =>
    obtain ⟨al,ac⟩ := RoutedGate.price (addressWidth p) (2*(q+q)) m (emptyEntry p w) le g tariff
    obtain ⟨ll,lc⟩ := ih
    rw [commands,List.flatMap_cons,← commands,List.length_append,List.length_cons,
      Nat.succ_mul,Nat.add_comm (xs.length * _)]
    refine ⟨Nat.add_le_add al ll,?_⟩
    rw [blockPhysical,List.map_append,List.sum_append,Nat.add_assoc,Nat.add_assoc (RoutedGate.bound p w)]
    exact Nat.add_le_add ((Nat.le_succ _).trans ac) lc

/-- Three separate charges: serialized tokens, local primitives including
unit-priced expansions, and work space including scratch for header gates. -/
theorem priced (xs : List (Action p w d)) (tariff : ℕ) :
    let l := commands q m le xs
    let b := RoutedGate.bound p w
    (Placement.tokens l).length ≤ (3*width p w q k+6)*(xs.length*b+1) ∧
    blockPhysical tariff l ≤ xs.length*b+1 ∧
    portWidth p + (width p w q k + 1) + (l.map Placement.primitiveScratch).foldr max 0 ≤
      bitCount (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) (rowBits p)
        (Figure5LimitedEncoding.bits p) w q k + (portWidth p + 1) := by
  intro l b
  obtain ⟨size,run⟩ := price q m le xs tariff
  refine ⟨(Placement.tokens_le _).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ size)),run,?_⟩
  rw [allocated_bits]
  apply Nat.add_le_add_left
  generalize l = ys
  induction ys with
  | nil => exact Nat.zero_le _
  | cons g gs ih => exact max_le (Placement.primitive_bound g) ih

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse
