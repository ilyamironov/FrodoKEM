import BitDemand
import BitSparseActions

/-! # Mount a sparse block after a projected launch

The additional bank has exactly one bit per requested location, even if
two requests ask for the same value. The placement is a shift of the
work wires. The header remains shared. The block may itself make queries.
-/
namespace Frodo.Security.SeedOnly.UniformGate.BitSparse.Project
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly RewindAmplify
open Frodo.KEM (Profile)
open MatrixOracle PrivateCoins Physical.Suffix
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a w q k d : ℕ}

def shift (a w : ℕ) : Fin (w+1) ↪ Fin (a+w+1) :=
  ⟨Fin.natAdd a,fun _ _ h => by simpa using h⟩

def pad (s : Bits a) (w : ℕ) : Bits (a+w+1) :=
  @concat a (w+1) (s,fun _ => false)

theorem place (s : Bits a) (x : Register p (w+1)) :
    Placement.put (shift a w) (pad s w) x = Fetch.view p a w (s,x) := by
  apply Placement.put_eq
  · rfl
  · intro i
    exact (high s x.2 i).symm
  · change ∀ j : Fin (a+(w+1)), _ → pad s w j = concat (s,x.2) j
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i _
      exact (low s (fun _ : Fin (w+1) => false) i).trans (low s x.2 i).symm
    · intro i off
      exact (off i rfl).elim

def onBank (a : ℕ) (xs : Routed.Ops p w) : Routed.Ops p (a+w) :=
  Placement.lift (shift a w) xs

theorem pull {h : Tape p} {T : Table p} (s : Bits a) {x y : Register p (w+1)}
    {xs : Routed.Ops p w} (ok : Fetch.Pull h T xs x y) :
    Fetch.Pull h T (onBank a xs) (Fetch.view p a w (s,x)) (Fetch.view p a w (s,y)) := by
  intro v
  let u : State (Register p (w+1)) := WithLp.toLp 2 fun i => v (Placement.put (shift a w) (pad s w) i)
  rw [← place,← place]
  exact (Placement.along h T (shift a w) (pad s w) xs u v (fun _ => rfl) y).trans (ok u)

variable (e : Fin a → Fetch.Location p) (h : Tape p) (T : Table p)
    {I : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}
    (L : Layout wt B (Register p (w+1)))

def layout : Layout wt B (Register p (a+w+1)) where
  label i := Fetch.view p a w (Fetch.bit h T ∘ e,L.label i)
  faithful i j hi hj eq :=
    L.faithful i j hi hj (congrArg Prod.snd ((Fetch.view p a w).injective eq))

theorem atom {R S : I → Prop} {U : Unitary I} {xs : Routed.Ops p w}
    (ok : Routed.Atom L h T R S U xs) :
    Routed.Atom (w:=a+w) (layout e h T L) h T R S U (onBank a xs) :=
  Placement.lift_atom_fixed h T L (layout e h T L) (shift a w) (pad (Fetch.bit h T ∘ e) w)
    ok (fun i => (place _ (L.label i)).symm)

theorem launch (x : I) (hx : L.label x = initial p _) :
    prepared (gate h T (block (Demand.program e w))) (initial p _) =
      (layout e h T L).pack (EuclideanSpace.single x 1) := by
  rw [Layout.single]
  change _ = Loader.vector (Fetch.view p a w (Fetch.bit h T ∘ e,L.label x))
  rw [hx]
  exact (Demand.loaded e w h T).start

def program (xs : Routed.Ops p w) : Routed.Ops p (a+w) :=
  Demand.program e w ++ onBank a xs

theorem parsed {R S : I → Prop} {U : Unitary I} {xs : Routed.Ops p w}
    (ok : Routed.Atom L h T R S U xs) (x : I) (init : L.label x = initial p _) (hx : R x) :
    let script := parse (a+w) (Placement.tokens (program e xs))
    prepared (gate h T script.boot) (initial p _) =
      (layout e h T L).pack (U (EuclideanSpace.single x 1)) ∧
    Routed.On S (U (EuclideanSpace.single x 1)) := by
  dsimp only
  rw [Placement.parsed,program,Physical.HeaderGate.concat_gate]
  change gate h T (block (onBank a xs))
    (prepared (gate h T (block (Demand.program e w))) (initial p _)) = _ ∧ _
  obtain ⟨out,supp⟩ := atom e h T L ok x hx
  exact ⟨(congrArg (gate h T (block (onBank a xs))) (launch e h T L x init)).trans out,supp⟩

theorem calls (xs : Routed.Ops p w) (v x : ℕ) :
    (block (program e xs)).weighted v x 0 =
      2*((Demand.rows e).map (Demand.requestPrice v x)).sum + (block xs).weighted v x 0 := by
  rw [program,Placement.cat_calls,Demand.oracle_bill,onBank,Placement.weighted_lift]

def setup (a port bits tariff : ℕ) :=
  a + a * (2*localRate port+4) + 2*(a*queryWork tariff bits)

theorem priced (xs : Routed.Ops p w) (tariff : ℕ) :
    (Placement.tokens (program e xs)).length ≤ (3*(a+w)+6)*(9*a+xs.length+1) ∧
    blockPhysical tariff (program e xs) ≤
      setup a (portWidth p) (Figure5LimitedEncoding.bits p) tariff + blockPhysical tariff xs := by
  constructor
  · refine (Placement.tokens_le _).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ ?_))
    rw [program,List.length_append,Demand.size,onBank,Placement.length_lift]
    have := Demand.rows_le e
    omega
  · have loading := Demand.limit e w tariff
    have same : blockPhysical tariff (onBank a xs) = blockPhysical tariff xs :=
      Placement.physical_lift _ _ _
    simp only [program,blockPhysical,List.map_append,List.sum_append,setup] at loading same ⊢
    omega

theorem wires (p : Profile) (a w q k : ℕ) :
    portWidth p + (a+width p w q k+1) =
      a + bitCount (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) (rowBits p)
        (Figure5LimitedEncoding.bits p) w q k := by
  rw [← allocated_bits]
  omega

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open Physical Physical.RoutedGate
variable (cx : Address (Derive p) (addressWidth p)) (q : ℕ)
    (m : HeaderGate.Scratch (entryWidth p w) k) (le : d ≤ 2*q)

theorem commands_atom (xs : List (Action p w d)) (r : ℕ) :
    Routed.Atom (w:=a+width p w q k) (layout e h T (frame cx w q k le)) h T
      (fun y => Physical.cost p w d y ≤ r) (fun y => Physical.cost p w d y ≤ r)
      (Placement.total T (emptyEntry p w) xs)
      (onBank a (commands q m le xs)) :=
  atom e h T _ (BitSparse.atom q m le cx h T xs r)

theorem commands_price (xs : List (Action p w d)) (tariff v x : ℕ) :
    let l := program e (commands q m le xs)
    (block l).weighted v x 0 = 2*((Demand.rows e).map (Demand.requestPrice v x)).sum +
      (xs.map Placement.expansions).sum * x ∧
    blockPhysical tariff l ≤ setup a (portWidth p) (Figure5LimitedEncoding.bits p) tariff +
      (xs.length * RoutedGate.bound p w + 1) := by
  intro l
  rw [calls,BitSparse.calls]
  exact ⟨rfl,(priced e _ tariff).2.trans
    (Nat.add_le_add_left (BitSparse.price q m le xs tariff).2 _)⟩

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse.Project
