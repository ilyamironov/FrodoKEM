import UniformAdjoint
import SynthTransportScript

/-! Lower the public program tree and its nested shared circuits into
one gate list. Only the leaves of the given program need local
implementations. Sequence and adjoint are handled by the compiler. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Lower
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open PrivateCoins Physical.HeaderGate
open Frodo.KEM (Profile)
open private run_append from UniformAdjoint
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 7500
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I : Type} [Fintype I] {w : ℕ}

section
variable {A : Type} (leaf : Program p I → A) (join : A → A → A) (adj : A → A)

def foldShared : Shared.Circuit p I → A
  | .fixed u => leaf (.block (.fixed u))
  | @Shared.Circuit.lookup _ _ _ H inst b e enc =>
    leaf (.block (@Shared.Circuit.lookup _ _ _ H inst b e enc))
  | .seq a b => join (foldShared a) (foldShared b)
  | .inverse a => adj (foldShared a)

def fold : Program p I → A
  | .block b => foldShared leaf join adj b
  | @Program.lookup _ _ _ R inst b e enc => leaf (@Program.lookup _ _ _ R inst b e enc)
  | .seq a b => join (fold a) (fold b)
  | .inverse a => adj (fold a)

end

/-- The predicate is evaluated only on the fixed gates, shared requests
and private requests that occur in this specific tree. -/
def AllLeaves (P : Program p I → Prop) (a : Program p I) : Prop := fold P And id a

variable (e : I → Register p (w+1)) (f : Program p I → List (Op p (w+1)))

def code (a : Program p I) : List (Op p (w+1)) := fold f List.append daggerBlock a

def Ready (a : Program p I) : Prop :=
  AllLeaves (fun b => ∀ (h : Tape p) (T : Table p),
    Along e (Assembly.gate h T b) (Assembly.gate h T (block (f b)))) a

theorem code_seq (a b : Program p I) :
    code f (.seq a b) = code f a ++ code f b := rfl

theorem code_inverse (a : Program p I) :
    code f (.inverse a) = daggerBlock (code f a) := rfl

theorem code_shared_seq (a b : Shared.Circuit p I) :
    code f (.block (.seq a b)) = code f (.block a) ++ code f (.block b) := rfl

theorem code_shared_inverse (a : Shared.Circuit p I) :
    code f (.block (.inverse a)) = daggerBlock (code f (.block a)) := rfl

theorem shared_correct (a : Shared.Circuit p I) (ha : Ready e f (.block a))
    (h : Tape p) (T : Table p) :
    Along e (Assembly.gate h T (.block a)) (Assembly.gate h T (block (code f (.block a)))) := by
  induction a with
  | fixed | lookup => exact ha h T
  | seq a b l r =>
    have both : Ready e f (.block a) ∧ Ready e f (.block b) := ha
    rw [code_shared_seq,run_append]
    exact (l both.1).then_gate (r both.2)
  | inverse a ih =>
    rw [code_shared_inverse,dagger_run]
    exact SynthTransport.adjoint (ih ha)

theorem correct (a : Program p I) (ha : Ready e f a) (h : Tape p) (T : Table p) :
    Along e (Assembly.gate h T a) (Assembly.gate h T (block (code f a))) := by
  induction a with
  | block b => exact shared_correct e f b ha h T
  | lookup => exact ha h T
  | seq a b l r =>
    have both : Ready e f a ∧ Ready e f b := ha
    rw [code_seq,run_append]
    exact (l both.1).then_gate (r both.2)
  | inverse a ih =>
    rw [code_inverse,dagger_run]
    exact SynthTransport.adjoint (ih ha)


/-- An additive leaf tariff suffices for any subadditive block measure
that is preserved by reversal and adjoint. -/
def Bounded (meter : List (Op p (w+1)) → ℕ) (v x y : ℕ) (a : Program p I) : Prop :=
  AllLeaves (fun b => meter (f b) ≤ b.weighted v x y) a

theorem estimate (a : Program p I) (meter : List (Op p (w+1)) → ℕ)
    (cat : ∀ l r, meter (l ++ r) ≤ meter l + meter r)
    (adj : ∀ l, meter (daggerBlock l) = meter l)
    (v x y : ℕ) (ha : Bounded f meter v x y a) :
    meter (code f a) ≤ a.weighted v x y := by
  induction a with
  | block b =>
    induction b with
    | fixed | lookup => exact ha
    | seq a b l r =>
      have both : Bounded f meter v x y (.block a) ∧ Bounded f meter v x y (.block b) := ha
      rw [code_shared_seq]
      exact (cat _ _).trans (Nat.add_le_add (l both.1) (r both.2))
    | inverse b ih =>
      rw [code_shared_inverse,adj]
      exact ih ha
  | lookup => exact ha
  | seq a b l r =>
    have both : Bounded f meter v x y a ∧ Bounded f meter v x y b := ha
    rw [code_seq]
    exact (cat _ _).trans (Nat.add_le_add (l both.1) (r both.2))
  | inverse a ih =>
    rw [code_inverse,adj]
    exact ih ha

def Priced (q v x y : ℕ) (a : Program p I) := Bounded f (blockPhysical q) v x y a
def Sized (v x y : ℕ) (a : Program p I) := Bounded f List.length v x y a

theorem cost (a : Program p I) (q v x y : ℕ) (ha : Priced f q v x y a) :
    blockPhysical q (code f a) ≤ a.weighted v x y := by
  apply estimate f a (blockPhysical q) _ (dagger_cost q) v x y ha
  intro l r
  simp only [blockPhysical,List.map_append,List.sum_append]
  omega

theorem length (a : Program p I) (v x y : ℕ) (ha : Sized f v x y a) :
    (code f a).length ≤ a.weighted v x y :=
  estimate f a List.length (by intros; rw [List.length_append])
    (by intros; rw [daggerBlock,List.length_map,List.length_reverse]) v x y ha

/-- Charge the empty-block overhead only once, even when several
primitive expansions are empty. -/
theorem cost_once (a : Program p I) (q v x y : ℕ)
    (ha : AllLeaves (fun b => blockPhysical q (f b) ≤ b.weighted v x y + 1) a) :
    blockPhysical q (code f a) ≤ a.weighted v x y + 1 := by
  let work (xs : List (Op p (w+1))) := (xs.map (Op.physical q)).sum
  have add (l r) : work (l ++ r) ≤ work l + work r := by
    simp only [work,List.map_append,List.sum_append,le_refl]
  have adj (l) : work (daggerBlock l) = work l :=
    Nat.add_right_cancel (dagger_cost q l)
  have relax (b : Program p I) :
      (blockPhysical q (f b) ≤ b.weighted v x y + 1) = (work (f b) ≤ b.weighted v x y) :=
    propext Nat.succ_le_succ_iff
  rw [funext relax] at ha
  exact Nat.succ_le_succ (estimate f a work add adj v x y ha)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Lower
