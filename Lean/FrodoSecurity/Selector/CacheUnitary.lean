import Selector.Cache
import Selector.Budget

/-!
A physical realization of the cache on finite complex Euclidean space.
The address map can include a fixed tag, so the table supplying cached
values may be a subtable of the adversary's full XOF.
-/
namespace GHS25.Selector.Cache
open GHS25.Selector.Multiplex
open scoped Classical
noncomputable section

variable {A X R V Z : Type} [DecidableEq X] [Fintype Z]
  [Fintype (DB X R)] [Fintype (DB X V)]

abbrev Basis (X R V Z : Type) := DB X V × (Z × DB X R)

def togglePerm (T : R → V) (P : Port X R Z) : Equiv.Perm (Basis X R V Z) where
  toFun := fun ⟨c,z,d⟩ => (toggle T d (P.addr z) c,z,d)
  invFun := fun ⟨c,z,d⟩ => (toggle T d (P.addr z) c,z,d)
  left_inv := by rintro ⟨c,z,d⟩; simp
  right_inv := by rintro ⟨c,z,d⟩; simp

def lookupU (T : R → V) (P : Port X R Z) : Unitary (Basis X R V Z) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (togglePerm T P)

theorem lookupU_apply (T : R → V) (P : Port X R Z)
    (v : State (Basis X R V Z)) (c : DB X V) (z : Z) (d : DB X R) :
    lookupU T P v (c,z,d) = v (toggle T d (P.addr z) c,z,d) := rfl

theorem lookupU_symm (T : R → V) (P : Port X R Z) :
    (lookupU T P).symm = lookupU T P := by
  apply LinearIsometryEquiv.ext
  intro v
  apply (lookupU T P).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext ⟨c,z,d⟩
  rw [lookupU_apply, lookupU_apply, toggle_twice]

variable [Nonempty R] (tag : R → A) (P : Port X R Z)

def address (i : Basis X R V Z) : A :=
  tag ((i.2.2 (P.addr i.2.1)).getD (Classical.arbitrary R))

theorem address_local :
    localAt (fun T : A → V => lookupU (T ∘ tag) P) (address tag P) := by
  intro T T' v h
  have locality := lookup_local (T ∘ tag) (T' ∘ tag) P
    (fun z d c => v (c,z,d)) (fun z d c nz => h (c,z,d) nz)
  ext ⟨c,z,d⟩
  exact congrFun (congrFun (congrFun locality z) d) c

theorem inverse_local :
    localAt (fun T : A → V => (lookupU (T ∘ tag) P).symm) (address tag P) := by
  simp_rw [lookupU_symm]
  exact address_local tag P

theorem lookup_cost :
    Reversible (fun T : A → V => lookupU (T ∘ tag) P) 1 :=
  Reversible.one (address_local tag P) (inverse_local tag P)

/-- Public G acts identically on all slices of the auxiliary cache. -/
def publicG (V : Type) [Fintype (DB X V)] (U : Unitary (Z × DB X R)) :
    Unitary (Basis X R V Z) := block (fun _ => U)

def cachedGate (T : A → V) (U : Unitary (Z × DB X R)) : Unitary (Basis X R V Z) :=
  ((lookupU (T ∘ tag) P).trans (publicG V U)).trans (lookupU (T ∘ tag) P)

def initialGate (T : A → V) (U : Unitary (Z × DB X R)) : Unitary (Basis X R V Z) :=
  (publicG V U).trans (lookupU (T ∘ tag) P)

theorem cachedGate_cost (U : Unitary (Z × DB X R)) :
    Reversible (fun T : A → V => cachedGate tag P T U) 2 :=
  ((lookup_cost tag P).append (Reversible.constant (publicG V U))).append (lookup_cost tag P)

theorem initialGate_cost (U : Unitary (Z × DB X R)) :
    Reversible (fun T : A → V => initialGate tag P T U) 1 :=
  (Reversible.constant (publicG V U)).append (lookup_cost tag P)

def encryptionLookup (K V : Type) [Fintype (DB X V)] :
    Budget.Oracle (fun T : Budget.Table K R V => lookupU (T ∘ Sum.inr) P) where
  addr := address Sum.inr P
  back := address Sum.inr P
  fwd := address_local Sum.inr P
  rev := inverse_local Sum.inr P

/-- This pair of addressed gates witnesses the read constructor of Monitor. -/
theorem cachedGate_monitor (K : Type) (U : Unitary (Z × DB X R)) :
    Budget.Monitor K R V (fun T => cachedGate Sum.inr P T U) 0 1 :=
  Budget.Monitor.read (encryptionLookup P K V) (publicG V U)

/-- Append the unique cache corresponding to each logical database. -/
def encoded (T : R → V) (v : State (Z × DB X R)) : State (Basis X R V Z) :=
  (WithLp.equiv 2 _).symm fun ⟨c,z,d⟩ => embed T (fun w b => v (w,b)) z d c

omit [DecidableEq X] [Nonempty R] in
theorem encoded_apply (T : R → V) (v : State (Z × DB X R)) (c : DB X V)
    (z : Z) (d : DB X R) :
    encoded T v (c,z,d) = embed T (fun w b => v (w,b)) z d c := rfl

omit [DecidableEq X] [Nonempty R] in
theorem publicG_apply (U : Unitary (Z × DB X R)) (v : State (Basis X R V Z))
    (c : DB X V) (z : Z) (d : DB X R) :
    publicG V U v (c,z,d) = U (row v c) (z,d) :=
  congrArg (fun s : State (Z × DB X R) => s (z,d))
    (row_block (fun _ : DB X V => U) v c)

section
variable [Fintype R] (M : Option R → Option R → ℂ)
  (U : Unitary (Z × DB X R))
  (formula : ∀ v : State (Z × DB X R), ∀ z d,
    U v (z,d) = readG P M (fun w b => v (w,b)) z d)

omit [Nonempty R] in
include formula in
theorem cachedGate_correct (T : A → V) (v : State (Z × DB X R)) :
    cachedGate tag P T U (encoded (T ∘ tag) v) =
      encoded (T ∘ tag) (U v) := by
  ext ⟨c,z,d⟩
  simp only [cachedGate, LinearIsometryEquiv.trans_apply, lookupU_apply, publicG_apply,
    formula, encoded_apply]
  exact congrFun (congrFun (congrFun (intertwine (T ∘ tag) P M
    (fun w b => v (w,b))) z) d) c

omit [Nonempty R] in
include formula in
theorem initialGate_correct (T : A → V) (v : State (Z × DB X R))
    (vacant : ∀ z d, v (z,d) ≠ 0 → d (P.addr z) = none) :
    initialGate tag P T U (encoded (T ∘ tag) v) =
      encoded (T ∘ tag) (U v) := by
  ext ⟨c,z,d⟩
  simp only [initialGate, LinearIsometryEquiv.trans_apply, lookupU_apply, publicG_apply,
    formula, encoded_apply]
  exact congrFun (congrFun (congrFun (first (T ∘ tag) P M
    (fun w b => v (w,b)) vacant) z) d) c

end

end
end GHS25.Selector.Cache
