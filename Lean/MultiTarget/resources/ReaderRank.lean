import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-! Shared traversal order for emitted gates and their readers.
A sum assigns consecutive ranges to constructors. In a product the
second coordinate varies fastest. No instance enumerates an arbitrary
finite type by choice. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
noncomputable section

class Rank (A : Type) [Fintype A] where
  number : Fin (Fintype.card A) ≃ A

namespace Rank
variable {A B : Type} [Fintype A] [Fintype B]

def enum (A : Type) [Fintype A] [Rank A] : Fin (Fintype.card A) ≃ A := number

@[instance_reducible] def fromEquiv {n : ℕ} (e : Fin n ≃ A) : Rank A :=
  ⟨(finCongr ((Fintype.card_congr e).symm.trans (Fintype.card_fin _))).trans e⟩

@[instance_reducible] def transport [Rank A] (e : A ≃ B) : Rank B :=
  fromEquiv ((enum A).trans e)

instance (priority := high) fin (n : ℕ) : Rank (Fin n) := fromEquiv (Equiv.refl _)
instance (priority := high) unit : Rank Unit := fromEquiv finOneEquiv
instance (priority := high) bool : Rank Bool := fromEquiv finTwoEquiv

variable [Rank A] [Rank B]

instance (priority := high) sum : Rank (A ⊕ B) :=
  fromEquiv (finSumFinEquiv.symm.trans (Equiv.sumCongr (enum A) (enum B)))

instance (priority := high) product : Rank (A × B) :=
  fromEquiv (finProdFinEquiv.symm.trans (Equiv.prodCongr (enum A) (enum B)))

instance (priority := high) operands : Rank (Σ _ : A, B) :=
  transport (Equiv.sigmaEquivProd A B).symm

instance (priority := high) optional : Rank (Option A) :=
  fromEquiv ((finSuccEquiv _).trans (Equiv.optionCongr (enum A)))

instance (priority := high) functions [DecidableEq A] : Rank (A → B) :=
  fromEquiv (finFunctionFinEquiv.symm.trans ((enum A).arrowCongr (enum B)))

def ordered (A : Type) [Fintype A] [Rank A] := List.ofFn (enum A)

@[simp] theorem length_ordered (A : Type) [Fintype A] [Rank A] :
    (ordered A).length = Fintype.card A := List.length_ofFn

@[simp] theorem mem_ordered (x : A) : x ∈ ordered A :=
  List.mem_ofFn.mpr ((enum A).surjective x)

@[simp] theorem nodup_ordered (A : Type) [Fintype A] [Rank A] : (ordered A).Nodup :=
  List.nodup_ofFn.mpr (enum A).injective

/-- Natural-number address in the very same order used by `ordered`. -/
def position (x : A) : ℕ := ((enum A).symm x).val

theorem position_lt (x : A) : position x < Fintype.card A := ((enum A).symm x).isLt

@[simp] theorem position_enum (i : Fin (Fintype.card A)) :
    position (enum A i) = i.val := by simp [position]

@[simp] theorem get_ordered_position (x : A) :
    (ordered A)[position x]? = some x := by
  have hx : position x < (ordered A).length := by simpa using position_lt x
  rw [List.getElem?_eq_getElem hx]
  simp [ordered, position]

@[simp] theorem position_fin {n : ℕ} (x : Fin n) : position x = x.val := rfl
@[simp] theorem position_unit (x : Unit) : position x = 0 := rfl
@[simp] theorem position_false : position false = 0 := rfl
@[simp] theorem position_true : position true = 1 := rfl

@[simp] theorem position_inl (x : A) :
    position (Sum.inl x : A ⊕ B) = position x := rfl

@[simp] theorem position_inr (y : B) :
    position (Sum.inr y : A ⊕ B) = Fintype.card A + position y := rfl

@[simp] theorem position_pair (x : A) (y : B) :
    position (x,y) = position y + Fintype.card B * position x := rfl

@[simp] theorem position_sigma (x : A) (y : B) :
    position (⟨x,y⟩ : Σ _ : A, B) = position y + Fintype.card B * position x := rfl

@[simp] theorem position_none : position (none : Option A) = 0 := rfl

@[simp] theorem position_some (x : A) : position (some x) = position x + 1 := rfl

omit [Rank B] in
theorem position_transport (e : A ≃ B) (y : B) :
    @position B _ (transport e) y = position (e.symm y) := rfl

theorem position_functions [DecidableEq A] (f : A → B) :
    position f = ∑ i : Fin (Fintype.card A),
      position (f (enum A i)) * Fintype.card B ^ i.val :=
  finFunctionFinEquiv_apply ((enum B).symm ∘ f ∘ enum A)

end Rank
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
