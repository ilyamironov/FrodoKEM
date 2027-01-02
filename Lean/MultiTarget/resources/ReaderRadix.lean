import ReaderObsRadix
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch
open scoped Classical
noncomputable section
/-- A sum assigns consecutive ranges to constructors, a product uses
mixed radix. Only the fixed-profile operand alphabets need lookup tables. -/
structure Radix (A : Type) where
  size : ℕ
  read : Fin size ≃ A

namespace Radix
variable {A B : Type}

def fin (n : ℕ) : Radix (Fin n) := ⟨n,Equiv.refl _⟩
def unit : Radix Unit := ⟨1,finOneEquiv⟩
def transport (a : Radix A) (e : A ≃ B) : Radix B := ⟨a.size,a.read.trans e⟩

def sum (a : Radix A) (b : Radix B) : Radix (A ⊕ B) :=
  ⟨a.size + b.size,finSumFinEquiv.symm.trans (Equiv.sumCongr a.read b.read)⟩
def product (a : Radix A) (b : Radix B) : Radix (A × B) :=
  ⟨a.size * b.size,finProdFinEquiv.symm.trans (Equiv.prodCongr a.read b.read)⟩
def operands (a : Radix A) (b : Radix B) : Radix (Σ _ : A, B) :=
  (product a b).transport (Equiv.sigmaEquivProd _ _).symm
def optional (a : Radix A) : Radix (Option A) :=
  ⟨a.size+1,(finSuccEquiv a.size).trans (Equiv.optionCongr a.read)⟩

def index [Fintype A] (a : Radix A) : Fin (Fintype.card A) ≃ A :=
  (finCongr ((Fintype.card_congr a.read).symm.trans (Fintype.card_fin _))).trans a.read
end Radix

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch
