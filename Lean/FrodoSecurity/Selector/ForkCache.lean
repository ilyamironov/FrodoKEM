import Selector.CacheUnitary
import SecurityProofs.Quantum.ExtractDatabase
import SecurityProofs.Quantum.Qrom

/-!
The finite first-match predicate here uses the fork's extraction function.
Its recorded operation is one table-independent permutation of the
extended workspace. The accepted subset acts only on logical registers.
-/
namespace GHS25.Selector.Cache
open GHS25.Selector.Multiplex
open Frodo.Security
open scoped Classical
noncomputable section

section Extraction

variable {X R V J O Y : Type} [LinearOrder X] [Fintype X] [Fintype R]

/-- An arbitrary public test on an occupied address and its expanded seed. -/
def criterion (tag : X → R → V → Y) (t : Y) (x : X) (r : R) (v : V) : Bool :=
  decide (tag x r v = t)

theorem fork_hit (T : R → V) (tag : X → R → V → Y) (t : Y) (d : DB X R) :
    cacheHit (criterion tag t) d (expansion T d) =
      QuantumExtract.extraction (QuantumExtract.fiber (fun x r => tag x r (T r)) t) d := by
  rw [cacheHit_eq]
  unfold trueHit QuantumExtract.extraction
  apply congrArg least
  apply Finset.filter_congr
  intro x _
  cases d x <;> simp [QuantumExtract.inFiber, QuantumExtract.fiber, criterion]

/-- j is the control record. The target or the response permutation can depend
on j, including an inactive branch which chooses the identity. -/
def cacheRecord (tag : J → X → R → V → Y) (t : J → Y)
    (out : J → Option X → Equiv.Perm O) : Equiv.Perm (Basis X R V (J × O)) where
  toFun := fun ⟨c,⟨j,o⟩,d⟩ =>
    (c,(j,out j (cacheHit (criterion (tag j) (t j)) d c) o),d)
  invFun := fun ⟨c,⟨j,o⟩,d⟩ =>
    (c,(j,(out j (cacheHit (criterion (tag j) (t j)) d c)).symm o),d)
  left_inv := by rintro ⟨c,⟨j,o⟩,d⟩; simp
  right_inv := by rintro ⟨c,⟨j,o⟩,d⟩; simp

def logicalRecord (T : R → V) (tag : J → X → R → V → Y) (t : J → Y)
    (out : J → Option X → Equiv.Perm O) : Equiv.Perm ((J × O) × DB X R) where
  toFun := fun ⟨⟨j,o⟩,d⟩ =>
    ((j,out j (QuantumExtract.extraction
      (QuantumExtract.fiber (fun x r => tag j x r (T r)) (t j)) d) o),d)
  invFun := fun ⟨⟨j,o⟩,d⟩ =>
    ((j,(out j (QuantumExtract.extraction
      (QuantumExtract.fiber (fun x r => tag j x r (T r)) (t j)) d)).symm o),d)
  left_inv := by rintro ⟨⟨j,o⟩,d⟩; simp
  right_inv := by rintro ⟨⟨j,o⟩,d⟩; simp

variable [Fintype V] [Fintype J] [Fintype O]

def recordGate (tag : J → X → R → V → Y) (t : J → Y)
    (out : J → Option X → Equiv.Perm O) : Unitary (Basis X R V (J × O)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cacheRecord tag t out)

def logicalGate (T : R → V) (tag : J → X → R → V → Y) (t : J → Y)
    (out : J → Option X → Equiv.Perm O) : Unitary ((J × O) × DB X R) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (logicalRecord T tag t out)

/-- Any number of coherent extractions between reads reuses the cache. -/
theorem record_correct (T : R → V) (tag : J → X → R → V → Y) (t : J → Y)
    (out : J → Option X → Equiv.Perm O)
    (v : State ((J × O) × DB X R)) :
    recordGate tag t out (encoded T v) = encoded T (logicalGate T tag t out v) := by
  ext ⟨c,⟨j,o⟩,d⟩
  change encoded T v (c,(j,(out j (cacheHit (criterion (tag j) (t j)) d c)).symm o),d) = _
  by_cases h : c = expansion T d
  · subst c
    rw [fork_hit]
    rfl
  · simp [encoded_apply, embed, h]

theorem record_budget (K : Type) (tag : J → X → R → V → Y) (t : J → Y)
    (out : J → Option X → Equiv.Perm O) :
    Budget.Monitor K R V (fun _ => recordGate tag t out) 0 0 :=
  Budget.Monitor.publicGate _

end Extraction

section Mass

variable {X R V Z : Type} [Fintype Z] [Fintype (DB X R)] [Fintype (DB X V)]

theorem fork_mass (T : R → V) (v : State (Z × DB X R))
    (E : Finset (Z × DB X R)) :
    QROM.acceptMass (Finset.univ ×ˢ E) (encoded T v) = QROM.acceptMass E v := by
  rw [QROM.acceptMass, QROM.acceptMass, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  rintro ⟨z,d⟩ _
  exact marginal (fun a : ℂ => ‖a‖ ^ 2) (by simp) T (fun w b => v (w,b)) z d

end Mass
end
end GHS25.Selector.Cache
