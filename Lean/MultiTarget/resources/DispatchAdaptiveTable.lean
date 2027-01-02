import DispatchAdaptiveSlice
import DispatchAdaptiveCount
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Routed.Joint Physical.HeaderGate
open QuantumChallengeCell RewindAmplify SparseDB
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
variable {u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

section
variable {S I J : Type} [Fintype J]

theorem initial_count (m k : ℕ) (G : S → I → ℕ → J → Bool)
    (blank : ∀ s x j, m ≤ j → ∀ a, G s x j a = false) :
    Covers (fun s x (i : Fin m × J) => G s x i.1.val i.2)
      (fun s x (i : Fin (m+k) × J) => G s x i.1.val i.2) := by
  intro f
  unfold count
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd]
  refine ⟨Nat.le_add_right _ _,fun nf => ?_⟩
  have ne (i : Fin k) (a : J) : (fun s x => G s x (m+i.val) a) ≠ f := by
    rintro rfl
    exact nf (fun s x y => by simp [blank s _ _ (Nat.le_add_right m i.val)])
  simp [ne]

theorem count_reindex {L : Type} [Fintype L] (e : J ≃ L)
    (a : S → I → J → Bool) (f : S → I → Bool) :
    count (fun s x l => a s x (e.symm l)) f = count a f := by
  unfold count
  rw [← Equiv.sum_comp e]
  simp

theorem extra_count (f : S → I → Bool) (x : I → Bits 1) (v : S → Bits (w+1)) :
    count (fun (_ : S) i => x i) f ≤ count (fun s i => extra (v s) (x i)) f ∧
    (¬ quiet f → count (fun s i => extra (v s) (x i)) f ≤ count (fun (_ : S) i => x i) f) := by
  unfold count
  rw [Fin.sum_univ_one,Fin.sum_univ_succ]
  simp only [extra,Fin.succ_ne_zero,ite_true,ite_false]
  refine ⟨Nat.le_add_right _ _,fun nf => ?_⟩
  have ne (i : Fin w) : (fun s (_ : I) => v s i.succ) ≠ f := by
    rintro rfl; exact nf (fun _ _ _ => rfl)
  simp [ne]
end

open Physical QuantumSparseStorage.SlotGates
abbrev N (p : Profile) := Fintype.card (Derive p)
abbrev SeedSlot (p : Profile) := QuantumSparseStorage.SlotGates.Slot (addressWidth p) (8*p.seedSEBytes)

def line (x : Physical.Base p 0) (n : ℕ) : SeedSlot p → Bool :=
  QuantumSparseStorage.SlotGates.row (canonical p) (SparseDB.code (SparseDB.seedBits p))
    (QuantumSparseStorage.encode x.2.2).val[n]?

theorem line_empty (x : Physical.Base p 0) (n : ℕ) (h : N p + 2 ≤ n) (a : SeedSlot p) :
    line x n a = false := by
  have len : (QuantumSparseStorage.encode x.2.2).val.length ≤ n := by
    change (QuantumSparseStorage.rows x.2.2).length ≤ n
    rw [QuantumSparseStorage.rows_length]
    exact (Finset.card_le_univ _).trans ((Nat.le_add_right _ 2).trans h)
  rw [line,List.getElem?_eq_none len]
  rcases a with _|(_|_) <;> rfl

def tab (n : ℕ) (x : Physical.Base p 0) : Bits (tableWidth p (addressWidth p) n) :=
  fun j => rowBank (canonical p) n x.2.2 ((tableIndex n _ _).symm j)

theorem table_count {S : Type} (q : ℕ) :
    Covers (fun (_ : S) x => tab (p:=p) (N p) x) (fun (_ : S) x => tab (p:=p) (2*(q+q) + N p) x) := by
  let G := fun (_ : S) (x : Physical.Base p 0) => line x
  have initial : Covers (fun s x (i : Fin (N p+2) × SeedSlot p) => G s x i.1.val i.2)
      (fun s x (i : Fin (2*(q+q)+N p+2) × SeedSlot p) => G s x i.1.val i.2) := by
    rw [show 2*(q+q)+N p+2 = N p+2+2*(q+q) by omega]
    exact initial_count _ _ G (fun _ x => line_empty x)
  have reindex (n : ℕ) (f : S → Physical.Base p 0 → Bool) :
      count (fun (_ : S) x => tab (p:=p) n x) f =
      count (fun s x (i : Fin (n+2) × SeedSlot p) => G s x i.1.val i.2) f :=
    count_reindex (tableIndex n (addressWidth p) (8*p.seedSEBytes))
      (fun s x i => G s x i.1.val i.2) f
  intro f
  rw [reindex,reindex]
  exact initial f

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed
