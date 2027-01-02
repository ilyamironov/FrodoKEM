import WideReadBoard

/-! Concrete register layout. Only the input register is nonzero at entry.
The digest loader consumes its own blank header. -/
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

open Hardware

namespace Board
variable {q : ℕ}

abbrev width (p : Profile) (w u c q k : ℕ) :=
  Shadow.raw p (span p w q k) + (Shadow.fields p u + tailWidth p w u c q)

def src (c : ℕ) : domain p w u q k → Fin (width p w u c q k+1)
  | .inl i => Fin.castAdd (Shadow.fields p u+(tailWidth p w u c q+1)) i
  | .inr j => Fin.natAdd (Shadow.raw p (span p w q k)) (Fin.castAdd (tailWidth p w u c q+1) j)

def tmp (k : ℕ) (i : Tail p w u c q) : Fin (width p w u c q k + 1) :=
  Fin.natAdd (Shadow.raw p (span p w q k)) (Fin.natAdd (Shadow.fields p u)
    (Fin.castSucc (tailIndex p w u c q i)))

theorem src_lt (c : ℕ) (i : domain p w u q k) :
    (src c i).val < Shadow.raw p (span p w q k) + Shadow.fields p u := by
  cases i <;> simp only [Shadow.fields,src,Fin.val_castAdd,Fin.val_natAdd] <;> omega

theorem tmp_bounds (k : ℕ) (i : Tail p w u c q) :
    Shadow.raw p (span p w q k) + Shadow.fields p u ≤ (tmp k i).val ∧
      (tmp k i).val < width p w u c q k := by
  simp only [tmp,Fin.val_natAdd,Fin.val_castSucc,width]
  omega

def place (p : Profile) (w u c q k : ℕ) :
    Rack p w u c q k (width p w u c q k+1) where
  src := ⟨src c,by
    rintro (i|i) (j|j) h <;> simp only [src] at h
    · have e := congrArg Fin.val h
      exact congrArg Sum.inl (Fin.ext e)
    · exact (Physical.Suffix.ne _ _ h).elim
    · exact (Physical.Suffix.ne _ _ h.symm).elim
    · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))⟩
  dst := ⟨fun _ => Fin.last _,fun _ _ _ => Subsingleton.elim _ _⟩
  tmp := ⟨tmp k,by
    intro i j h
    have e := congrArg Fin.val h
    simp only [tmp,Fin.val_natAdd,Fin.val_castSucc] at e
    apply (tailIndex p w u c q).injective
    exact Fin.ext (by omega)⟩
  apart := by
    intro _ i h
    have eq : (src c i).val = width p w u c q k := congrArg Fin.val h
    have := src_lt c i
    unfold width at eq
    omega
  away := by
    intro i j h
    exact Nat.ne_of_lt (lt_of_lt_of_le (src_lt c i) (tmp_bounds k j).1) (congrArg Fin.val h)
  far := fun _ j h => Nat.ne_of_lt (tmp_bounds k j).2 (congrArg Fin.val h.symm)

variable (w u c q k : ℕ)

def before (x : Register p (span p w q k)) : Register p (width p w u c q k+1) :=
  Fetch.view p (Shadow.raw p (span p w q k)) (Shadow.fields p u+tailWidth p w u c q)
    (binary p (span p w q k) x,initial p _)

theorem injective : Function.Injective (before (p:=p) w u c q k) := by
  intro x y h
  exact (binary p _).injective (congrArg Prod.fst ((Fetch.view p _ _).injective h))

variable {u c} (z : Packet p u c) (h : Tape p) (T : Table p) (x : Register p (span p w q k))

def afterBank : Register p (width p w u c q k+1) :=
  Fetch.view p (Shadow.raw p (span p w q k)) (Shadow.fields p u+tailWidth p w u c q)
    (binary p _ x,Fetch.view p (Shadow.fields p u) (tailWidth p w u c q)
      (bank z.1.keys h T,initial p _))

def loader := BitSparse.Project.onBank (Shadow.raw p (span p w q k))
  (BitRecord.Reply.Digest.Rows.code z.1.keys (tailWidth p w u c q))

theorem loaded :
    Fetch.Pull h T (loader w q k z) (before w u c q k x) (afterBank w q k z h T x) :=
  BitSparse.Project.pull (binary p _ x)
    (BitRecord.Reply.Digest.Rows.loaded z.1.keys h T (tailWidth p w u c q))

theorem inputs : (afterBank w q k z h T x).2 ∘ (place p w u c q k).src =
    Shadow.values x (bank z.1.keys h T) := by
  let r := bank z.1.keys h T
  let o := (initial p (tailWidth p w u c q+1)).2
  funext j
  change concat (binary p _ x,concat (r,o)) (src c j) = _
  cases j with
  | inl i => exact low _ _ i
  | inr i =>
    rw [src,high,low]
    rfl

theorem spare (i : Fin (tailWidth p w u c q + 1)) :
    (afterBank w q k z h T x).2
      (Fin.natAdd (Shadow.raw p (span p w q k)) (Fin.natAdd (Shadow.fields p u) i)) = false := by
  change concat (binary p _ x,concat (bank z.1.keys h T,(initial p (tailWidth p w u c q+1)).2)) _ = _
  rw [high,high]
  rfl

theorem free (i : Tail p w u c q) : (afterBank w q k z h T x).2
    ((place p w u c q k).tmp i) = false := spare _ _ _ _ _ _ _ _

theorem blank : (afterBank w q k z h T x).2 ((place p w u c q k).dst ()) = false :=
  spare w q k z h T x (Fin.last _)

end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead
