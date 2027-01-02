import DispatchAdaptiveFixed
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

variable {S I J L : Type}
def count [Fintype J] (a : S → I → J → Bool) (f : S → I → Bool) : ℕ :=
  ∑ j : J, if (fun s i => a s i j) = f then 1 else 0

def quiet (f : S → I → Bool) : Prop := ∀ s i j, f s i = f s j

theorem sum_count {m n : ℕ} (a : S → I → Bits m) (b : S → I → Bits n)
    (f : S → I → Bool) :
    count (fun s i => concat (a s i,b s i)) f = count a f + count b f := by
  unfold count
  rw [Fin.sum_univ_add]
  simp only [Physical.Suffix.low,Physical.Suffix.high]

theorem zero_count (m : ℕ) (f : S → I → Bool) :
    count (fun _ _ => (fun _ : Fin m => false)) f =
      if (fun _ _ => false) = f then m else 0 := by
  by_cases e : (fun _ _ => false) = f <;> simp [count,e]

theorem quiet_count [Fintype J] (a : S → J → Bool) (f : S → I → Bool) (h : ¬ quiet f) :
    count (fun s _ => a s) f = 0 := by
  have ne (j : J) : (fun s (_ : I) => a s j) ≠ f := by
    rintro rfl; exact h (fun _ _ _ => rfl)
  simp [count,ne]

abbrev Fiber (a : S → I → J → Bool) (f : S → I → Bool) :=
  {j : J // (fun s i => a s i j) = f}

theorem fiber_card [Fintype J] (a : S → I → J → Bool) (f : S → I → Bool) :
    Fintype.card (Fiber a f) = count a f := by
  simp [Fiber,Fintype.card_subtype,count]

def Covers [Fintype J] [Fintype L] (a : S → I → J → Bool) (b : S → I → L → Bool) :=
  ∀ f, count a f ≤ count b f ∧ (¬ quiet f → count b f ≤ count a f)

/-- A map independent of the spectator and input assignments. The extra
target wires may contain arbitrary data determined by the spectators. -/
structure Wiring {m n : ℕ} (a : S → I → Bits m) (b : S → I → Bits n) where
  idx : Fin m ↪ Fin n
  read : ∀ s x j, b s x (idx j) = a s x j
  outside : ∀ s x y j, (∀ i, idx i ≠ j) → b s x j = b s y j

structure Spare {m n : ℕ} (r : ℕ) (a : S → I → Bits m) (b : S → I → Bits n)
    extends Wiring a b where
  free : Fin r ↪ Fin n
  blank : ∀ s x j, b s x (free j) = false
  fresh : ∀ i j, idx i ≠ free j

section
open Physical.Suffix (low high ne)
variable {m n r t l : ℕ} {a : S → I → Bits m} {b : S → I → Bits n}
    {c : S → I → Bits r} {d : S → I → Bits t}

def Wiring.same (a : S → I → Bits m) : Wiring a a :=
  ⟨Function.Embedding.refl _,fun _ _ _ => rfl,fun _ _ _ i h => (h i rfl).elim⟩

def glue (a : Fin m ↪ Fin n) (b : Fin r ↪ Fin n) (apart : ∀ i j, a i ≠ b j) :
    Fin (m+r) ↪ Fin n where
  toFun := Fin.addCases a b
  inj' := by
    intro i
    refine Fin.addCases ?_ ?_ i <;> intro j k <;> refine Fin.addCases ?_ ?_ k <;>
      intro u <;> simp [a.injective.eq_iff,b.injective.eq_iff,apart,fun i j => (apart i j).symm]

def pairIndex (f : Fin m ↪ Fin n) (g : Fin r ↪ Fin t) : Fin (m+r) ↪ Fin (n+t) :=
  glue ⟨fun i => Fin.castAdd t (f i),fun i j eq => f.injective (by simpa using eq)⟩
    ⟨fun i => Fin.natAdd n (g i),fun i j eq => g.injective (by simpa using eq)⟩
    (fun _ _ => ne _ _)

theorem glue_low (a : Fin m ↪ Fin n) (b : Fin r ↪ Fin n) (apart) (i : Fin m) :
    glue a b apart (Fin.castAdd r i) = a i := by
  change Fin.addCases (motive:=fun _ => Fin n) a b (Fin.castAdd r i) = a i
  simp

theorem glue_high (a : Fin m ↪ Fin n) (b : Fin r ↪ Fin n) (apart) (i : Fin r) :
    glue a b apart (Fin.natAdd m i) = b i := by
  change Fin.addCases (motive:=fun _ => Fin n) a b (Fin.natAdd m i) = b i
  simp

@[simp] theorem pair_low (x : Fin m ↪ Fin n) (y : Fin r ↪ Fin t) (i : Fin m) :
    pairIndex x y (Fin.castAdd r i) = Fin.castAdd t (x i) := by
  unfold pairIndex
  rw [glue_low]; rfl

@[simp] theorem pair_high (x : Fin m ↪ Fin n) (y : Fin r ↪ Fin t) (j : Fin r) :
    pairIndex x y (Fin.natAdd m j) = Fin.natAdd n (y j) := by
  unfold pairIndex
  rw [glue_high]; rfl

def Wiring.join (x : Wiring a b) (y : Wiring c d) :
    Wiring (fun s i => concat (a s i,c s i)) (fun s i => concat (b s i,d s i)) where
  idx := pairIndex x.idx y.idx
  read s i j := by
    refine Fin.addCases ?_ ?_ j <;> intro k <;>
      simp [low,high,x.read,y.read]
  outside s i i' j := by
    refine Fin.addCases ?_ ?_ j
    · intro k off
      rw [low,low]
      apply x.outside
      intro j eq
      exact off (Fin.castAdd r j) (by simp [eq])
    · intro k off
      rw [high,high]
      apply y.outside
      intro j eq
      exact off (Fin.natAdd m j) (by simp [eq])

def Spare.prepend (x : Spare l c d) (y : Wiring a b) :
    Spare l (fun s i => concat (a s i,c s i)) (fun s i => concat (b s i,d s i)) where
  toWiring := y.join x.toWiring
  free := ⟨fun i => Fin.natAdd n (x.free i),fun i j eq => x.free.injective (by simpa using eq)⟩
  blank s i j := (high _ _ _).trans (x.blank s i j)
  fresh i j := by
    change pairIndex y.idx x.idx i ≠ Fin.natAdd n (x.free j)
    refine Fin.addCases ?_ ?_ i
    · intro u; simp [ne]
    · intro u; simp [x.fresh]

def Spare.append (x : Spare l a b) (y : Wiring c d) :
    Spare l (fun s i => concat (a s i,c s i)) (fun s i => concat (b s i,d s i)) where
  toWiring := x.toWiring.join y
  free := ⟨fun i => Fin.castAdd t (x.free i),fun i j eq => x.free.injective (by simpa using eq)⟩
  blank s i j := (low _ _ _).trans (x.blank s i j)
  fresh i j := by
    change pairIndex x.idx y.idx i ≠ Fin.castAdd t (x.free j)
    refine Fin.addCases ?_ ?_ i
    · intro u; simp [x.fresh]
    · intro u; rw [pair_high]; exact (ne _ _).symm

def Spare.take (x : Spare (r+t) a b) :
    Spare t (fun s i => concat (a s i,fun _ : Fin r => false)) b where
  idx := glue x.idx
    ⟨fun j => x.free (Fin.castAdd t j),fun i j eq => by simpa using x.free.injective eq⟩
    (fun i _ => x.fresh i _)
  read s i j := by
    refine Fin.addCases ?_ ?_ j
    · intro k; rw [glue_low,low]; exact x.read s i k
    · intro k; rw [glue_high,high]; exact x.blank s i (Fin.castAdd t k)
  outside s i i' j off := x.outside s i i' j fun k eq =>
    off (Fin.castAdd r k) (by rw [glue_low,eq])
  free := ⟨fun j => x.free (Fin.natAdd r j),fun i j eq => by simpa using x.free.injective eq⟩
  blank s i j := x.blank s i _
  fresh i j := by
    refine Fin.addCases ?_ ?_ i
    · intro u; rw [glue_low]; exact x.fresh _ (Fin.natAdd r j)
    · intro u; rw [glue_high]; exact fun eq => ne u j (x.free.injective eq)

/-- Place a clean bank followed by a reserve of r+t fresh wires. -/
def scratch (m r t n : ℕ) (h : m+r+t ≤ n) :
    Spare (r+t) (fun (_ : S) (_ : I) => (fun _ : Fin m => false))
      (fun _ _ => (fun _ : Fin n => false)) where
  idx := ⟨Fin.castLE (by omega),fun i j e => Fin.ext (congrArg (@Fin.val n) e)⟩
  read _ _ _ := rfl
  outside _ _ _ _ _ := rfl
  free := ⟨fun i => ⟨m+i.val,by omega⟩,fun i j e => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val n) e))⟩
  blank _ _ _ := rfl
  fresh i j eq := by
    have e : i.val = m+j.val := congrArg (@Fin.val n) eq
    omega

end
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed
