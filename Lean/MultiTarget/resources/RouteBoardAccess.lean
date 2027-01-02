import MarkVerified
import MonitorBoardPorts
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open Compact.Placement Physical.Suffix

/-- A coordinate of an embedded word, including its position certificate. -/
structure Access {A : Type} {n : ℕ} (b : A ↪ Bits n) (pos : ℕ) (read : A → Bool) : Prop where
  fits : pos < n
  at_bit : ∀ (x : A) (k : Fin n), k.val = pos → b x k = read x

variable {A B : Type} {n m pos : ℕ} {f : A ↪ Bits n} {g : B ↪ Bits m}
    {read : A → Bool} {bit : A → Bool} {l : PortMap A bit n}

theorem Access.first (h : Access f pos read) (e : B ↪ Bits m) :
    Access (UniformGate.pair f e) pos (fun x => read x.1) := by
  refine ⟨Nat.lt_of_lt_of_le h.fits (Nat.le_add_right _ _),?_⟩
  intro x i hi
  let j := (⟨pos,h.fits⟩ : Fin n)
  rw [show i = Fin.castAdd m j from Fin.ext hi]
  exact (low (f x.1) (e x.2) j).trans (h.at_bit _ _ rfl)

theorem Access.second (h : Access f pos read) (e : B ↪ Bits m) :
    Access (UniformGate.pair e f) (m+pos) (fun x => read x.2) := by
  refine ⟨Nat.add_lt_add_left h.fits m,?_⟩
  intro x i hi
  let j := (⟨pos,h.fits⟩ : Fin n)
  rw [show i = Fin.natAdd m j from Fin.ext hi]
  exact (high (e x.1) (f x.2) j).trans (h.at_bit _ _ rfl)

theorem Access.left (h : Access l.put pos read) (e : B ↪ Bits m) :
    Access (l.left e).put (m+pos) (fun x => read x.2) :=
  h.second e

theorem Access.resize (e : n = m) (h : Access l.put pos read) :
    Access (l.resize e).put pos read := by subst m; exact h

theorem Access.shift {k : ℕ} (eq : pos = k) (h : Access f pos read) : Access f k read := eq ▸ h

theorem Access.get (h : Access l.put pos read) (p : Profile) (x₀ x : A) (zero : read x₀ = false)
    (i : Fin (n+1)) (hi : i.val = pos) : (l.embed p x₀ x).2 i = read x := by
  let j := (⟨pos,h.fits⟩ : Fin n)
  rw [show i = Fin.castAdd 1 j from Fin.ext hi]
  change concat ((fun k => xor (l.put x k) (l.put x₀ k)),fun _ : Fin 1 => false)
    (Fin.castAdd 1 j) = _
  rw [low,h.at_bit x j rfl,h.at_bit x₀ j rfl,zero,Bool.xor_false]

theorem raw_access (i : Fin n) : Access (Compact.Placement.raw n) i.val (fun x => x i) := by
  refine ⟨i.isLt,?_⟩
  intro x k h
  rw [show k = i from Fin.ext h]
  rfl

theorem bank_access (p : Profile) (u : ℕ) (v : Fin u) (b : Fin (p.secBytes*8)) :
    Access (bank p u) (b.val+(p.secBytes*8)*v.val) (fun x => x v b) := by
  refine ⟨(finProdFinEquiv (v,b)).isLt,?_⟩
  intro x k hk
  rw [show k = finProdFinEquiv (v,b) from Fin.ext hk]
  exact congrArg (fun r => x r.1 r.2) (finProdFinEquiv.symm_apply_apply (v,b))

/-- Congruence away from the address of one changed bit. -/
def Except (f : A ↪ Bits n) (pos : ℕ) (x y : A) : Prop :=
  ∀ k : Fin n, k.val ≠ pos → f x k = f y k

theorem Except.first {x y : A × B} (h : Except f pos x.1 y.1) (e : B ↪ Bits m) (eq : x.2 = y.2) :
    Except (UniformGate.pair f e) pos x y := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j hj
    exact (low _ _ _).trans ((h _ hj).trans (low _ _ _).symm)
  · intro j _
    exact (high (f x.1) (e x.2) j).trans
      ((congrArg (fun u => e u j) eq).trans (high _ _ _).symm)

theorem Except.second {x y : B × A} (h : Except f pos x.2 y.2) (e : B ↪ Bits m) (eq : x.1 = y.1) :
    Except (UniformGate.pair e f) (m+pos) x y := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j _
    exact (low (e x.1) (f x.2) j).trans
      ((congrArg (fun u => e u j) eq).trans (low _ _ _).symm)
  · intro j hj
    exact (high _ _ _).trans ((h j (fun q => hj (congrArg (m+·) q))).trans (high _ _ _).symm)

theorem Except.left {x y : B × A} (e : B ↪ Bits m) (eq : x.1 = y.1)
    (h : Except l.put pos x.2 y.2) : Except (l.left e).put (m+pos) x y := h.second e eq

theorem Except.resize {x y : A} (e : n = m) (h : Except l.put pos x y) :
    Except (l.resize e).put pos x y := by subst m; exact h

theorem Except.placed {x y : A} (h : Except l.put pos x y) (p : Profile) (x₀ : A)
    (i : Fin (n+1)) (hi : i.val ≠ pos) : (l.embed p x₀ x).2 i = (l.embed p x₀ y).2 i := by
  change concat ((fun k => xor (l.put x k) (l.put x₀ k)),fun _ : Fin 1 => false) i =
    concat ((fun k => xor (l.put y k) (l.put x₀ k)),fun _ : Fin 1 => false) i
  revert hi
  refine Fin.addCases ?_ ?_ i
  · intro j hj
    rw [low,low,h j hj]
  · intro j _
    rw [high,high]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
