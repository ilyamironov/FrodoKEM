import FeedLayout
import FeedBits
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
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

variable {A B I : Type} {n m : ℕ} {pos : I → ℕ} {f : A ↪ Bits n}
    {bit : A → Bool} {l : PortMap A bit n}

/-- Congruence away from a family of written coordinates. -/
def Frame (f : A ↪ Bits n) (pos : I → ℕ) (x y : A) : Prop :=
  ∀ k : Fin n, (∀ j, k.val ≠ pos j) → f x k = f y k

theorem Frame.first {x y : A × B} (h : Frame f pos x.1 y.1) (e : B ↪ Bits m) (eq : x.2 = y.2) :
    Frame (UniformGate.pair f e) pos x y := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j hj
    exact (low _ _ _).trans ((h _ hj).trans (low _ _ _).symm)
  · intro j _
    exact (high (f x.1) (e x.2) j).trans
      ((congrArg (fun u => e u j) eq).trans (high _ _ _).symm)

theorem Frame.second {x y : B × A} (h : Frame f pos x.2 y.2) (e : B ↪ Bits m) (eq : x.1 = y.1) :
    Frame (UniformGate.pair e f) (fun j => m+pos j) x y := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j _
    exact (low (e x.1) (f x.2) j).trans
      ((congrArg (fun u => e u j) eq).trans (low _ _ _).symm)
  · intro j hj
    exact (high _ _ _).trans ((h j (fun a q => hj a (congrArg (m+·) q))).trans (high _ _ _).symm)

theorem Frame.left {x y : B × A} (e : B ↪ Bits m) (eq : x.1 = y.1)
    (h : Frame l.put pos x.2 y.2) : Frame (l.left e).put (fun j => m+pos j) x y := h.second e eq

theorem Frame.resize {x y : A} (e : n = m) (h : Frame l.put pos x y) :
    Frame (l.resize e).put pos x y := by subst m; exact h

theorem Frame.placed {x y : A} (h : Frame l.put pos x y) (p : Profile) (x₀ : A)
    (i : Fin (n+1)) (hi : ∀ j, i.val ≠ pos j) : (l.embed p x₀ x).2 i = (l.embed p x₀ y).2 i := by
  change concat ((fun k => xor (l.put x k) (l.put x₀ k)),fun _ : Fin 1 => false) i =
    concat ((fun k => xor (l.put y k) (l.put x₀ k)),fun _ : Fin 1 => false) i
  revert hi
  refine Fin.addCases ?_ ?_ i
  · intro j hj
    rw [low,low,h j hj]
  · intro j _
    rw [high,high]

private theorem addr_left (p : Profile) (s : Seed p) :
    publicAddr p (.inl s) =
      concat ((fun _ => false),concat (bytes _ s,fun _ => false)) := rfl

private theorem addr_right (p : Profile) (s : Seed p) :
    publicAddr p (.inr s) =
      concat ((fun _ => true),concat ((fun _ => false),bytes _ s)) := rfl

/-- A feed only changes the expansion field, even on a hash address. -/
theorem shift_frame (p : Profile) (s : Seed p) (v : Shared.Address p) :
    Frame (publicAddr p) (fun k => (dstIndex p k).val) (SynthScan.shift s v) v := by
  cases v with
  | inl _ => exact fun _ _ => rfl
  | inr y =>
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro k _
      simp only [SynthScan.shift,Sum.map_inr,addr_right,low]
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro t _
        simp only [SynthScan.shift,Sum.map_inr,addr_right,high,low]
      · intro t away
        exact False.elim (away t rfl)

theorem tag_shift (p : Profile) (s : Seed p) (v : Shared.Address p)
    (k : Fin (8*p.seedSEBytes)) :
    publicAddr p (SynthScan.shift s v) (dstIndex p k) =
      (publicAddr p v (dstIndex p k) ^^
        (publicAddr p v (tagIndex p) && bytes _ s k)) := by
  cases v <;> simp only [SynthScan.shift,Sum.map_inr,Sum.map_inl,addr_left,addr_right,
    tagIndex,dstIndex,high,low,Bool.false_and,Bool.true_and,
    Bool.xor_false,shift_bits,id_eq]

theorem masked_bit {n₀ : ℕ} {g₀ : A → Bool} (h : Access l.put n₀ g₀) (p : Profile) (x₀ x : A)
    (i : Fin (n+1)) (hi : i.val = n₀) :
    (l.embed p x₀ x).2 i = (g₀ x ^^ g₀ x₀) := by
  let j := (⟨n₀,h.fits⟩ : Fin n)
  rw [show i = Fin.castAdd 1 j from Fin.ext hi]
  change concat ((fun k => xor (l.put x k) (l.put x₀ k)),fun _ : Fin 1 => false)
    (Fin.castAdd 1 j) = _
  rw [low,h.at_bit x j rfl,h.at_bit x₀ j rfl]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
