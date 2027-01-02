import RouteEmbed
import MatHeaderProgram
import PhysLayout
import StructAtom

/-! Transport a source gate across the reply, table and record registers.
All of these registers may be in superposition. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.CommandGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Control
open Frodo.KEM (Profile)
open HeaderGate
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local instance 2000] Classical.typeDecidableEq
open private packing from UniformBasis
variable {p : Profile} {w a H d q k : ℕ}

section Replace
variable {W M D Y : Type} [Fintype W] [Fintype M] [Fintype D] [Fintype Y]

def replace : (d : ℕ) → Space (M × W × D) Y d → W → Space (M × W × D) Y d :=
  Nat.rec (motive:=fun d => Space (M × W × D) Y d → W → Space (M × W × D) Y d)
    (fun x w => (x.1,w,x.2.2)) (fun _ g x w => (x.1,g x.2 w))

theorem visible_replace (x : Space (M × W × D) Y d) (z : W) :
    visible _ _ d (replace d x z) =
      ((visible _ _ d x).1,z,(visible _ _ d x).2.2) := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih x.2

theorem history_replace (y : Y) (x : Space (M × W × D) Y d) (z : W) (i : ℕ) :
    history y d (replace d x z) i = history y d x i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih x.2 i

theorem replace_self (x : Space (M × W × D) Y d) :
    replace d x (visible _ _ d x).2.1 = x := by
  induction d with
  | zero => rfl
  | succ d ih => exact Prod.ext rfl (ih x.2)

theorem replace_injective (x : Space (M × W × D) Y d) : Function.Injective (replace d x) := by
  intro u v h
  have e := congrArg (visible _ _ d) h
  rw [visible_replace,visible_replace] at e
  exact congrArg (fun l : M × W × D => l.2.1) e

variable {X R : Type} [Fintype X] [Fintype R] [Nonempty R]
theorem replace_along (x : Space (M × W × DB X R) Y d) (U : Unitary W) :
    Along (replace d x) U (liftGate Y (act (fun _ : M => Ports.work U)) d) := by
  induction d with
  | zero =>
    intro s t eq z
    let u : State W := WithLp.toLp 2 (fun j => t (replace 0 x j))
    have hu : u = s := by ext j; exact eq j
    change U u z = U s z
    rw [hu]
  | succ d ih =>
    intro s t eq z
    exact ih x.2 s (row t x.1) eq z

end Replace

section Pack
attribute [-instance] Classical.typeDecidableEq
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {wt : I → ℕ} {B : ℕ} (L : Assembly.Layout wt B K)

/-- Agreement on a single slice suffices for the corresponding packed
column. The local labels in the slice must be injective. -/
theorem pack_column (f : J → I) (g : J → K) (hf : Function.Injective f)
    (hg : Function.Injective g) (eq : ∀ i, L.label (f i) = g i)
    (U : Unitary J) (V : Unitary I) (W : Unitary K)
    (src : Along f U V) (dst : Along g U W) (j : J) :
    W (L.pack (EuclideanSpace.single (f j) 1)) =
      L.pack (V (EuclideanSpace.single (f j) 1)) := by
  rw [L.single,eq,dst.column hg,src.column hf]
  change _ = packing L _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←eq]
  exact (L.single _ _).symm

end Pack

end
end Frodo.Security.SeedOnly.UniformGate.Physical.CommandGate
