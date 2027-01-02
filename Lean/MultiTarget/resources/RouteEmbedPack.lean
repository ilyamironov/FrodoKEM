import RouteEmbed
import StructAtom

/-! Lift a packed instruction certificate into another physical layout.
The spectator assignment can depend on the input column, and the two
layouts need only agree on labels reachable from that column. -/
namespace Frodo.Security.SeedOnly.UniformGate.Placement
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly Physical.HeaderGate
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 190000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open private packing from UniformBasis
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {wt : I → ℕ} {B : ℕ}

def inject (e : J → K) (inj : Function.Injective e) : Layout (fun _ : J => 0) 0 K :=
  ⟨e,fun _ _ _ _ h => inj h⟩

theorem pack_along (e : J → K) (inj : Function.Injective e)
    (U : Unitary J) (V : Unitary K) (a : Along e U V) (v : State J) :
    V ((inject e inj).pack v) = (inject e inj).pack (U v) := by
  let L := inject e inj
  have col (j : J) : V (packing L (EuclideanSpace.single j 1)) =
      packing L (U (EuclideanSpace.single j 1)) := by
    change V (L.pack _) = L.pack _
    rw [L.single,L.expand]
    exact a.column inj j
  change V (packing L v) = packing L (U v)
  have expand : v = ∑ j, v j • EuclideanSpace.single j (1:ℂ) := by
    ext j; simp [Pi.single_apply]
  rw [expand,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,map_smul,map_smul,col]

theorem pack_on (L : Layout wt B J) (M : Layout wt B K) (e : J → K)
    (inj : Function.Injective e) (v : State I)
    (agree : ∀ i, v i ≠ 0 → M.label i = e (L.label i)) :
    M.pack v = (inject e inj).pack (L.pack v) := by
  change M.pack v = packing (inject e inj) (L.pack v)
  rw [M.expand,L.expand,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = (inject e inj).pack _
  rw [Layout.single]
  by_cases h : v i = 0
  · ext j; simp [h]
  · rw [agree i h]
    rfl

variable {p : Profile} {n w : ℕ} (t : Tape p) (T : Table p)
    (L : Layout wt B (Register p (n+1))) (M : Layout wt B (Register p (w+1)))
    (f : Fin (n+1) ↪ Fin (w+1))
    {R S : I → Prop} {U : Unitary I} {xs : Routed.Ops p n}

theorem lift_atom (ok : Routed.Atom L t T R S U xs)
    (place : ∀ i, R i → ∃ r : Bits (w+1),
      M.label i = put f r (L.label i) ∧
      ∀ j, U (EuclideanSpace.single i 1) j ≠ 0 → M.label j = put f r (L.label j)) :
    Routed.Atom M t T R S U (lift f xs) := by
  intro i hi
  obtain ⟨r,src,dst⟩ := place i hi
  obtain ⟨eq,supp⟩ := ok i hi
  refine ⟨?_,supp⟩
  have h := pack_along _ (put_injective f r) _ _ (along t T f r xs)
    (L.pack (EuclideanSpace.single i 1))
  rw [eq,← pack_on L M _ _ _ dst,L.single,Layout.single] at h
  rw [M.single,src]
  exact h

theorem lift_atom_fixed (r : Bits (w+1)) (ok : Routed.Atom L t T R S U xs)
    (place : ∀ i, M.label i = put f r (L.label i)) :
    Routed.Atom M t T R S U (lift f xs) :=
  lift_atom t T L M f ok (fun i _ => ⟨r,place i,fun j _ => place j⟩)

end
end Frodo.Security.SeedOnly.UniformGate.Placement
