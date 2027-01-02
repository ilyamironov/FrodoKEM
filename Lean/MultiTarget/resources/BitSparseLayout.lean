import PhysLayoutCost
import MatBoundaryLayout
import StructLive
import StructPack

/-! # A clock-sized physical frame for the full adaptive controller

There is no register for oracle completions. At a probe boundary the sparse
database has capacity 2(q+q). Inside the subsequent pass a recorded branch
can spend one extra slot. The other spare slot is available to inverse
routing. Injectivity and norm preservation are only needed on this subspace.
-/
namespace Frodo.Security.SeedOnly.UniformGate.BitSparse
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d : ℕ}

/-- The emitted data circuits use this many work wires, including the final flag.
The header is a separate part of the register. -/
abbrev width (p : Profile) (w q k : ℕ) :=
  Source.Translate.width p w + Physical.extra p w (addressWidth p) (2*(q+q)) (2*q) k

/-- Arguments are the seed, field, salt, expansion-output and hash-address
lengths in bits. This includes the port header, log, sparse table, scratch
and final answer. No amortization over executions. -/
def bitCount (seed field salt row addr work clock scratch : ℕ) :=
  let port := 1+seed+seed+row+addr+field
  let key := field+field+salt
  let entry := 3+(port+seed)+(work+1)+key+field
  port+seed+(work+1)+1+field + (4*clock+2)*(key+seed+2) + 2*clock*entry + scratch + 1

theorem allocated_bits (p : Profile) (w q k : ℕ) :
    portWidth p + (width p w q k + 1) =
      bitCount (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) (rowBits p)
        (Figure5LimitedEncoding.bits p) w q k := by
  unfold bitCount width Physical.extra Physical.tableWidth Physical.entryWidth
    Source.frameWidth Source.Translate.width Source.Translate.spill portWidth keyBits
    addressWidth Figure5QuantumCPA.width
  ring

theorem table_bits (p : Profile) (q : ℕ) :
    tableWidth p (addressWidth p) (2*(q+q)) =
      (4*q+2)*(8*p.secBytes+8*p.secBytes+8*p.saltBytes+8*p.seedSEBytes+2) := by
  unfold tableWidth addressWidth
  ring

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (cx : Address (Derive p) (addressWidth p))

def frame (w q k : ℕ) (le : d ≤ 2*q) :
    Layout (Physical.cost p w d) (2*(q+q)) (Register p (width p w q k+1)) :=
  Physical.layout cx (2*(q+q)) (2*q) k (Classical.arbitrary _) (emptyEntry p w) le

/-- The same label function extends to both spare slots. -/
def enlarged (w q k : ℕ) (le : d ≤ 2*q) :
    Layout (Physical.cost p w d) (2*(q+q)+2) (Register p (width p w q k+1)) :=
  ⟨(frame cx w q k le).label,
    layout_extra cx (2*(q+q)) (2*q) k (Classical.arbitrary _) (emptyEntry p w) le⟩

theorem clear (w q k : ℕ) (le : d ≤ 2*q) (x : Label p w d) :
    ((frame cx w q k le).label x).2 (Fin.last _) = false :=
  layout_last cx (2*(q+q)) (2*q) k (Classical.arbitrary _) (emptyEntry p w) le x

open Control.Structural

section Live
variable {I J M H Y : Type} [Fintype I] [Fintype Y] {msg : H → J → M}
  {wt : I → ℕ} {K : Type} [Fintype K] {B : ℕ}
  (l : Layout (SparseDB.recordWeight wt Y d) B K) (ext : Extended l)
  (t : Control.Tree I J M Y H msg) (z : Y) (b : Pass) (j : ℕ)

theorem occupancy {x : Control.Space I Y d} (hx : live wt t d B b j x) :
    SparseDB.recordWeight wt Y d x ≤ B+1 := by
  refine (live_max wt t B d b j x hx).trans ?_
  cases b <;> simp [left]

include ext in
/-- For each live input it suffices to prove the gate action on output
coordinates within one cell of the boundary. Unitarity and live support
rule out amplitudes leaking into any other coordinates. -/
theorem local_column (valid : SparseDB.Valid wt t)
    (x : Control.Space I Y d) (hx : live wt t d B b j x) (V : Unitary K)
    (eq : ∀ y, SparseDB.recordWeight wt Y d y ≤ B+1 →
      V (l.pack (EuclideanSpace.single x 1)) (l.label y) =
        (tick t d b j).eval z (EuclideanSpace.single x 1) y) :
    V (l.pack (EuclideanSpace.single x 1)) =
      l.pack ((tick t d b j).eval z (EuclideanSpace.single x 1)) := by
  let m : Layout (SparseDB.recordWeight wt Y d) (B+2) K := ⟨l.label,ext⟩
  have hv : SparseDB.Within (SparseDB.recordWeight wt Y d) (B+1)
      ((tick t d b j).eval z (EuclideanSpace.single x 1)) := by
    intro y hy
    by_contra h
    exact (Nat.not_le_of_lt hy) (occupancy t b (j+1)
      (tick_live wt z t B d b j valid x hx y h))
  have hu : SparseDB.Within (SparseDB.recordWeight wt Y d) (B+2)
      (EuclideanSpace.single x 1) := by
    intro y hy
    have h := occupancy t b j hx
    have ne : y ≠ x := by rintro rfl; omega
    simp [ne]
  refine Routed.pack_eq m hv ?_ ?_
  · rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    exact m.norm hu
  · exact eq
end Live

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse
