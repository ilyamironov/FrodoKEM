import PackedShadowRun
import PackedBarrierPrint

/-! The same transform that forces the header-literal lower bound can be
tested on the work-wire representation with a single source-independent
operation pattern. Restoring this encoding after a general adaptive tick
is a separate obligation. -/
namespace Frodo.Security.SeedOnly.UniformGate.Shadow
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix
open PackedDetector (A anyOf anyOf_eval anyOf_nodes)
open BitRecord.Reply.Digest (bank)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n : ℕ}

open QuantumChallengeCell QuantumSparseStorage.SlotGates
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (cx : Address (Derive p) (addressWidth p)) (w q k : ℕ)
    (z : Packet p u c)

def layout (le : n ≤ 2*q) :
    Layout (Physical.cost p w n) (2*(q+q))
      (Register p (width z (BitSparse.width p w q k + 1)+1)) :=
  let f := BitSparse.frame cx w q k le
  ⟨before z ∘ f.label,fun x y hx hy e => f.faithful x y hx hy (before_injective z e)⟩

theorem live_address (le : n ≤ 2*q) (x : Physical.Label p w n) :
    ((BitSparse.frame cx w q k le).label x).1.2.1 = (Control.visible _ _ n x).2.1.1 0 := rfl

section
variable {users work : ℕ → ℕ} (a : Family p users work) (l : ℕ)
    [NeZero (users l)] (cap : ℕ) [NeZero cap] (v : Packet p (users l) cap)
    (h : Tape p) (T : Table p)

local notation "R" => Joint.programs a l cap v h T
local notation "N" => (BitSparse.width p (work l) (a.uniform.time l) k + 1)

theorem transform
    (i : Option ℕ) (x : Physical.Label p (work l) (R).height)
    (pick : Packed.select (Packed.rows v) (Readout.output a l v.1.keys) i x = .transform)
    (y : Register p (width v N+1))
    (hy : prepared (Assembly.gate h T (block (ops v N))) ((layout cx (work l) (a.uniform.time l) k v (R).fits).label x) y ≠ 0) :
    y.2 (Fin.last _) = true ↔ Control.Structural.test v.1.candidate (R).tree (R).height i x := by
  have eq := output v h T ((BitSparse.frame cx (work l) (a.uniform.time l) k (R).fits).label x) y hy
  rw [eq,total_ok _ _ _ _,live_address,← Packed.checked_iff]
  unfold Packed.checked
  rw [pick]
  rfl

theorem first_probe
    (suffix : List (Opcode p)) (hd : Readout.output a l v.1.keys = .transform :: suffix)
    (x : Physical.Label p (work l) (R).height) (y : Register p (width v N+1))
    (hy : prepared (Assembly.gate h T (parse (width v N) (Placement.tokens (ops v N))).boot)
      ((layout cx (work l) (a.uniform.time l) k v (R).fits).label x) y ≠ 0) :
    y.2 (Fin.last _) = true ↔
      Control.Structural.test v.1.candidate (R).tree (R).height (some 0) x := by
  rw [Placement.parsed] at hy
  exact transform cx k a l cap v h T (some 0) x
    (by rw [hd,AddressSupport.first]) y hy

end

end
end Frodo.Security.SeedOnly.UniformGate.Shadow
