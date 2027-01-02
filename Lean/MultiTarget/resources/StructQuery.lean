import StructPortRoutePrice
import StructAtom
import StructPack
import StructPortInjective
import SparseController

/-! Sparse read on the full packed state. The live-coordinate result
also forces all routing scratch to be clean at the output. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Route
open QuantumSparseStorage.SlotGates QuantumPuncture QuantumSparseHadamard
open Frodo.KEM (Profile)
open Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly QuantumChallengeCell
open QuantumSparseStorage (encode decode decode_injective decode_encode asTable)
open SparseDB (weight read_eq)
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {X R : Type} {a b : ℕ} {p : Profile} (h : Tape p) (T : Table p)
variable [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R]
local instance (priority := 2000) : Fintype (DB X R) :=
  letI : DecidableEq X := Classical.typeDecidableEq _
  inferInstance
variable (q : ℕ) (tag : X → Figure5QuantumCPA.Addr p) (cx : Address X a) (e : R ≃ Word b)

def packedLayout : Layout (weight (Z:=Visible X p b) (X:=X) (R:=R)) (q+2)
    (Register p (wiresUsed q a b)) where
  label i := live q tag cx e i.1 (QuantumSparseStorage.encode i.2)
  faithful i j hi hj eq := by
    obtain ⟨left,right⟩ := live_inj q tag cx e hi hj eq
    exact Prod.ext left (Function.LeftInverse.injective decode_encode right)

theorem packed_query (v : State (Visible X p b × DB X R))
    (hv : SparseDB.Within weight q v) :
    gate h T (block (query p q a b)) ((packedLayout q tag cx e).pack v) =
      (packedLayout q tag cx e).pack (Frame.gRead (seedPort (h ∘ tag) (paired X p e)) v) := by
  let l := packedLayout q tag cx e
  let P := seedPort (h ∘ tag) (paired X p e)
  have hv2 : SparseDB.Within weight (q+2) v := fun i hi => hv i (by omega)
  refine Routed.pack_eq l ((SparseDB.read_band P).go q v hv) ?_ ?_
  · rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    exact l.norm hv2
  obtain ⟨u,rfl,_⟩ := SparseDB.represent hv
  have agree (z : Visible X p b) (r : QuantumSparseStorage.Register X R)
      (hr : r.val.length ≤ q+2) :
      l.pack (asTable u) (live q tag cx e z r) = u (z,r) := by
    have eq : QuantumSparseStorage.encode (decode r) = r := decode_injective (decode_encode _)
    have hw : weight (z,decode r) ≤ q+2 := by
      change (QuantumSparseStorage.encode (decode r)).val.length ≤ _
      rw [eq]; exact hr
    have ok := l.at_label hv2 (z,decode r) hw
    change l.pack (asTable u) (live q tag cx e z (QuantumSparseStorage.encode (decode r))) = u (z,QuantumSparseStorage.encode (decode r)) at ok
    rwa [eq] at ok
  rintro ⟨z,r⟩ hr
  rw [← read_eq]
  exact query_ok h T q tag cx e _ u agree z (QuantumSparseStorage.encode r) hr

theorem packed_parsed (v : State (Visible X p b × DB X R))
    (hv : SparseDB.Within weight q v) :
    gate h T (bootPos (tokens p q a b) (width_pos (q+2) a b (extra b)))
      ((packedLayout q tag cx e).pack v) =
    (packedLayout q tag cx e).pack (Frame.gRead (seedPort (h ∘ tag) (paired X p e)) v) := by
  rw [tokens,parsePos]
  exact packed_query h T q tag cx e v hv

/-- The assembler numbers a register of positive width by its last wire. -/
def OnWires {I : Type} [Fintype I] {wt : I → ℕ} (q : ℕ) (U : Unitary I) :
    {n : ℕ} → Layout wt (q+2) (Register p n) → List (Op p n) → Prop
  | 0, _, _ => False
  | _+1, l, xs => Routed.Atom l h T (fun x => wt x ≤ q) (fun x => wt x ≤ q+1) U xs

private theorem onWires {I : Type} [Fintype I] {wt : I → ℕ} (q : ℕ) {n : ℕ}
    (hn : 0 < n) (l : Layout wt (q+2) (Register p n)) (xs : List (Op p n))
    (U : Unitary I) (band : SparseDB.Band wt U 1)
    (run : ∀ v, SparseDB.Within wt q v → gate h T (block xs) (l.pack v) = l.pack (U v)) :
    OnWires h T q U l xs := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    rw [OnWires]
    intro x hx
    have small : SparseDB.Within wt q (EuclideanSpace.single x 1) := by
      intro y hy
      have ne : y ≠ x := fun eq => by subst y; omega
      simp [ne]
    exact ⟨run _ small,fun y hy => le_of_not_gt fun bad => hy (band.go _ _ small y bad)⟩

theorem query_atom :
    OnWires h T q (Frame.gRead (seedPort (h ∘ tag) (paired X p e)))
      (packedLayout q tag cx e) (query p q a b) :=
  onWires h T q (width_pos (q+2) a b (extra b)) _ _ _
    (SparseDB.read_band _) (packed_query h T q tag cx e)
end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Route
