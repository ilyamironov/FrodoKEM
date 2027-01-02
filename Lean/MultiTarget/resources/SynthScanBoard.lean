import SynthScanSlot
import CoherentSpace
import RoutePackedSeed

/-! Address the real sparse table of a coherent machine. Everything before
the slot decoder is a static wiring permutation and projections. -/

namespace Frodo.Security.SeedOnly.UniformGate.SynthScan
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {m a u c : ℕ} {I : Type} [Fintype I]

open Physical (extra tableWidth tableIndex entryWidth)
open BitSparse.Packed (reserveSize)
open QuantumChallengeCell (DB)
variable {w q d k l : ℕ}

/-- The apparently different sparse and expansion encodings differ
only by a permutation of octets. This holds on every input bit string. -/
theorem seed_projection (p : Profile) (xs : Bits (8*p.seedSEBytes)) (i : Fin (8*p.seedSEBytes)) :
    bytes _ (decodeSeed p xs) i = xs (BitSparse.Packed.reverseBytes _ i) := by
  have h := BitSparse.Packed.seedOrder (decodeSeed p xs) i
  rw [StructPort.Route.code_bit,StructPort.Measured.seed_bits] at h
  exact h.symm.trans (congrFun (seed_wires p xs) _)

def table (p : Profile) (w a q H k : ℕ)
    (x : Bits (Source.Translate.width p w + (extra p w a q H k + 1))) :
    Physical.TableWire p a q → Bool :=
  let S := H * entryWidth p w + k
  let B := tableWidth p a q
  let tail := ((@concat (Source.Translate.width p w) (extra p w a q H k + 1)).symm x).2
  let mid := ((@concat (extra p w a q H k) 1).symm tail).1
  let rest := ((@concat 1 (8*p.secBytes+(B+S))).symm mid).2
  let db := ((@concat (8*p.secBytes) (B+S)).symm rest).2
  let tab := ((@concat B S).symm db).1
  fun j => tab (tableIndex q a _ j)

theorem table_select (m₀ m : Field p) (src : Bits (Source.Translate.width p w))
    (t : Physical.TableWire p a q → Bool) {H : ℕ} (ys : Bits (H*entryWidth p w)) :
    table p w a q H k (concat (src,Physical.extras m₀ m t ys k)) = t := by
  funext j
  simp only [table,Physical.extras,Equiv.symm_apply_apply]

def board (p : Profile) (w q k l : ℕ) (x : Coherent.Space p w q k l) :
    Rows p (2*(q+q)+2) :=
  let n := BitSparse.width p w q (reserveSize p w q k)+1
  let work : Bits n := fun i => x.2.2 (Wide.pin p n i)
  readBank p (table p w (addressWidth p) (2*(q+q)) (2*q) (reserveSize p w q k) work)

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem table_label (cx : Address (Derive p) (addressWidth p))
    (hc : BitRecord.Select.Aligned cx) (q H k : ℕ) (m₀ : Field p) (y₀ : Physical.Entry p w)
    (x : Physical.Label p w d) (j : Fin (q+2)) :
    readBank p (table p w (addressWidth p) q H k (Physical.label cx q H k m₀ y₀ x).2) j =
      ((QuantumSparseStorage.encode (Control.visible _ _ d x).2.2).val.drop j.val).head? := by
  dsimp only [Physical.label]
  rw [table_select]
  exact readBank_packed cx hc _ _

theorem board_label (cx : Address (Derive p) (addressWidth p))
    (hc : BitRecord.Select.Aligned cx) (w q k l : ℕ) (le : d ≤ 2*q)
    (x : Physical.Label p w d) (j : Fin (2*(q+q)+2)) :
    board p w q k l ((Coherent.plus cx w q k l le).label x) j =
      ((QuantumSparseStorage.encode (Control.visible _ _ d x).2.2).val.drop j.val).head? := by
  let z := (BitSparse.frame cx w q (reserveSize p w q k) le).label x
  let n := BitSparse.width p w q (reserveSize p w q k)+1
  have pins : (fun i : Fin n => ((Coherent.plus cx w q k l le).label x).2.2
      (Wide.pin p n i)) = z.2 := funext (Wide.read z)
  unfold board
  rw [pins]
  exact table_label cx hc (2*(q+q)) (2*q) (reserveSize p w q k)
    (Classical.arbitrary _) (Physical.emptyEntry p w) x j

end
end Frodo.Security.SeedOnly.UniformGate.SynthScan
