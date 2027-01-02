import WideReadFull
import WideReadPrice
import PackedShadowPoly

/-! The full reader charges every retained local gate and the address
loader, plus one charged coherent pre-key call per read. The workspace
includes the original header, the entire sparse label, both output banks
and scratch for the private arithmetic. -/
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
open Structural.Control StructPort.Route

def time (p : Profile) (w u c q t : ℕ) :=
  Shadow.gateBound p u c t + Packed.totalTime p w u c q + timeBound p w u c t

def space (p : Profile) (w u c q k t : ℕ) :=
  Shadow.setup p t + (portWidth p + (width p w u c q k + 1)) +
    (portWidth p + 1) + queryWork t (A p)

def operations (p : Profile) (w u c q : ℕ) :=
  Shadow.lengthBound p u c + Packed.totalTime p w u c q +
    78*addressCost p u + 1 + 78*checkCost p w u c

variable (w q k : ℕ) (z : Packet p u c) [NeZero u] (idx : Option ℕ)
    (ops : List (Opcode p)) (limit : ops.length ≤ q)

theorem loader_price (t : ℕ) :
    blockPhysical t (loader w q k z) ≤
      u * (p.secBytes * 8 + (2*localRate (portWidth p) + 4) + 2*queryWork t (A p)) + 1 := by
  rw [loader,BitSparse.Project.onBank,Placement.physical_lift]
  exact BitRecord.Reply.Digest.Rows.price _ _ _

theorem front_cost (t : ℕ) :
    blockPhysical t (prepareOps w q k z idx ops limit) ≤
      Shadow.gateBound p u c t + Packed.totalTime p w u c q := by
  have load := loader_price w q k z t
  have ctrl := controller_cost (place p w u c q k) z idx ops limit t
  have trans := transform_cost (place p w u c q k) z t
  simp only [prepareOps,Shadow.gateBound,blockPhysical,List.map_append,List.sum_append]
    at load ctrl trans ⊢
  omega

theorem front_length :
    (prepareOps w q k z idx ops limit).length ≤
      Shadow.lengthBound p u c + Packed.totalTime p w u c q := by
  have ctrl := controller_length (place p w u c q k) z idx ops limit
  have trans := transform_length (place p w u c q k) z
  simp only [prepareOps,List.length_append,loader,BitSparse.Project.onBank,
    Placement.length_lift,Shadow.lengthBound]
  rw [BitRecord.Reply.Digest.Rows.size]
  exact (Nat.add_le_add (Nat.add_le_add (le_refl (u*(p.secBytes*8+8))) ctrl) trans).trans_eq
    (Nat.add_right_comm _ _ _)

theorem zero_local {m : ℕ} (xs : List (Local (Header p) m)) :
    (block (xs.map Op.localGate)).weighted 1 0 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 0 + (block (xs.map Op.localGate)).weighted 1 0 0 = 0
    rw [ih]

theorem private_calls :
    let d := finalLayout w q k z
    (block (prepareOps w q k z idx ops limit)).calls +
      (block (prefixOps d)).calls + 1 + (block (suffixOps d)).calls = 2*u + 1 := by
  intro d
  rw [Program.weighted_calls,Program.weighted_calls,Program.weighted_calls,
      prepareOps,Placement.cat_calls,Placement.cat_calls,ctrlOps,Packed.gates,
      trOps,prefixOps,suffixOps,zero_local,zero_local,zero_local,zero_local,
      loader,BitSparse.Project.onBank,Placement.weighted_lift,← Program.weighted_calls,
      BitRecord.Reply.Digest.Rows.calls]

theorem length_bound :
    let d := finalLayout w q k z
    (prepareOps w q k z idx ops limit).length + (prefixOps d).length + 1 +
      (suffixOps d).length ≤ operations p w u c q := by
  intro d
  have a := ((query p w u).length (first d) (Header p)).trans (query_cost p w u).1
  have b := ((check z w).length (second d) (Header p)).trans (check_cost z w).1
  rw [operations,prefixOps,suffixOps,List.length_map,List.length_map]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (front_length w q k z idx ops limit) a) _) b

theorem primitive_bound {t : ℕ} (coin : Coins p t) (x : Bits (A p)) (y : Bits (PackedDetector.F p)) :
    let d := finalLayout w q k z
    blockPhysical t (prepareOps w q k z idx ops limit) +
      (blockPhysical t (prefixOps d) + (WidePort.machine coin x y).2 +
        blockPhysical t (suffixOps d)) ≤ time p w u c q t := by
  intro d
  exact Nat.add_le_add (front_cost w q k z idx ops limit t) (physical_cost d coin x y)

theorem space_bound (t : ℕ) :
    Shadow.setup p t + (portWidth p + (width p w u c q k + 1)) +
      (portWidth p + 1) + Horner.scratch p (2*t) ≤ space p w u c q k t := by
  unfold space
  refine Nat.add_le_add_left ((Horner.scratch_bound _ _).trans ?_) _
  have e := UniformGate.hash_cost p t
  unfold A
  omega

end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead
