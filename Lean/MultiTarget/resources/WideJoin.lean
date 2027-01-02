import WideTurn
import WideTurnTime
import WideTurnSpace
import WideSuperpose
import WideReadLink
import WideReadPoly

/-! The direct step and actual readout share their register and one space
budget. The filter theorem uses the same embedding as Direct.scalar. -/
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

section
variable {P : ℕ → Profile} {U C W Q K D : ℕ → ℕ}
    (hu : Poly U) (hc : Poly C) (hw : Poly W) (hq : Poly Q)
    (hk : Poly K) (hd : Poly D)
    (hf : Poly fun i => 8 * (P i).secBytes)
    (hs : Poly fun i => 8 * (P i).seedSEBytes)
    (hz : Poly fun i => 8 * (P i).saltBytes)
    (hr : Poly fun i => rowBits (P i)) (ha : Poly fun i => A (P i))
    (hl : Poly fun i => latchWidth (P i)) (hb : Poly fun i => replyWidth (P i))
    (he : Poly fun i => addressWidth (P i))

open BitSparse.Packed (reserveSize)

include hu hc hw hq hk hd hf hs hz hr ha hl hb he in
theorem common_space :
    Poly (fun i => linkedSpace (P i) (W i) (U i) (C i) (Q i)
      (reserveSize (P i) (W i) (Q i) (K i)) (D i)) :=
  (varying hu hc hw hq (WidePort.Sparse.reserveSize_poly hs hf hz hr ha hw hq hk)
    hd hf hs hz hr ha hl hb he).2.1

end

theorem covers_step (p : Profile) (w u c q k t : ℕ) [NeZero u] :
    let a := BitSparse.Packed.reserveSize p w q k
    let l := reserve p w u c q
    let n := span p w q a
    (l+1) + (portWidth p + (Wide.span p n+1) + (portWidth p+1) +
        seedBits t (A p) + Horner.scratch p (2*t)) ≤
      linkedSpace p w u c q a t := by
  intro a l n
  have h := linked_space (p:=p) (w:=w) (u:=u) (c:=c) (q:=q) (k:=a) t
  unfold width Shadow.raw Wide.extra Shadow.setup at h
  unfold l reserve n Wide.span
  omega

end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead

namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

namespace Coherent
open QuantumChallengeCell SparseDB QuantumSparseStorage.SlotGates
open WideRead.Board
section
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {users widths : ℕ → ℕ} (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap]
    (v : Packet p (users j) cap) (T : Table p) (k : ℕ)
    (idx : Option ℕ) {t : ℕ} (c : Coins p t)

local notation "R" => Routed.Joint.programs a j cap v (PrivateCoins.eval c) T
local notation "W" => (widths j)
local notation "Q" => (a.uniform.time j)
local notation "U" => (users j)


local notation "X" => BitSparse.Packed.reserveSize p W Q k
local notation "L" => WideRead.Board.reserve p W U cap Q

theorem common_filter (base : Ietf.Primitives) :
    let E := Common.layout cx W Q X L (R).fits
    let V := WideRead.Board.concrete W U cap Q X v idx
      (Source.Adaptive.Readout.output a j v.1.keys) T (Source.Adaptive.Readout.output_le a j v.1.keys) c
    let hit := Finset.univ.filter (Control.Structural.test v.1.candidate (R).tree (R).height idx)
    let mark := Finset.univ.filter (fun y : WideRead.Board.Shared p W U cap Q X =>
      WideRead.Board.result W U cap Q X y = true)
    ∀ ψ, Within (Physical.cost p W (R).height) (2*(Q+Q)) ψ →
      V.symm (keep mark (V (E.pack ψ))) = E.pack (keep hit ψ) := by
  intro E V hit mark ψ hψ
  have detect : Detects E hit V mark :=
    support E V (Control.Structural.test v.1.candidate (R).tree (R).height idx)
      (WideRead.Board.result W U cap Q X)
      (concrete_column X idx (PrivateCoins.eval c) T cx a j cap v base c rfl)
  rw [detect ψ hψ,LinearIsometryEquiv.symm_apply_apply]

end
end Coherent

end
end Frodo.Security.SeedOnly.UniformGate.Wide
