import SynthFieldLayout
import CoherentSpace
import WideCost

/-! Concrete, oracle-free instruction bodies on the common sparse workspace.
A response endpoint is an explicit input to the transfer stage. The cost
below prices this stage, not computation of that endpoint. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthField
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open Physical Coherent
open BitSparse.Packed (reserveSize)
variable {p : Profile} {w n q d k l u c : ℕ}

structure Plan (p : Profile) (n : ℕ) where
  ops : List (Op p n)
  clear : Wide.IsLocal ops

namespace Plan

def circuit (a : Plan p n) (l : ℕ) : Shared.Circuit p (Wide.Common.Space p n l) :=
  ((block (Wide.emit a.ops)).lower (fun _ => Classical.arbitrary _)).reserve (Bits (l+1))

theorem local_lower (xs : List (Op p n)) (ok : Wide.IsLocal xs) (h h' : Tape p) :
    (block xs).lower h = (block xs).lower h' ∧ ((block xs).lower h).queries = 0 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g xs ih =>
    obtain ⟨b,rfl⟩ := ok g List.mem_cons_self
    obtain ⟨he,hq⟩ := ih (fun g hg => ok g (List.mem_cons_of_mem _ hg))
    constructor
    · exact congrArg (Shared.Circuit.seq (.fixed b.run)) he
    · change 0 + ((block xs).lower h).queries = _
      rw [hq]

theorem queries (a : Plan p n) (l : ℕ) : (a.circuit l).queries = 0 := by
  rw [circuit,Shared.Circuit.reserve_queries]
  exact (local_lower _ (Wide.emit_local a.ops a.clear) _ (fun _ => Classical.arbitrary _)).2

theorem oblivious (a : Plan p n) (l : ℕ) (h : Tape p) (T T' : Table p) :
    a.circuit l = ((block (Wide.emit a.ops)).lower h).reserve (Bits (l+1)) ∧
    (a.circuit l).run T = (a.circuit l).run T' :=
  ⟨congrArg (fun C : Shared.Circuit p (WidePort.Full.Target p n) => C.reserve (Bits (l+1)))
     (local_lower _ (Wide.emit_local a.ops a.clear) (fun _ => Classical.arbitrary _) h).1,
   Shared.Circuit.independent _ (queries a l) T T'⟩

theorem along (a : Plan p n) (l : ℕ) (h : Tape p) (T : Table p)
    (s : State (Wide.Common.Space p n l)) (x : Register p n) :
    (a.circuit l).run T s (Wide.Common.embed l x) =
      gate h T (block a.ops) (WithLp.toLp 2 (fun y => s (Wide.Common.embed l y))) x := by
  rw [(oblivious a l h T T).1,Shared.Circuit.reserve_run]
  exact Wide.along h T a.ops a.clear _
    (WithLp.toLp 2 (fun y => s ((fun _ => false),y))) (fun _ => rfl) x

theorem bound (a : Plan p n) (g fee : ℕ)
    (h : a.ops.length ≤ g ∧ blockPhysical fee a.ops ≤ g+1) :
    (Wide.emit a.ops).length ≤ (17*portWidth p+15)*g ∧
    blockPhysical fee (Wide.emit a.ops) ≤ 4*(g+1) :=
  ⟨(Wide.emit_length _).trans (Nat.mul_le_mul_left _ h.1),
   (Wide.emit_price _ _).trans (Nat.mul_le_mul_left _ h.2)⟩

end Plan

theorem local_lift {r : ℕ} (e : Fin r ↪ Fin n) (xs : List (Local (Header p) r)) :
    Wide.IsLocal (Placement.lift e (xs.map (Op.localGate (p:=p)))) := by
  intro g hg
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
  exact ⟨_,rfl⟩

abbrev need (p : Profile) (w : ℕ) := BitRecord.aux (entryWidth p w)

theorem need_bits (p : Profile) (w : ℕ) :
    need p w = 12 * (1 + (1 + ((Source.frameWidth p + (w+1)) +
      (1 + addressWidth p)) + 8*p.secBytes)) + 12 :=
  BitRecord.aux_eq _

theorem room (q : ℕ) (hk : need p w ≤ k) :
    need p w ≤ reserveSize p w q k := by
  unfold reserveSize BitSparse.Packed.scratch BitSparse.Packed.need BitSparse.Packed.spare
  omega

theorem reply_room (q : ℕ) (hk : need p w ≤ k) :
    BitRecord.aux (1+8*p.secBytes) ≤ reserveSize p w q k := by
  refine le_trans ?_ (room q hk)
  unfold need
  rw [BitRecord.aux_eq,BitRecord.aux_eq]
  unfold entryWidth
  omega

abbrev wires (p : Profile) (w q k : ℕ) :=
  BitSparse.width p w q (reserveSize p w q k)+1

variable (p w q k) (hk : need p w ≤ k)

def endpointPlan (y : Field p) : Plan p (wires p w q k) where
  ops := transfer p w (addressWidth p) (2*(q+q)) (2*q)
    (BitRecord.lit (stamp (Classical.arbitrary _) y)) (reply_room q hk)
  clear := local_lift _ _

def savePlan (le : d ≤ 2*q) (j : ℕ) : Plan p (wires p w q k) where
  ops := record p w (addressWidth p) (2*(q+q)) le j (room q hk)
  clear := by
    unfold record
    split
    · exact local_lift _ _
    · intro g hg; cases hg

theorem endpoint_bound (y : Field p) (fee : ℕ) :
    let xs := Wide.emit (endpointPlan p w q k hk y).ops
    let g := BitRecord.gateBound (1+8*p.secBytes)
    xs.length ≤ (17*portWidth p+15)*g ∧ blockPhysical fee xs ≤ 4*(g+1) :=
  Plan.bound _ _ fee (resources ..)

theorem save_bound (le : d ≤ 2*q) (j fee : ℕ) :
    let xs := Wide.emit (savePlan p w q k hk le j).ops
    let g := BitRecord.gateBound (entryWidth p w)
    xs.length ≤ (17*portWidth p+15)*g ∧ blockPhysical fee xs ≤ 4*(g+1) := by
  apply Plan.bound
  simp only [savePlan,record]
  split
  · exact BitRecord.reply_budget ..
  · simp [blockPhysical]

variable {p w q k}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem scalar {I J : Type} [Fintype I] [Fintype J] {b : ℕ} {wt : I → ℕ}
    {U : Unitary I} (e : Layout wt b J) (m : Move wt U) (run : Unitary J)
    (ok : ∀ (s : State J) (x : I), run s (e.label x) = s (e.label (m.pull x))) :
    ∀ x, wt x ≤ b → ∀ y, wt y ≤ b →
      run (@EuclideanSpace.single _ ℂ _ (Classical.typeDecidableEq _) (e.label x) 1)
        (e.label y) = U (EuclideanSpace.single x 1) y := by
  intro x hx y hy
  exact (ok _ y).trans ((m.at_label e _ y hy).symm.trans (m.single e x hx y hy))

variable (cx : Address (Derive p) (addressWidth p)) (w q k l : ℕ) (le : d ≤ 2*q)
  (hk : need p w ≤ k) (T : Table p)
local notation "R" => reserveSize p w q k
local notation "F" => BitSparse.frame cx w q R le
local notation "L" => Coherent.plus cx w q k l le
local notation "b₀" => Classical.arbitrary (Field p)

def liftPiece {U : Unitary (Label p w d)} (m : Move (Physical.cost p w d) U)
    (a : Plan p (wires p w q k))
    (ok : ∀ (h : Tape p) (x : Label p w d) (ψ : State (Register p (wires p w q k))),
      gate h T (block a.ops) ψ ((F).label x) = ψ ((F).label (m.pull x))) :
    Piece cx w q k l le U where
  run := (a.circuit l).run T
  ok := scalar L m ((a.circuit l).run T) fun s x =>
    (Plan.along a l (fun _ => b₀) T s ((F).label x)).trans (ok (fun _ => b₀) x _)

variable (V : View p u c) (g : G₁ p)

def restorePiece (r : Field p) (j : ℕ) :
    Piece cx w q k l le (output V T g b₀ d (some (.restore r,j))) :=
  liftPiece cx w q k l le T (Coherent.restore V T g b₀ w d r j)
    (endpointPlan p w q k hk r) fun h x ψ =>
      transfer_label h T cx _ _ b₀ r r b₀ (Equiv.swap_comm _ _) _ x _
        (BitRecord.render_lit _ _) _ ψ

def savePiece (j : ℕ) :
    Piece cx w q k l le (output V T g b₀ d (some (.saveReply,j))) :=
  liftPiece cx w q k l le T (Coherent.storeReply V T g b₀ w d j)
    (savePlan p w q k hk le j) fun h x ψ => record_label h T cx _ b₀ x le j _ ψ

/-- Only the endpoint is consumed. Its semantic relation to the requested
reply is separate from the oracle-free, reversible endpoint transfer. -/
def responseEndpointPiece (i : Fin u) (ct : Source.Cipher p) (x : Option (Derive p))
    (j : ℕ) (y : Field p) (hy : y = SeedOnly.response V.tables V.pk i ct.1 ct.2 x) :
    Piece cx w q k l le (output V T g b₀ d (some (.response i ct x,j))) :=
  liftPiece cx w q k l le T (Coherent.reply V T g b₀ w d i ct x j)
    (endpointPlan p w q k hk y) fun h z ψ =>
      transfer_label h T cx _ _ b₀ y b₀ _ (congrArg (Equiv.swap b₀) hy.symm) _ z _
        (BitRecord.render_lit _ _) _ ψ

end
end Frodo.Security.SeedOnly.UniformGate.SynthField
