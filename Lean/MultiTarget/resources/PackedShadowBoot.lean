import PackedShadowPoly

/-! The work-wire frame can be initialized from the blank physical register
with only X gates. This charges even a full pass over the padded word. -/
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

def flips (p : Profile) (l : List (Fin n)) : List (Op p n) :=
  l.reverse.map (fun i => Op.localGate (.x i))

def marked (l : List (Fin n)) : Bits n := fun i => decide (i ∈ l)

theorem fill (h : Tape p) (T : Table p) (l : List (Fin n)) (hl : l.Nodup) :
    Fetch.Pull h T (flips p l) (initial p n) ((initial p n).1,marked l) := by
  induction l with
  | nil =>
    have hf : marked ([] : List (Fin n)) = fun _ => false := by funext j; simp [marked]
    rw [hf]
    exact fun _ => rfl
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have e : marked (i :: l) = Local.flip i (marked l) := by
      funext j
      by_cases he : j = i
      · subst j
        simp [marked,Local.flip,hl.1]
      · simp [marked,Local.flip,he]
    rw [e,flips,List.reverse_cons,List.map_append,← flips]
    refine (ih hl.2).next ?_
    intro ψ
    change ψ ((initial p n).1,Local.flip i (Local.flip i (marked l))) = _
    rw [Local.flip_twice]

theorem flips_price (p : Profile) (d : ℕ) (l : List (Fin n)) :
    blockPhysical d (flips p l) = l.length+1 ∧ (block (flips p l)).calls = 0 := by
  constructor
  · rw [blockPhysical,flips,List.map_map]
    change (l.reverse.map (fun _ => (1 : ℕ))).sum + 1 = _
    simp
  · rw [Program.weighted_calls,flips]
    generalize l.reverse = r
    induction r with
    | nil => rfl
    | cons i r ih =>
      change 0 + (block (r.map (fun i => (Op.localGate (.x i) : Op p n)))).weighted 1 0 0 = 0
      rw [ih]

variable (z : Packet p u c)

def positions (w : ℕ) :=
  (List.finRange (width z w+1)).filter ((before z (initial p w)).2)
def boot (w : ℕ) := flips p (positions z w)

theorem boot_ready (w : ℕ) (h : Tape p) (T : Table p) :
    Fetch.Pull h T (boot z w) (initial p _) (before z (initial p w)) := by
  have e := fill h T (positions z w) ((List.nodup_finRange _).filter _)
  have he : marked (positions z w) = (before z (initial p w)).2 := by
    funext i
    simp [marked,positions]
  rw [he] at e
  exact e

theorem boot_price (w d : ℕ) :
    let W := wires p u c w
    (block (boot z w)).calls = 0 ∧ (boot z w).length ≤ W ∧
    blockPhysical d (boot z w) ≤ W+1 ∧
    (Demand.Binary.encode (Placement.tokens (boot z w))).length ≤ (3*W+6)*(W+1)*(23+2*portWidth p) := by
  intro W
  have le : (positions z w).length ≤ W := by
    exact (List.length_filter_le _ _).trans (by rw [List.length_finRange]; exact (wires_eq z w).le)
  have n : (boot z w).length ≤ W := by simpa only [boot,flips,List.length_map,List.length_reverse] using le
  obtain ⟨price,cc⟩ := flips_price p d (positions z w)
  refine ⟨cc,n,price.le.trans (Nat.succ_le_succ le),?_⟩
  rw [Demand.Binary.encoded_size]
  apply Nat.mul_le_mul_right
  refine (Placement.tokens_le _).trans (Nat.mul_le_mul ?_ (Nat.succ_le_succ n))
  have : width z w + 1 = W := wires_eq z w
  omega

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (cx : Address (Derive p) (addressWidth p)) (w q k : ℕ)

theorem extended (le : n ≤ 2*q) :
    Physical.Extended (layout cx w q k z le) := by
  intro x y hx hy eq
  exact (BitSparse.enlarged cx w q k le).faithful x y hx hy (before_injective z eq)

theorem initialized (h : Tape p) (T : Table p) (le : n ≤ 2*q) :
    prepared (Assembly.gate h T (block (boot z (BitSparse.width p w q k + 1)))) (initial p _) =
      (layout cx w q k z le).pack
        (Control.blank (Physical.emptyEntry p w) (Branch.put (Classical.arbitrary (Field p))
          (emptyInit (EuclideanSpace.single (Source.blank p w false) 1))) n) := by
  rw [← Prep.bank_empty]
  refine Eq.trans ?_ (congrArg (layout cx w q k z le).pack
    (Joint.single_blank (Physical.emptyEntry p w) (Classical.arbitrary (Field p)) (Source.blank p w false)
      (fun _ => none : DB (Derive p) (Seed p)) n).symm)
  rw [(boot_ready z _ h T).start]
  erw [Layout.single]
  dsimp only [layout,Function.comp_apply,BitSparse.frame]
  erw [Physical.start_blank]
  rfl


end
end Frodo.Security.SeedOnly.UniformGate.Shadow
