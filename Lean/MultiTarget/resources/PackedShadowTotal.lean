import PackedShadowTags

/-! A complete transform comparison, including inactive lanes. -/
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


variable (z : Packet p u c)

def blankFinal (p : Profile) : Final p :=
  (⟨fun _ _ => 0,fun _ _ => 0⟩,Vector.replicate _ 0,Vector.replicate _ 0)

def totalHit (j : Readout.Slot u c) : Expr p u w :=
  .join .or (hit z j)
    (.join .or
      (.join .and (inactiveD p u w)
        (.join .and (blankDigest j.1 (List.finRange (PackedDetector.F p)))
          (.bit (decide ((nullField p,Vector.replicate _ 0) =
            (z.1.candidate j,z.1.salt j))))))
      (.join .and (inactiveF p u w)
        (.bit (decide (blankFinal p =
          (z.1.body j,z.1.salt j,TwoMarks.pad (z.1.pads.1 j) (z.1.candidate j)))))))

def total (w : ℕ) : Expr p u w := anyOf (totalHit z) (Readout.slots u c)
def totalSize (p : Profile) (u c : ℕ) := u*c*(8*A p + 4*PackedDetector.F p + 18)+1

theorem total_nodes (w : ℕ) : (total z w).nodes = totalSize p u c := by
  have h (j : Readout.Slot u c) : (totalHit z j : Expr p u w).nodes = 8*A p+4*PackedDetector.F p+17 := by
    have h1 (i) : (key z j i : Expr p u w).nodes = 1 := by unfold key; split <;> rfl
    simp only [totalHit,hit,inactiveD,inactiveF,Bennett.Formula.nodes,compare_nodes _ h1,
      compare_nodes (w:=w) (u:=u) (fun i => .bit (privateAddr p (finishKey z j) i)) (fun _ => rfl),blank_nodes,List.length_finRange]
    omega
  rw [total,anyOf_nodes _ _ _ h,slot_count]
  rfl

variable (h : Tape p) (T : Table p) [NeZero u]
theorem totalHit_ok (x : Register p w) (j : Readout.Slot u c) :
    (totalHit z j).eval (values x (bank z.1.keys h T)) =
      matchAt (Stage.context z h T) z.1.candidate (laneLabels x.1.2.1) j := by
  apply Bool.eq_iff_iff.mpr
  have hd := congrArg Prod.fst (tags x (bank z.1.keys h T))
  have hf := congrArg Prod.snd (tags x (bank z.1.keys h T))
  dsimp only at hd hf
  simp only [totalHit,hit,Bennett.Formula.eval,Bennett.Bin.eval,Bool.or_eq_true,
    Bool.and_eq_true,hd,hf,blank_ok,decide_eq_true_eq]
  rw [compare_ok _ _ _ _ (key_ok z h T x j),compare_ok _ _ _ (finishKey z j) (fun _ => rfl)]
  rw [matchAt,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  change _ ↔ _ = some (h (.inl (z.1.keys j.1)),z.1.candidate j,z.1.salt j) ∨
    _ = some (z.1.body j,z.1.salt j,TwoMarks.pad (z.1.pads.1 j) (z.1.candidate j))
  cases e : x.1.2.1 with
  | inl a => simp [derive,finishKey,laneLabels,flags,blankFinal,nullField]
  | inr a => cases a <;> simp [derive,finishKey,laneLabels,flags,blankFinal,nullField,or_comm]

theorem total_ok (x : Register p w) :
    (total z w).eval (values x (bank z.1.keys h T)) =
      mark (Stage.context z h T) z.1.candidate (laneLabels x.1.2.1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [total,anyOf_eval,mark,List.any_eq_true,fun i => totalHit_ok z h T x i]


end
end Frodo.Security.SeedOnly.UniformGate.Shadow
