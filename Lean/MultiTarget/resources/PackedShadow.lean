import PackedDetector
import BitRowsCost
import BitSparseDemand

/-! A replacement encoding for a transform detector. The complete original
register, including both source ports, lives on work wires. The physical
header is available for queries. Only the digest prefix of the first
comparison depends on an oracle. -/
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

abbrev raw (p : Profile) (w : ℕ) := portWidth p + w
abbrev Pins (p : Profile) (u w : ℕ) := Fin (raw p w) ⊕ Fin (u * PackedDetector.F p)
abbrev Expr (p : Profile) (u w : ℕ) := Bennett.Formula (Pins p u w)

def address (p : Profile) (w : ℕ) (i : Fin (A p)) : Fin (raw p w) :=
  Fin.castAdd w (Fin.natAdd (keyBits p + rowBits p) (Fin.castAdd (PackedDetector.F p) i))

theorem address_ok (x : Register p w) (i : Fin (A p)) :
    binary p w x (address p w i) = privateAddr p x.1.2.1 i := by
  change concat (portCode p x.1,x.2) (Fin.castAdd _ _) = _
  erw [low]
  change concat ((pair (publicAddr p) (Function.Embedding.refl _)) x.1.1,concat (privateAddr p x.1.2.1,x.1.2.2)) (Fin.natAdd _ _) = _
  erw [high,low]

def values (x : Register p w) (r : Bits (u*PackedDetector.F p)) : Pins p u w → Bool :=
  Sum.elim (binary p w x) r

def compare (f : Fin (A p) → Expr p u w) : List (Fin (A p)) → Expr p u w
  | [] => .bit true
  | i::l => .join .and (.join .eq (.var (.inl (address p w i))) (f i)) (compare f l)

theorem compare_nodes (f : Fin (A p) → Expr p u w) (hf : ∀ i, (f i).nodes = 1)
    (l : List (Fin (A p))) : (compare f l).nodes = 4*l.length+1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [compare,Bennett.Formula.nodes,hf,ih,List.length_cons]; omega

theorem compare_ok (x : Register p w) (r : Bits (u*PackedDetector.F p))
    (f : Fin (A p) → Expr p u w) (a : Figure5QuantumCPA.Addr p)
    (hf : ∀ i, (f i).eval (values x r) = privateAddr p a i) :
    (compare f (List.finRange (A p))).eval (values x r) = true ↔ x.1.2.1 = a := by
  have calcEq (l : List (Fin (A p))) :
      (compare f l).eval (values x r) = true ↔
        ∀ i ∈ l, privateAddr p x.1.2.1 i = privateAddr p a i := by
    induction l with
    | nil => simp [compare,Bennett.Formula.eval]
    | cons i l ih =>
      have hx : values x r (.inl (address p w i)) = privateAddr p x.1.2.1 i := address_ok x i
      simp [compare,Bennett.Formula.eval,Bennett.Bin.eval,ih,hf,hx]
  rw [calcEq,← (privateAddr p).injective.eq_iff (a:=x.1.2.1) (b:=a)]
  simp only [List.mem_finRange,true_implies,funext_iff]

def derive (d m : Field p) (s : Salt p) : Figure5QuantumCPA.Addr p :=
  .inr (.inl (d,m,s))

theorem prefix_bits (d m : Field p) (s : Salt p) (i : Fin (A p)) (hi : i.val < PackedDetector.F p) :
    privateAddr p (derive d m s) i = privateCode p d ⟨i,hi⟩ := by
  have hd : i.val < (Figure5Wire.field d).length := by
    rw [Figure5Wire.field_length]
    unfold PackedDetector.F at hi
    omega
  rw [StructPort.Measured.private_bits]
  change Figure5LimitedEncoding.pad
    (Figure5Wire.field d ++ Figure5Wire.field m ++ Figure5Wire.field s) i.val =
      ((Figure5Wire.field d)[i.val]?).getD false
  rw [List.getElem?_eq_getElem hd,Figure5LimitedEncoding.pad,dite_eq_left (by
    simp only [List.length_append]; omega),List.getElem_append_left (by rw [List.length_append];omega),
    List.getElem_append_left hd]
  rfl

theorem suffix_bits (d e m : Field p) (s : Salt p) (i : Fin (A p)) (hi : ¬ i.val < PackedDetector.F p) :
    privateAddr p (derive d m s) i = privateAddr p (derive e m s) i := by
  have he : (Figure5Wire.field d).length = (Figure5Wire.field e).length := by simp
  have hd : (Figure5Wire.field d).length ≤ i.val := by
    rw [Figure5Wire.field_length]; unfold PackedDetector.F at hi; omega
  change Figure5LimitedEncoding.pad
    (Figure5Wire.field d ++ Figure5Wire.field m ++ Figure5Wire.field s) i.val =
    Figure5LimitedEncoding.pad
    (Figure5Wire.field e ++ Figure5Wire.field m ++ Figure5Wire.field s) i.val
  simp only [List.append_assoc,Figure5LimitedEncoding.pad]
  split
  · rename_i h
    rw [dite_eq_left (by simpa only [List.length_append,←he] using h),
      List.getElem_append_right hd,List.getElem_append_right (he.symm.trans_le hd)]
    simp [he]
  · rename_i h
    rw [dite_eq_right (by simpa only [List.length_append,←he] using h)]
    simp [he]

variable (z : Packet p u c)
def key (j : Readout.Slot u c) (i : Fin (A p)) : Expr p u w :=
  if h : i.val < PackedDetector.F p then .var (.inr (finProdFinEquiv (j.1,⟨i,h⟩)))
  else .bit (privateAddr p (derive (Vector.replicate _ 0) (z.1.candidate j) (z.1.salt j)) i)

def finishKey (j : Readout.Slot u c) : Figure5QuantumCPA.Addr p :=
  .inr (.inr (z.1.body j,z.1.salt j,TwoMarks.pad (z.1.pads.1 j) (z.1.candidate j)))

def hit (j : Readout.Slot u c) : Expr p u w :=
  .join .or (compare (key z j) (List.finRange _))
    (compare (fun i => .bit (privateAddr p (finishKey z j) i)) (List.finRange _))

def test (w : ℕ) : Expr p u w := anyOf (hit z) (Readout.slots u c)

def size (p : Profile) (u c : ℕ) := u*c*(8*A p+4)+1

theorem nodes (w : ℕ) : (test z w).nodes = size p u c := by
  have h (j : Readout.Slot u c) : (hit z j : Expr p u w).nodes = 8*A p+3 := by
    have h1 (i) : (key z j i : Expr p u w).nodes = 1 := by unfold key; split <;> rfl
    rw [hit,Bennett.Formula.nodes,compare_nodes _ h1,compare_nodes _ (fun _ => rfl),
      List.length_finRange]
    omega
  rw [test,anyOf_nodes _ _ _ h,slot_count]
  rfl

variable (h : Tape p) (T : Table p)

theorem key_ok (x : Register p w) (j : Readout.Slot u c) (i : Fin (A p)) :
    (key z j i).eval (values x (bank z.1.keys h T)) = privateAddr p
      (derive (h (.inl (z.1.keys j.1))) (z.1.candidate j) (z.1.salt j)) i := by
  unfold key
  split
  · rename_i hi
    rw [prefix_bits _ _ _ _ hi]
    simp only [Bennett.Formula.eval,values,Sum.elim_inr,BitRecord.Reply.Digest.bank,
      Function.comp_apply,BitRecord.Reply.Digest.pick,Equiv.symm_apply_apply,Fetch.bit]
  · rename_i hi
    exact suffix_bits _ _ _ _ _ hi

variable [NeZero u]
theorem hit_ok (x : Register p w) (j : Readout.Slot u c)
    (nz : z.1.salt j ≠ Vector.replicate _ 0) :
    (hit z j).eval (values x (bank z.1.keys h T)) =
      matchAt (Stage.context z h T) z.1.candidate (laneLabels x.1.2.1) j := by
  apply Bool.eq_iff_iff.mpr
  rw [hit,Bennett.Formula.eval,Bennett.Bin.eval,Bool.or_eq_true,
    compare_ok _ _ _ _ (key_ok z h T x j),compare_ok _ _ _ (finishKey z j) (fun _ => rfl)]
  have ne := Ne.symm nz
  rw [matchAt,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  change _ ↔ _ = some (h (.inl (z.1.keys j.1)),z.1.candidate j,z.1.salt j) ∨
    _ = some (z.1.body j,z.1.salt j,TwoMarks.pad (z.1.pads.1 j) (z.1.candidate j))
  cases e : x.1.2.1 with
  | inl a => simp [derive,finishKey,laneLabels,ne]
  | inr a => cases a <;> simp [derive,finishKey,laneLabels,ne]

theorem test_ok (x : Register p w) (nz : ∀ j, z.1.salt j ≠ Vector.replicate _ 0) :
    (test z w).eval (values x (bank z.1.keys h T)) =
      mark (Stage.context z h T) z.1.candidate (laneLabels x.1.2.1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,anyOf_eval,mark,List.any_eq_true,fun i => hit_ok z h T x i (nz i)]

end
end Frodo.Security.SeedOnly.UniformGate.Shadow
