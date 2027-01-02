import PackedShadow

/-! Recognize the inactive labels of a transform from the length markers
of the padded encoding. The shorter marker is a payload bit on a final
address, so its value alone is insufficient. -/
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

open private Figure5QuantumCPA.pk_len Figure5QuantumCPA.derive_len
  Figure5QuantumCPA.finish_len Figure5QuantumCPA.shapes from SecurityProofs.Quantum.Figure5.QuantumXOF

def pkPos (p : Profile) : Fin (A p) :=
  ⟨8*p.pkBytes, by unfold A Figure5LimitedEncoding.bits Figure5LimitedEncoding.extra; omega⟩
def lastPos (p : Profile) : Fin (A p) :=
  ⟨8*(p.packedBytes 8 p.n+p.packedBytes 8 8)+8*p.saltBytes+8*p.secBytes, by
    unfold A Figure5LimitedEncoding.bits Figure5LimitedEncoding.extra; omega⟩

def inactiveD (p : Profile) (u w : ℕ) : Expr p u w :=
  .join .or (.var (.inl (address p w (pkPos p)))) (.var (.inl (address p w (lastPos p))))

def inactiveF (p : Profile) (u w : ℕ) : Expr p u w :=
  .join .eq (.var (.inl (address p w (lastPos p)))) (.bit false)

def flags : Figure5QuantumCPA.Addr p → Bool × Bool
  | .inl _ => (true,true)
  | .inr (.inl _) => (false,true)
  | .inr (.inr _) => (true,false)

theorem tags (x : Register p w) (r : Bits (u * PackedDetector.F p)) :
    ((inactiveD p u w).eval (values x r),(inactiveF p u w).eval (values x r)) =
      flags x.1.2.1 := by
  change (binary p w x (address p w (pkPos p)) || binary p w x (address p w (lastPos p)),
          binary p w x (address p w (lastPos p)) == false) = _
  rw [address_ok,address_ok]
  change (Figure5LimitedEncoding.pad (serialized p x.1.2.1) (pkPos p).val ||
          Figure5LimitedEncoding.pad (serialized p x.1.2.1) (lastPos p).val,
          Figure5LimitedEncoding.pad (serialized p x.1.2.1) (lastPos p).val == false) = _
  have hd := (Figure5QuantumCPA.shapes p).1
  have hf := (Figure5QuantumCPA.shapes p).2
  cases e : x.1.2.1 with
  | inl a =>
    simp [Figure5LimitedEncoding.pad,pkPos,lastPos,Figure5QuantumCPA.pk_len,flags,
      not_lt_of_ge hf.le,hf.ne.symm]
  | inr a => cases a with
    | inl a =>
      have h := hd.trans hf
      simp [Figure5LimitedEncoding.pad,pkPos,lastPos,Figure5QuantumCPA.derive_len,flags,
        not_lt_of_ge h.le,not_lt_of_ge hd.le,hd.ne.symm,h.ne.symm]
    | inr a =>
      simp [Figure5LimitedEncoding.pad,lastPos,Figure5QuantumCPA.finish_len,flags]

abbrev nullField (p : Profile) : Field p := Vector.replicate _ 0

def blankDigest (i : Fin u) : List (Fin (PackedDetector.F p)) → Expr p u w
  | [] => .bit true
  | b::l => .join .and (.join .eq (.var (.inr (finProdFinEquiv (i,b))))
      (.bit (privateCode p (nullField p) b))) (blankDigest i l)

theorem blank_nodes (i : Fin u) (l : List (Fin (PackedDetector.F p))) :
    (blankDigest i l : Expr p u w).nodes = 4*l.length+1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [blankDigest,Bennett.Formula.nodes,ih,List.length_cons]; omega

variable (z : Packet p u c) (h : Tape p) (T : Table p)

theorem blank_ok (x : Register p w) (i : Fin u) :
    (blankDigest i (List.finRange (PackedDetector.F p))).eval (values x (bank z.1.keys h T)) = true ↔
    nullField p = h (.inl (z.1.keys i)) := by
  have allBits (l : List (Fin (PackedDetector.F p))) :
      (blankDigest i l).eval (values x (bank z.1.keys h T)) = true ↔
        ∀ b ∈ l, privateCode p (h (.inl (z.1.keys i))) b = privateCode p (nullField p) b := by
    induction l with
    | nil => simp [blankDigest,Bennett.Formula.eval]
    | cons a l ih =>
      simp only [blankDigest,Bennett.Formula.eval,Bennett.Bin.eval,Bool.and_eq_true,
        beq_iff_eq,ih,List.forall_mem_cons]
      simp only [values,Sum.elim_inr,BitRecord.Reply.Digest.bank,Function.comp_apply,
        BitRecord.Reply.Digest.pick,Equiv.symm_apply_apply,Fetch.bit]
  rw [allBits,← (privateCode p).injective.eq_iff (a:=nullField p),eq_comm (a:=privateCode p (nullField p))]
  simp only [List.mem_finRange,true_implies,funext_iff]


end
end Frodo.Security.SeedOnly.UniformGate.Shadow
