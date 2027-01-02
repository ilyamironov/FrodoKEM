import WideRead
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

variable (z : Packet p u c) (h : Tape p) (T : Table p)

def padded (j : Readout.Slot u c) := TwoMarks.pad (z.1.pads.1 j) (z.1.candidate j)

def atSlot (i : Fin u) (j : Readout.Slot u c) : Gate p w u :=
  either
    (both (.var live) (both (digestEq i j.1)
      (both (messageEq (z.1.candidate j)) (saltEq (z.1.salt j)))))
    (both (cipherEq (z.1.body j,z.1.salt j))
      (Packed.Mux (.var live) (preEq (padded z j))
        (.bit (decide (z.1.fallback i = padded z j)))))

def requests : Gate p w u :=
  disj (fun i => both (.var (user i)) (disj (atSlot z i) (Readout.slots u c))) (List.finRange u)

def finalGate : Gate p w u :=
  both (eqBit (.var dirtyPin) false)
    (disj (fun i => both (.var (.inl (.inr (.inl i)))) (.var (workPin i))) (List.finRange (w+1)))

def detector : Gate p w u :=
  Packed.Mux (.var (.inl (.inl 0))) (.var lanePin)
    (Packed.Mux (.var (.inl (.inl 1))) (requests z) finalGate)

def dummy (p : Profile) : Figure5QuantumCPA.Addr p :=
  Shadow.derive (Vector.replicate _ 0) (Vector.replicate _ 0) (Vector.replicate _ 0)

def key : Packed.Decision p w u → Figure5QuantumCPA.Addr p
  | .request i ct (some y) => Shadow.derive (digest z h i) y.2.1 ct.2
  | _ => dummy p

def answer (x : Packed.Decision p w u) := privateCode p (h (key z h x))

variable [NeZero u] (l r : Bool) (b : Bits (w+1))
variable (i : Fin u) (ct : Cipher p) (v : Option (Derive p))

def chosen (x : Packed.Decision p w u) := pins z h T x (answer z h x) l r b

theorem slot_ok (j : Readout.Slot u c) :
    (atSlot z i j).eval (chosen z h T l r b (.request i ct v)) =
      let V := Stage.context z h T
      let a := v.map (fun y => (V.pk i,y.2.1,ct.2))
      matchAt V z.1.candidate
        ⟨a,some (ct.1,ct.2,(a.map V.tables.pre).getD (V.tables.fallback i))⟩ j := by
  apply Bool.eq_iff_iff.mpr
  simp only [atSlot,chosen,either,both,Packed.mux_eval,Expr.eval,live_ok,Bool.or_eq_true,
    Bool.and_eq_true,digestEq_ok,saltEq_ok,cipherEq_ok,matchAt,decide_eq_true_eq]
  cases v with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,false_and,false_or,ite_false,
      Option.map_none,Option.getD_none,reduceCtorEq,Option.some.injEq,Prod.mk.injEq,
      decide_eq_true_eq]
    change ((ct = (z.1.body j,z.1.salt j)) ∧ z.1.fallback i = padded z j) ↔
      ct.1 = z.1.body j ∧ ct.2 = z.1.salt j ∧ z.1.fallback i = padded z j
    rw [Prod.ext_iff,and_assoc]
  | some y =>
    simp only [Option.isSome_some,true_and,ite_true,preEq_ok,messageEq_ok,
      Option.map_some,Option.getD_some,Option.some.injEq,Prod.mk.injEq,answer,key,
      (privateCode p).injective.eq_iff]
    have eq : ct = (z.1.body j,z.1.salt j) ↔
        ct.1 = z.1.body j ∧ ct.2 = z.1.salt j := Prod.ext_iff
    rw [eq,and_assoc]
    rfl

theorem requests_ok :
    (requests z).eval (chosen z h T l r b (.request i ct v)) =
      let V := Stage.context z h T
      let a := v.map (fun y => (V.pk i,y.2.1,ct.2))
      mark V z.1.candidate
        ⟨a,some (ct.1,ct.2,(a.map V.tables.pre).getD (V.tables.fallback i))⟩ := by
  have e (j : Fin u) : chosen z h T l r b (.request i ct v) (user j) = decide (j = i) := rfl
  apply Bool.eq_iff_iff.mpr
  simp only [requests,disj_eval,both,Expr.eval,Bool.and_eq_true,e,decide_eq_true_eq,
    List.mem_finRange,true_and,exists_eq_left,slot_ok,mark,List.any_eq_true]

theorem detector_ok (x : Packed.Decision p w u) (m₀ m : Field p)
    (addr : Figure5QuantumCPA.Addr p) :
    let V := Stage.context z h T
    let lane := mark V z.1.candidate (laneLabels addr)
    (detector z).eval (chosen z h T lane (decide (m ≠ m₀)) b x) =
      evaluate V z.1.candidate m₀ m addr b (Packed.resolve V x) := by
  intro V lane
  cases x with
  | request i ct v => exact requests_ok z h T _ _ _ i ct v
  | transform => rfl
  | reject | result =>
    apply Bool.eq_iff_iff.mpr
    simp [detector,Packed.mux_eval,finalGate,both,eqBit,Expr.eval,disj_eval,dirtyPin,
      workPin,chosen,pins,Packed.endBit,Packed.resolve,evaluate]

end
end Frodo.Security.SeedOnly.UniformGate.WideRead
