import QCursorTape
import UniformTranslate
import QWordGateOp

/-! # Coherent source observations

A static sweep computes the selected bit into both measurement rails.
The ordinary cursor transition consumes it, and a second sweep erases
the measurement rails. Only the recorded cursor retains the result. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open StepCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}
namespace Observation
open Compact

abbrev Place (p : Profile) (w u : ℕ) (E : Type) (n : ℕ) :=
  StepCircuit.Layout (Socket p w u) Bool (Fin (w+1) ⊕ E) n
variable {E : Type} {n : ℕ} (e : Place p w u E n)

/-- Both controls and the target have disjoint physical addresses. -/
def tap (i : Fin (w+1)) (pol : Bool) : Local (Header p) n :=
  .ccx (e (.inl (.inl (.live (.target i),false)))) (e (.inr (.inl i)))
    (e (.inl (.inl (.measured,pol))))

def mask (i : Fin (w+1)) (pol : Bool) (v : Bits (w+1)) (x : Socket p w u → Bool) :=
  Function.update x (.measured,pol) (x (.measured,pol) ^^ (x (.live (.target i),false) && v i))

private theorem ccx_basis (i j k : Fin n) (ok : i ≠ k ∧ j ≠ k ∧ i ≠ j)
    (x : Register p n) (a : ℂ) :
    (Local.ccx i j k).run (EuclideanSpace.single x a) =
      EuclideanSpace.single (Local.toggle k (fun v => v.2 i && v.2 j) x) a := by
  simp only [Local.run,dite_eq_left ok,Local.toggleGate,EuclideanSpace.piLpCongrLeft_single]
  rfl

theorem tap_basis (i : Fin (w+1)) (pol : Bool) (h : Header p) (x : Socket p w u → Bool)
    (s : Bool → Bool) (z : Socket p w u → Bool) (v : Bits (w+1)) (rest : E → Bool) (a : ℂ) :
    (tap e i pol).run (EuclideanSpace.single (StepCircuit.encode e h x s z (Sum.elim v rest)) a) =
      EuclideanSpace.single (StepCircuit.encode e h (mask i pol v x) s z (Sum.elim v rest)) a := by
  unfold tap
  rw [ccx_basis _ _ _ (by simp [e.injective.eq_iff])]
  congr 1
  simp only [Local.toggle,StepCircuit.encode,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  by_cases on : (x (.live (.target i),false) && v i) = true
  · rw [ite_eq_left on]
    refine Prod.ext rfl ?_
    funext j
    obtain ⟨q,rfl⟩ := e.surjective j
    rcases q with ((b | (r | t)) | l)
    · by_cases he : b = (.measured,pol)
      · subst b
        simp only [Local.flip,mask,Function.update_self,Equiv.symm_apply_apply,Sum.elim_inl,on,Bool.xor_true]
      · simp only [Local.flip,mask,Function.update_apply,e.injective.eq_iff,Sum.inl.injEq,he,
          ite_false,Equiv.symm_apply_apply,Sum.elim_inl]
    all_goals simp [Local.flip,e.injective.eq_iff]
  · have off := Bool.eq_false_iff.mpr on
    have same : mask i pol v x = x := by simp [mask,off]
    rw [ite_eq_right on,same]

def pair (i : Fin (w+1)) : List (Op p n) :=
  [.localGate (tap e i false),.localGate (tap e i true)]

def sweep (xs : List (Fin (w+1))) := xs.flatMap (pair e)

private theorem both (r : Cursors p w u) (i : Fin (w+1)) (v : Bits (w+1))
    (b : Bool) (y : Bits (replyWidth p)) :
    mask i true v (mask i false v (inputs (bits r) (b,y))) =
      inputs (bits r) (b ^^ (decide (i = r.target) && v i),y) := by
  funext ⟨pin,pol⟩
  cases pin <;> cases pol <;> simp [mask,inputs,bits,drivePin]

variable (t : PrivateCoins.Tape p) (T : Table p)
theorem sweep_basis (xs : List (Fin (w+1))) (hx : xs.Nodup) (h : Header p)
    (r : Cursors p w u) (b : Bool) (y : Bits (replyWidth p)) (s : Bool → Bool)
    (z : Socket p w u → Bool) (v : Bits (w+1)) (rest : E → Bool) (a : ℂ) :
    Assembly.gate t T (block (sweep e xs)) (EuclideanSpace.single
      (StepCircuit.encode e h (inputs (bits r) (b,y)) s z (Sum.elim v rest)) a) =
      EuclideanSpace.single (StepCircuit.encode e h
        (inputs (bits r) (b ^^ (decide (r.target ∈ xs) && v r.target),y))
        s z (Sum.elim v rest)) a := by
  induction xs generalizing b with
  | nil => simp only [List.not_mem_nil,decide_false,Bool.false_and,Bool.xor_false]; rfl
  | cons i xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hx
    change Assembly.gate t T (block (sweep e xs))
      ((tap e i true).run ((tap e i false).run (EuclideanSpace.single
        (StepCircuit.encode e h (inputs (bits r) (b,y)) s z (Sum.elim v rest)) a))) = _
    rw [tap_basis,tap_basis,both,ih hd]
    by_cases he : i = r.target
    · subst i; simp [hn]
    · simp [he,Ne.symm he]

def collect := sweep e (List.finRange (w+1))

theorem collect_basis (h : Header p) (r : Cursors p w u) (b : Bool) (y : Bits (replyWidth p))
    (s : Bool → Bool) (z : Socket p w u → Bool) (v : Bits (w+1)) (rest : E → Bool) (a : ℂ) :
    Assembly.gate t T (block (collect e)) (EuclideanSpace.single
      (StepCircuit.encode e h (inputs (bits r) (b,y)) s z (Sum.elim v rest)) a) =
      EuclideanSpace.single (StepCircuit.encode e h
        (inputs (bits r) (b ^^ v r.target,y)) s z (Sum.elim v rest)) a := by
  rw [collect,sweep_basis _ _ _ _ (List.nodup_finRange _)]
  simp

/-- Only positive-polarity live sockets of the destination are written. -/
def write (z : Socket p w u → Bool) (r : Cursors p w u) : Socket p w u → Bool
  | (.live i,false) => z (dst i) ^^ bits r i
  | s => z s

variable [NeZero u]

private theorem unchanged (op : Opcode p) (x z : Socket p w u → Bool) (s : Bool → Bool)
    (j : Socket p w u) (hj : ∀ i, j ≠ dst i) (xs : List (Bit p w u)) :
    eval x s z (xs.flatMap (pairOps op)) j = z j := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [List.flatMap_cons,pairOps,eval,Gate.apply,one,hj,ih]

theorem write_ok (op : Opcode p) (r : Cursors p w u) (y : Reply p)
    (z : Socket p w u → Bool) :
    eval (inputs (bits r) y) (one ((bits r) .skip)) z (ops w u op) =
      write z (updateState op r y) := by
  funext j
  by_cases h : ∃ i, j = dst i
  · obtain ⟨i,rfl⟩ := h
    rw [ops,run_aux _ _ _ _ _ distinct,mux_ok]
    simp [all,dst,write]
  · have hj : ∀ i, j ≠ dst i := not_exists.mp h
    rw [ops,unchanged _ _ _ _ _ hj]
    rcases j with ⟨pin,pol⟩
    cases pin <;> cases pol <;> first | rfl | exact (hj _ rfl).elim

def gates : List (Op p n) := collect e ++ blockOps e .observe ++ collect e

theorem gates_basis (h : Header p) (r : Cursors p w u) (y : Bits (replyWidth p))
    (z : Socket p w u → Bool) (v : Bits (w+1)) (rest : E → Bool) (a : ℂ) :
    let x := inputs (bits r) (false,y)
    let s := one ((bits r) .skip)
    let next := updateState .observe r (v r.target,y)
    Assembly.gate t T (block (gates e)) (EuclideanSpace.single
      (StepCircuit.encode e h x s z (Sum.elim v rest)) a) =
      EuclideanSpace.single (StepCircuit.encode e h x s (write z next) (Sum.elim v rest)) a := by
  dsimp only
  rw [gates,Arithmetic.Schedule.block_append,Arithmetic.Schedule.block_append,collect_basis,
    Bool.false_xor,blockOps,physical_basis,write_ok,collect_basis,Bool.xor_self]

def listing (l : Place p w u E (n+1)) : Assembler.Listing p n := ⟨gates l, [], [], 0⟩
def code (l : Place p w u E (n+1)) := Assembler.emit (listing l)

theorem parse_code (l : Place p w u E (n+1)) :
    (parse n (code l)).boot = block (gates l) := by
  rw [code,Assembler.parse_emit]
  rfl

def count (p : Profile) (w u : ℕ) := 4*(w+1) + 2*Compact.wires p w u

private theorem sweep_cost (xs : List (Fin (w+1))) (q : ℕ) :
    (sweep e xs).length = 2*xs.length ∧
    ((sweep e xs).map (Op.physical q)).sum = 2*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    change (sweep e xs).length + 2 = _ ∧
      1 + (1 + ((sweep e xs).map (Op.physical q)).sum) = _
    rw [ih.1,ih.2,List.length_cons]
    constructor <;> omega

theorem gate_count : (gates e).length = count p w u := by
  unfold gates collect count
  rw [List.length_append,List.length_append,(sweep_cost e _ 0).1,
    List.length_finRange,block_length]
  omega

theorem gate_price (q : ℕ) :
    blockPhysical q (gates e) = count p w u + 1 := by
  have hb : blockPhysical q (blockOps e .observe) = 2*Compact.wires p w u + 1 := by
    rw [blockOps,(physical_cost _ _ _ _ 0 0 0).1,ops_length]
  unfold blockPhysical at *
  unfold gates collect count
  rw [List.map_append,List.map_append,List.sum_append,List.sum_append,
    (sweep_cost e _ q).2,List.length_finRange]
  omega

theorem code_bound (l : Place p w u E (n+1)) :
    (code l).length ≤ (3*n+6)*(count p w u+1) := by
  simpa [code,listing,Assembler.size,gate_count] using Assembler.emit_le (listing l)

/-- Width includes the private reply tail, cursor banks, one source work
word and k untouched spectator wires. The parser reserves its signal bit. -/
def width (p : Profile) (w u k : ℕ) :=
  Compact.width p w u + w + (Translate.spill p + k)

def layout (p : Profile) (w u k : ℕ) :
    Place p w u (Fin (Translate.spill p) ⊕ Fin k) (width p w u k + 1) :=
  let f := socketIndex p w u
  let j := (Equiv.sumCongr f ((Equiv.sumCongr finTwoEquiv.symm f).trans
    finSumFinEquiv)).trans finSumFinEquiv
  let g : (Fin (w+1) ⊕ Fin (Translate.spill p) ⊕ Fin k) ≃
      Fin ((w+1) + (Translate.spill p + k)) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  ((Equiv.sumCongr j g).trans finSumFinEquiv).trans (finCongr (by
    change Compact.width p w u + _ = _
    unfold width
    omega))

end Observation
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
