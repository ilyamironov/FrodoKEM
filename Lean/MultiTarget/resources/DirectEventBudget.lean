import DirectEventFinal

/-! Explicit wire and Boolean formula counts, including all copies of
the input and the programmed slot scans. Cell counts use the current
lookahead, with no product over record histories. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open NormalForm.BitCircuit
variable {k d : ℕ}

abbrev CellSum (p : Profile) (w u c k : ℕ) :=
  PortBit p w u c ⊕ Cut p w ⊕ Cursors p w u ⊕ (Fin (2*k+2) × Option (Tag p))
    ⊕ Fin (k+1) ⊕ Unit ⊕ (Fin u × Option (Fin c)) ⊕ (Fin u × Cipher p)

def enumerate (p : Profile) (w u c k : ℕ) : CellSum p w u c k → Cell p w u c k :=
  Sum.elim Cell.port (Sum.elim Cell.halted (Sum.elim Cell.cursor
    (Sum.elim (Function.uncurry Cell.tag) (Sum.elim Cell.before
      (Sum.elim (fun _ => Cell.last) (Sum.elim (Function.uncurry Cell.number)
        (Function.uncurry Cell.refusal)))))))

theorem covered (p : Profile) (w u c k : ℕ) :
    Function.Surjective (enumerate p w u c k) := by
  intro i
  cases i with
  | port a => exact ⟨.inl a,rfl⟩
  | halted a => exact ⟨.inr (.inl a),rfl⟩
  | cursor a => exact ⟨.inr (.inr (.inl a)),rfl⟩
  | tag i a => exact ⟨.inr (.inr (.inr (.inl (i,a)))),rfl⟩
  | before i => exact ⟨.inr (.inr (.inr (.inr (.inl i)))),rfl⟩
  | last => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl ()))))),rfl⟩
  | number i a => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (i,a))))))),rfl⟩
  | refusal i a => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (i,a))))))),rfl⟩

def widthBound (p : Profile) (w u c k : ℕ) := Fintype.card (CellSum p w u c k)

theorem small (p : Profile) (w u c k : ℕ) : Fintype.card (Cell p w u c k) ≤ widthBound p w u c k :=
  Fintype.card_le_of_surjective _ (covered p w u c k)

theorem width_mono (p : Profile) (w u c : ℕ) (h : k ≤ d) :
    widthBound p w u c k ≤ widthBound p w u c d := by
  simp only [widthBound,CellSum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have h' : 2*k+2 ≤ 2*d+2 := by omega
  have := Nat.mul_le_mul_right (Fintype.card (Option (Tag p))) h'
  omega

def testBound (p : Profile) (u c : ℕ) :=
  1 + u*c*2 + Fintype.card (Flag p) * (u*c*2+1+1)

def terminalBound (p : Profile) (w u c : ℕ) :=
  Fintype.card (Cut p w)*(testBound p u c + 1 + 1) +
  (Fintype.card (Cursors p w u)*(testBound p u c + 1 + 1) + 1) + 1

def rowBound (p : Profile) (w u c : ℕ) := Fintype.card (Key p w u c)*11+1

theorem mark_size (l : Labels p) :
    (markFormula (w:=w) (u:=u) (c:=c) l).size ≤ u*c*2 := by
  have one (j : Slot u c) : (slotFormula (w:=w) j l).size ≤ 1 := by
    rcases l with ⟨_|_,_|_⟩ <;> exact le_rfl
  have h := disj_size _ (slots u c) one
  rw [slot_count] at h
  exact h

theorem test_size (z : Cut p w) :
    (testFormula (u:=u) (c:=c) z).size ≤ testBound p u c := by
  unfold testBound
  cases z with
  | reject => exact Nat.zero_le _
  | result => change 1 ≤ _; omega
  | request z =>
    exact (mark_size z).trans (by omega)
  | transform =>
    rw [testFormula]
    refine le_trans (any_size _ (d:=u*c*2+1) ?_) (Nat.le_add_left _ _)
    intro x
    simp only [both,Expr.size,zero_add,add_zero]
    exact Nat.add_le_add_right (mark_size _) _

theorem terminal_size (p : Profile) (w u c : ℕ) :
    (terminal p w u c).size ≤ terminalBound p w u c := by
  simp only [terminal,terminalBound,both,either,Expr.size,zero_add,add_zero]
  refine Nat.add_le_add_right (Nat.add_le_add (any_size _ ?_)
    (Nat.add_le_add_right (any_size _ ?_) _)) _
  all_goals
    intro i
    simp only [Expr.size,zero_add,add_zero]
    exact Nat.add_le_add_right (test_size _) _

variable [NeZero u]

def cost (p : Profile) (w u c t : ℕ) :=
  t * (widthBound p w u c t * rowBound p w u c) + terminalBound p w u c

theorem circuit_size (ops : List (Opcode p)) (h : ops.length ≤ d) :
    (circuit (w:=w) (u:=u) (c:=c) ops).size ≤ ops.length *
      (widthBound p w u c d * rowBound p w u c) := by
  induction ops with
  | nil => simp [circuit,Net.size,Expr.size]
  | cons a xs ih =>
    rw [circuit,Net.size,Net.size]
    conv_rhs => rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    have le : xs.length ≤ d := (Nat.le_succ _).trans h
    refine Nat.add_le_add ?_ (ih le)
    refine (Finset.sum_le_sum (fun i _ => sendBit_size a i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((small ..).trans (width_mono _ _ _ _ le))

theorem detector_size (ops : List (Opcode p)) (h : ops.length ≤ d) :
    (detector w u c ops).size ≤ cost p w u c d := by
  rw [detector,Net.size,Net.size,Fintype.sum_unique]
  exact Nat.add_le_add ((circuit_size _ h).trans (Nat.mul_le_mul_right _ h))
    (terminal_size p w u c)

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
