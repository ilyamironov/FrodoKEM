import PackedEvalStep

/-! Composition of the binary rows. The guard for skip is tested first,
so an inactive submission never changes the denial history or probe. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k : ℕ}


abbrev Banks (p : Profile) (w u c k : ℕ) :=
  Unit ⊕ Fin (Compact.wires p w u) ⊕ (Fin (2*k+2) × TagPin p) ⊕ Fin (k+1) ⊕
    Unit ⊕ Slot u c ⊕ Slot u c ⊕ EndPin p w u

def bankMap (p : Profile) (w u c k : ℕ) : WireBit p w u c k ≃ Banks p w u c k where
  toFun
    | .on => .inl ()
    | .reg b => .inr (.inl (Compact.index p w u b))
    | .tag i b => .inr (.inr (.inl (i,b)))
    | .before i => .inr (.inr (.inr (.inl i)))
    | .last => .inr (.inr (.inr (.inr (.inl ()))))
    | .number i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .issued i => .inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))
    | .answer a => .inr (.inr (.inr (.inr (.inr (.inr (.inr a))))))
  invFun := Sum.elim (fun _ => .on)
    (Sum.elim (fun i => .reg ((Compact.index p w u).symm i))
      (Sum.elim (fun j => .tag j.1 j.2)
        (Sum.elim WireBit.before (Sum.elim (fun _ => .last)
          (Sum.elim WireBit.number (Sum.elim WireBit.issued WireBit.answer))))))
  left_inv i := by cases i <;> simp
  right_inv i := by rcases i with _|_|_|_|_|_|_|_ <;> simp

instance wireRank (p : Profile) (w u c k : ℕ) : Rank (WireBit p w u c k) :=
  Rank.transport (bankMap p w u c k).symm

def valid (d : Public p u c) : State p w u c → Prop
  | .inl (_,s) => supplied d s
  | .inr _ => True

variable [NeZero u] (d : Public p u c)

theorem valid_step (op : Opcode p) (x : State p w u c) (hx : valid d x) :
    valid d (step d op x) := by
  rcases x with ⟨r,s⟩ | j
  · change supplied d s at hx
    rw [step]
    cases dispatch r op with
    | challenge i =>
      rw [perform]
      split
      · exact supplied_add d s hx _
      · trivial
    | observe =>
      rw [perform]
      split
      · exact hx
      · trivial
    | transform =>
      rw [perform]
      split
      · trivial
      · exact hx
    | submit =>
      rw [perform]
      split
      · exact hx
      split
      · split
        · trivial
        split
        · exact hx
        · trivial
      · trivial
    | _ => exact hx
  · trivial

def active (op : Opcode p) : Row p w u c k :=
  match op with
  | .challenge => challenge d op
  | .observe => observe d op
  | .transform => lane d op
  | .decap ct => submit d op (some ct)
  | .submit => submit d op none
  | _ => stay d op (idle p)

def row (op : Opcode p) : Row p w u c k := fun i =>
  Mux (.var .on) (Mux (.var (.reg .skip)) (stay d op (idle p) i) (active d op i)) (again i)

theorem active_ok (op : Opcode p) (r : Cursors p w u) (s : Store p u c)
    (hs : supplied d s) (sk : r.skip = false) (i : WireBit p w u c k) :
    (active d op i).eval (live d r s) =
      encode d k (perform d op r s (dispatch r op)) i := by
  unfold dispatch; rw [sk]
  cases op with
  | challenge => exact challenge_ok d r s _ i
  | observe => exact observe_row_ok d r s _ i
  | transform => exact lane_row_ok d r s _ i
  | decap ct => exact submit_ok d r s hs _ (some ct) i
  | submit => exact submit_ok d r s hs _ none i
  | load j =>
    cases e : r.reply j <;> simp only [Bool.false_eq_true,ite_false,ite_true,e] <;>
      exact stay_ok d r s _ _ i
  | _ => exact stay_ok d r s _ _ i

theorem row_ok (op : Opcode p) (x : State p w u c) (hx : valid d x)
    (i : WireBit p w u c k) :
    (row d op i).eval (encode d (k+1) x) = encode d k (step d op x) i := by
  rcases x with ⟨r,s⟩ | j
  · rw [row,step,encode,mux_eval,ite_eq_left (by rfl),mux_eval]
    change (if r.skip then _ else _) = _
    cases sk : r.skip
    · exact active_ok d op r s hx sk i
    · unfold dispatch; rw [sk]
      exact stay_ok d r s _ _ i
  · rw [row,mux_eval,ite_eq_right (by simp [encode,Expr.eval,frozen])]
    cases i <;> rfl

def completeRow : EndPin p w u → Gate p w u c 0
  | .inr (.inl j) =>
    Mux (.var .on) (both (.var .last) (.var (.reg (.target j))))
      (.var (.answer (.inr (.inl j))))
  | i => .var (.answer i)

theorem complete_ok (x : State p w u c) (i : EndPin p w u) :
    (completeRow i).eval (encode d 0 x) = endBit (done x) i := by
  rcases x with ⟨r,s⟩|j
  · by_cases e : s.index = none <;> rcases i with _|_|_|_|_ <;>
      simp [completeRow,mux_eval,both,Expr.eval,encode,live,done,bits,e,endBit]
  · rcases i with _|_|_|_|_ <;> rfl

def layers : (ops : List (Opcode p)) → Net (WireBit p w u c ops.length) (EndPin p w u)
  | [] => .layer completeRow
  | op::xs => .seq (.layer (row d op)) (layers xs)

theorem layers_ok (ops : List (Opcode p)) (x : State p w u c) (hx : valid d x) :
    (layers d ops).eval (encode d ops.length x) = endBit (run d ops x) := by
  induction ops generalizing x with
  | nil => exact funext (complete_ok d x)
  | cons op xs ih =>
    rw [layers,Net.eval]
    have e : (Net.layer (row d op (k:=xs.length))).eval (encode d (xs.length+1) x) =
        encode d xs.length (step d op x) := funext (row_ok d op x hx)
    erw [e,run,ih _ (valid_step d op x hx)]

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
