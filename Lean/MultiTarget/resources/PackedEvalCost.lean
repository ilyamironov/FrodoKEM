import PackedEvalRows

/-! Explicit sizes of the Boolean layers and their reversible implementation.
The rank traverses disjoint sums and rectangular bit arrays only. -/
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


open Hardware QuantumSparseStorage.Reversible

def answerWidth (p : Profile) (w u : ℕ) :=
  2 + ((w+1) + (u + (latchWidth p + (1 + addressWidth p))))

def registerWidth (p : Profile) (w u c k : ℕ) :=
  let tagWidth := 4 + ((1 + addressWidth p) + replyWidth p)
  1 + (Compact.wires p w u + ((2*k+2)*tagWidth +
    ((k+1) + (1 + (u*c + (u*c + answerWidth p w u))))))

theorem end_size (p : Profile) (w u : ℕ) :
    Fintype.card (EndPin p w u) = answerWidth p w u := by
  simp only [EndPin,answerWidth,AddrPin,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,latchWidth]

theorem register_size (p : Profile) (w u c k : ℕ) :
    Fintype.card (WireBit p w u c k) = registerWidth p w u c k := by
  rw [Fintype.card_congr (bankMap p w u c k)]
  simp only [Banks,TagPin,AddrPin,Slot,GHS5.Slot,registerWidth,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_unit,Fintype.card_prod,answerWidth,latchWidth]

theorem register_le (p : Profile) (w u c : ℕ) (le : k ≤ n) :
    Fintype.card (WireBit p w u c k) ≤ registerWidth p w u c n := by
  rw [register_size]
  unfold registerWidth
  dsimp only
  gcongr

def gateSize (p : Profile) (u c : ℕ) := u*c*(latchWidth p*2+7)+15
def stage (p : Profile) (w u c n : ℕ) :=
  registerWidth p w u c n * (2 * gateSize p u c + 1)
def last (p : Profile) (w u : ℕ) := answerWidth p w u * 5

variable [NeZero u] (d : Public p u c)

theorem challenge_size (op : Opcode p) (i : WireBit p w u c k) :
    (challenge d op i).size ≤ u*c*5 := by
  rw [challenge,← slot_count u c]
  apply disj_size (d:=4)
  intro j
  simp only [issueRow,Expr.size,zero_add]
  have := transfer_size d op (some (false,challengeBits (d j))) 0 false (some j) i
  omega

theorem submit_size (op : Opcode p) (a : Option (Cipher p)) (i : WireBit p w u c k) :
    (submit d op a i).size ≤ u*c*(latchWidth p*2+2)+10 := by
  have h := denied_size d (w:=w) (k:=k+1) a
  have h₁ := transfer_size d op (some (false,decapBits none)) 0 false none i
  have h₂ := transfer_size d op none 2 true none i
  simp only [submit,Mux,tag,Expr.size,request_size,stay]
  omega

theorem active_size (op : Opcode p) (i : WireBit p w u c k) :
    (active d op i).size ≤ u*c*(latchWidth p*2+7)+10 := by
  have hs (a : Option (Cipher p)) := submit_size d op a i
  have hc := challenge_size d op i
  have ht := transfer_size d op (some (idle p)) 0 true none i
  have hf := transfer_size d op (some (false,(idle p).2)) 1 false none i
  have hb := transfer_size d op (some (true,(idle p).2)) 1 false none i
  have h := transfer_size d op (some (idle p)) 0 false none i
  have hm : u*c*5 ≤ u*c*(latchWidth p*2+7) := Nat.mul_le_mul_left _ (by omega)
  have hd : u*c*(latchWidth p*2+2) ≤ u*c*(latchWidth p*2+7) :=
    Nat.mul_le_mul_left _ (by omega)
  cases op with
  | challenge => rw [active]; omega
  | observe => simp only [active,observe,Mux,tag,Expr.size]; omega
  | transform => simp only [active,lane,Mux,transform,Expr.size]; omega
  | decap ct => rw [active]; specialize hs (some ct); omega
  | submit => rw [active]; specialize hs none; omega
  | _ => exact h.trans (by omega)

theorem row_size (op : Opcode p) (i : WireBit p w u c k) :
    (row d op i).size ≤ gateSize p u c := by
  have ha := active_size d op i
  have hs := transfer_size d op (some (idle p)) 0 false none i
  have he : (again i).size = 0 := by cases i <;> rfl
  simp only [row,Mux,Expr.size,stay,he,gateSize]
  omega

theorem cost_of_size {I O : Type} [Fintype O] (F : O → Expr I) {m b : ℕ}
    (sz : Fintype.card O ≤ m) (small : ∀ i, (F i).size ≤ b) :
    layerCost F ≤ m * (2*b+1) := by
  unfold layerCost
  refine le_trans (Finset.sum_le_sum (fun i _ =>
    show (clean (F i)).gates ≤ 2*b+1 from ?_)) ?_
  · rw [clean_cost]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (small i)) _
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ sz

theorem stage_le (op : Opcode p) (le : k ≤ n) :
    layerCost (row d op (w:=w) (k:=k)) ≤ stage p w u c n :=
  cost_of_size _ (register_le _ _ _ _ le) (row_size d op)

theorem last_le (p : Profile) (w u c : ℕ) [NeZero u] :
    layerCost (completeRow (p:=p) (w:=w) (u:=u) (c:=c)) ≤ last p w u := by
  apply cost_of_size (b:=2) _ (end_size p w u).le
  intro i
  rcases i with _|_|_|_|_ <;> simp [completeRow,Mux,both,Expr.size]

def device : (ops : List (Opcode p)) → Device (layers d (w:=w) ops).eval
  | [] => single completeRow
  | op::xs => (single (row d (w:=w) (k:=xs.length) op)).prepend (device xs)

def deviceTime (p : Profile) (w u c t : ℕ) :=
  t * (2 * (78 * stage p w u c t)) + 78 * last p w u

def deviceSpace (p : Profile) (w u c t : ℕ) :=
  t * ((3 * stage p w u c t + 2) + registerWidth p w u c t) + (3 * last p w u + 2)

theorem device_aux (ops : List (Opcode p)) (le : ops.length ≤ n) :
    (device d (w:=w) ops).gates ≤
      ops.length * (2 * (78 * stage p w u c n)) + 78 * last p w u ∧
    (device d (w:=w) ops).bits ≤
      ops.length * ((3 * stage p w u c n + 2) + registerWidth p w u c n) +
        (3 * last p w u + 2) := by
  induction ops with
  | nil =>
    have h := last_le p w u c
    simp only [List.length_nil,zero_mul,zero_add]
    exact ⟨Nat.mul_le_mul_left 78 h, (single_bits completeRow).le.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 2)⟩
  | cons op xs ih =>
    have le' : xs.length ≤ n := (Nat.le_succ _).trans le
    have h := stage_le d (w:=w) op le'
    have sz := register_le p w u c le'
    obtain ⟨a,b⟩ := ih le'
    let F := row d (w:=w) (k:=xs.length) op
    have fb : (device d (w:=w) (op :: xs)).bits =
        3 * layerCost F + 2 + (Fintype.card (WireBit p w u c xs.length) +
          (device d (w:=w) xs).bits) :=
      (Device.prepend_bits (single F) (device d (w:=w) xs)).trans
        (congrArg (· + (Fintype.card (WireBit p w u c xs.length) +
          (device d (w:=w) xs).bits)) (single_bits F))
    rw [fb]
    simp only [device,Device.prepend_gates,single_gates,List.length_cons,
      Nat.succ_mul xs.length]
    dsimp only [F]
    omega

theorem device_cost (ops : List (Opcode p)) (le : ops.length ≤ n) :
    (device d (w:=w) ops).gates ≤ deviceTime p w u c n ∧
    (device d (w:=w) ops).bits ≤ deviceSpace p w u c n := by
  obtain ⟨a,b⟩ := device_aux d (w:=w) ops le
  exact ⟨a.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _),
    b.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
