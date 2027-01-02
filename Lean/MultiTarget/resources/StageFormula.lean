import StageKeys

/-! Public staging of an adaptive readout.

Each input test uses at most two private rows, selected by the public
packet and the port. Header comparisons emit only the tests that can set
the output flag. The gate counts below sum across all possible outputs.

`prepareFormula_eval` reconstructs the whole logical input, including both
types of slot comparison and all challenge and decapsulation ports. It
requires no promise on the circuit's source state. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell RewindAmplify Simulation PrivateCoins Assembly MatrixOracle
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout NormalForm.BitCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d H n k u c : ℕ}

variable {I : Type}

/-- Preserve the reader's order and omit every identically false term. -/
def activeRows {A : Type} [Fintype A] [Rank A] (f : A → Bool) :=
  (Rank.ordered A).filter f

private theorem disj_exact {A : Type} (f : A → Expr I) (xs : List A)
    (h : ∀ a, (f a).size = d) : (disj f xs).size = xs.length*(d+1) := by
  induction xs with
  | nil => simp [disj,Expr.size]
  | cons a xs ih =>
    simp only [disj,either,Expr.size,List.length_cons,Nat.succ_mul,h,ih]
    omega

/-- Each row contributes to exactly one output, irrespective of the number
of possible outputs. This includes outputs whose disjunction is empty. -/
theorem activeRows_total {A D : Type} [Fintype A] [Rank A] [Fintype D]
    (fs : D → A → Bool) (target : A → D)
    (h : ∀ y x, fs y x = true ↔ target x = y) :
    ∑ y, (activeRows (fs y)).length = Fintype.card A := by
  suffices ∀ xs : List A, ∑ y, (xs.filter (fs y)).length = xs.length by
    exact (this (Rank.ordered A)).trans (Rank.length_ordered A)
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have step (y : D) : ((x::xs).filter (fs y)).length =
        (xs.filter (fs y)).length + if target x = y then 1 else 0 := by
      simp only [List.filter_cons,h]
      split <;> simp
    simp only [step,Finset.sum_add_distrib,ih]
    simp

def headerBit (sel : Header p → I) (f : Flag p) : Expr I :=
  disj (fun j => .var (sel j)) (activeRows (fun j : Header p =>
    decide (Source.Adaptive.Readout.pair (laneLabels j.2.1) = f)))

theorem headerBit_size (sel : Header p → I) (f : Flag p) :
    (headerBit sel f).size = (activeRows (fun j : Header p =>
      decide (Source.Adaptive.Readout.pair (laneLabels j.2.1) = f))).length := by
  unfold headerBit
  rw [disj_exact (d:=0) _ _ (fun _ => rfl),Nat.mul_one]

theorem headerBit_group_size (sel : Header p → I) :
    ∑ f, (headerBit sel f).size = Fintype.card (Header p) := by
  simp only [headerBit_size]
  exact activeRows_total _ (fun j : Header p =>
    Source.Adaptive.Readout.pair (laneLabels j.2.1)) (fun _ _ => decide_eq_true_iff)

abbrev Raw (p : Profile) (w H : ℕ) := Fin (MatrixOracle.slots p) ⊕ Fin (w+1) ⊕ Unit ⊕
  Fin (H * Physical.entryWidth p w) ⊕ Header p

def oneHot (j : Header p) : Raw p w H := .inr (.inr (.inr (.inr j)))
def coords (x : Physical.Label p w n) :=
  (Source.Translate.reorder p w (Control.visible _ _ n x).2.1).1

def raw (h : Tape p) (T : Table p) (b : Field p) (e : Physical.Entry p w)
    (H : ℕ) (x : Physical.Label p w n) : Raw p w H → Bool
  | .inl j => Fetch.saved (MatrixOracle.index p) h T j
  | .inr (.inl i) => (Control.visible _ _ n x).2.1.2.2.2 i
  | .inr (.inr (.inl _)) => decide ((Control.visible _ _ n x).1 ≠ b)
  | .inr (.inr (.inr (.inl i))) => Physical.records e H x i
  | .inr (.inr (.inr (.inr j))) => decide (coords x = j)

variable [NeZero u] (z : Packet p u c)

def prepareFormula (_b : Field p) : Input p w u c H → Expr (Raw p w H)
  | .inr j => .var (.inr (.inr (.inr (.inl j))))
  | .inl (.inl a) => loadExpr Sum.inl (loadAt z a)
  | .inl (.inr (.inl a)) => matchExpr Sum.inl (matchAt z a)
  | .inl (.inr (.inr (.inl f))) => headerBit oneHot f
  | .inl (.inr (.inr (.inr (.inl i)))) => .var (.inr (.inl i))
  | .inl (.inr (.inr (.inr (.inr _)))) => eqBit (.var (.inr (.inr (.inl ())))) false

theorem prepareFormula_eval (h : Tape p) (T : Table p) (b : Field p) (e : Physical.Entry p w)
    (x : Physical.Label p w n) :
    (fun i => (prepareFormula z b i).eval (raw h T b e n x)) =
      packed (original (context z h T) z.1.candidate b x) e x := by
  have hx : raw h T b e n x ∘ Sum.inl = Fetch.saved (MatrixOracle.index p) h T := rfl
  funext i
  rcases i with (a|⟨j,v⟩|f|i|i)|i
  · rw [prepareFormula,loadExpr_eval Sum.inl (raw h T b e n x) h T _ hx,
      loadAt_eval (w:=w) z a h T b]
    rfl
  · rw [prepareFormula,matchExpr_eval Sum.inl (raw h T b e n x) h T _ hx,
      matchAt_eval (w:=w) z (j,v) h T b]
    cases v <;> rfl
  · apply Bool.eq_iff_iff.mpr
    rw [prepareFormula,headerBit,disj_eval]
    simp only [activeRows,List.mem_filter,Rank.mem_ordered,true_and,Expr.eval,oneHot,raw,
      decide_eq_true_eq,exists_eq_right']
    exact decide_eq_true_iff.symm
  · rfl
  · simp [prepareFormula,eqBit,Expr.eval,raw,packed,original,env]
  · rfl

def bitBudget (p : Profile) := 2*(p.secBytes*4)+1 + Fintype.card (Header p)

theorem prepareFormula_size (b : Field p) (i : Input p w u c H) :
    (prepareFormula z b i).size ≤ bitBudget p := by
  rcases i with (a|a|f|i|i)|i
  · rw [prepareFormula]
    exact (loadExpr_size _ _).trans (by unfold bitBudget; omega)
  · rw [prepareFormula]
    exact (matchExpr_size _ _).trans (by unfold bitBudget; omega)
  · rw [prepareFormula,headerBit_size]
    refine le_trans ((List.length_filter_le _ _).trans (Rank.length_ordered _).le) ?_
    unfold bitBudget
    omega
  · exact Nat.zero_le _
  · simp only [prepareFormula,eqBit,Expr.size,bitBudget]
    omega
  · exact Nat.zero_le _

/-- A fallback or slot needs just one comparison for each possible digest.
A candidate needs two comparisons and a conjunction per digest and reply. -/
def digestCost (p : Profile) := Fintype.card (Field p) * (p.secBytes*4)
def deriveCost (p : Profile) := Fintype.card (Field p) *
  (Fintype.card (Field p) * (2*(p.secBytes*4)+1))
def userCost (p : Profile) :=
  Fintype.card (Source.Cipher p) * (digestCost p + Fintype.card (Derive p) * deriveCost p)

variable (sel : Fin (MatrixOracle.slots p) → I)

theorem request_group_size (pk : Pub p) (fb : Field p) (arg : Option (Field p × Salt p)) :
    ∑ y : Source.Adaptive.Readout.Data p,
      (loadExpr sel (requestKey pk fb arg (requestData y))).size =
        if arg.isSome then deriveCost p else digestCost p := by
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  have h (d y : Field p) :
      (loadExpr sel (requestKey pk fb arg (requestData (some (.inr (d,y)))))).size =
        if arg.isSome then 2*(p.secBytes*4)+1 else if fb = y then p.secBytes*4 else 0 := by
    rcases arg with _|⟨m,s⟩
    · by_cases eq : fb = y <;>
        simp [requestData,requestKey,eq,loadExpr,matchExpr,Expr.size,rowExpr_size]
    · simp only [requestData,requestKey,loadExpr,Source.Adaptive.Readout.both,Expr.size,
        rowExpr_size,Option.isSome_some,ite_true]
      omega
  rw [Fintype.sum_prod_type (fun e : Field p × Field p =>
    (loadExpr sel (requestKey pk fb arg (requestData (some (.inr e))))).size)]
  simp only [h]
  cases arg <;> simp only [requestData,requestKey,loadExpr,matchExpr,Expr.size,deriveCost,
    digestCost,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_true,ite_false,
    Fintype.sum_ite_eq,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_zero,Nat.zero_add]

theorem load_group_size :
    ∑ a : Address p u c × Source.Adaptive.Readout.Data p,
      (loadExpr sel (loadAt z a)).size = u * userCost p := by
  rw [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_sum_type]
  have requests (i : Fin u) :
      ∑ q : Source.Cipher p × Option (Derive p),
        ∑ y : Source.Adaptive.Readout.Data p,
          (loadExpr sel (loadAt z (some (.inr (i,q)),y))).size = userCost p := by
    rw [Fintype.sum_prod_type]
    simp only [loadAt,request_group_size]
    simp only [Fintype.sum_option,requestArg,Option.map_none,
      Option.map_some,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,
      ite_true,Finset.sum_const,Finset.card_univ,smul_eq_mul,userCost]
  rw [Fintype.sum_prod_type (fun e : Fin u × Source.Cipher p × Option (Derive p) =>
    ∑ y : Source.Adaptive.Readout.Data p, (loadExpr sel (loadAt z (some (.inr e),y))).size)]
  simp only [requests,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin]
  simp only [loadAt,knownKey,loadExpr,matchExpr,Expr.size,Finset.sum_const_zero,Nat.zero_add]

theorem match_group_size (j : Source.Adaptive.Readout.Slot u c) :
    ∑ y : Derive p ⊕ Final p, (matchExpr sel (matchAt z (j,y))).size = digestCost p := by
  have h (d : Field p) (v : Field p × Salt p) :
      (matchExpr sel (matchAt z (j,.inl (d,v)))).size =
        if v = ((slotData z j).2.2.2.2,(slotData z j).1) then p.secBytes*4 else 0 := by
    simp only [matchAt,matchTest]
    split <;> simp [matchKey,matchExpr,Expr.size,rowExpr_size]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [h]
  simp only [digestCost,matchAt,matchTest,matchKey,matchExpr,Expr.size,Fintype.sum_ite_eq',
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_zero,Nat.add_zero]

/-- All nonconstant tests at the input layer. Each header belongs to just
one flag. The free-message test costs one LUT, and work and history wires
need no LUTs. -/
def prepareSize (p : Profile) (u c : ℕ) :=
  u * userCost p + (u*c * digestCost p + (Fintype.card (Header p) + 1))

theorem prepareFormula_total (b : Field p) :
    (Net.layer (prepareFormula (w:=w) (H:=H) z b)).size = prepareSize p u c := by
  let F := prepareFormula (w:=w) (H:=H) z b
  let wire : Fin (MatrixOracle.slots p) → Raw p w H := Sum.inl
  have loads : ∑ a : Address p u c × Source.Adaptive.Readout.Data p,
      (F (.inl (.inl a))).size = u * userCost p := load_group_size z wire
  have slots : ∑ a : Source.Adaptive.Readout.Slot u c × (Derive p ⊕ Final p),
      (F (.inl (.inr (.inl a)))).size = u*c * digestCost p := by
    rw [Fintype.sum_prod_type]
    simp only [F,prepareFormula,match_group_size,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      Source.Adaptive.Readout.Slot,GHS5.Slot,Fintype.card_prod,Fintype.card_fin]
  have headers : ∑ y : Flag p, (F (.inl (.inr (.inr (.inl y))))).size =
      Fintype.card (Header p) :=
    headerBit_group_size (oneHot (p:=p) (w:=w) (H:=H))
  change (∑ i, (F i).size) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,
      Fintype.sum_sum_type,Fintype.sum_sum_type,headers,loads,slots]
  simp only [F,prepareFormula,eqBit,Expr.size,prepareSize,Finset.sum_const_zero,
    Nat.zero_add,Nat.add_zero,Fintype.sum_unique]

end
end Frodo.Security.SeedOnly.UniformGate.Stage
