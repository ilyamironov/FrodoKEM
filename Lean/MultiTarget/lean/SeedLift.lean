import SeedLive

/-! Replace adaptive challenge reads while retaining the sampled cell permutations.
Allow every message and salt at every issuance. Both computations occupy at most
the number of public seed reads plus the number of previously issued slots.
The centered bound adds squared losses before taking a single square root. -/
namespace Frodo.Security.SeedOnly
open GHS5 QuantumDecapInstrument QuantumPuncture QuantumDecapInstrument.Sequence
open Rewind.Online
open QuantumChallengeCell (emptyInit emptyInit_unit frame sampleFrame)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]

open Finset
set_option warn.classDefReducibility false
private def charge (d e : ℝ) (n : ℕ) : ℝ := d^2/2 + n*e

private theorem charge_step (d e : ℝ) {U : Finset (GHS5.Slot u c)} {j : GHS5.Slot u c} (hj : j ∈ U) :
    charge d e (U.erase j).card + e =
    charge d e U.card := by
  have eq := congrArg (Nat.cast (R := ℝ)) (erased_card hj)
  simp only [Nat.cast_add,Nat.cast_one] at eq
  rw [charge,charge,← eq]
  ring

private theorem charge_low (d e : ℝ) (n : ℕ) (nn : 0 ≤ e) : d^2/2 ≤ charge d e n :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) nn)

private theorem read_step {q g u total : ℕ} (r : q+g+u ≤ total) (h : 0 < g) :
    q+1+(g-1)+u ≤ total := by omega
private theorem issue_step {q g u u' total : ℕ} (r : q+g+u ≤ total) (h : u'+1=u) :
    q+1+g+u' ≤ total := by omega
private theorem read_cap {q g u total : ℕ} (r : q+g+u ≤ total) : q ≤ total := by omega
attribute [local instance 2000] Classical.typeDecidableEq

variable (T : Tables u D M S C M) (pk : Fin u → D) (enc : D → M → R → C)

variable (dummy : GHS5.Slot u c → M) (b : Bool) (z : R) [Nonempty S]

open Rewind
section Lift

variable {X I A : Type} [Fintype X] [Fintype I] [Fintype A] [Nonempty A]

private theorem promote {q cap : ℕ} (v : Ket X R I) (n : q ≤ cap)
    (sv : Rewind.Sparse.supported ∅ q v) : Rewind.Sparse.supported ∅ cap v :=
  fun db i big => sv db i (n.trans_lt big)

private theorem account {q : ℕ} (v : Ket X R I) (x : X)
    (sv : Rewind.Sparse.supported (insert x ∅) q v) :
    Rewind.Sparse.supported ∅ (q+1) v := by
  intro db i large
  apply sv
  have h : (Rewind.Sparse.live ∅ db).card ≤ (Rewind.Sparse.live (insert x ∅) db).card + 1 := by
    apply le_trans _ (card_insert_le x _)
    apply card_le_card
    intro y hy
    by_cases e : y=x
    · exact mem_insert.mpr (.inl e)
    · apply mem_insert_of_mem
      simp [Rewind.Sparse.live,e] at hy ⊢
      exact hy
  exact Nat.lt_of_succ_lt_succ (large.trans_le h)

private theorem cut_support {q : ℕ} {v : Ket X R I} (sv : Rewind.Sparse.supported ∅ q v)
    {B : Type} (p : I × DB X R → B) (o : B) :
    Rewind.Sparse.supported ∅ q (part p o v) := by
  intro db i big
  simp [sv db i big]

private theorem all_addresses {q : ℕ} (a : A ↪ X) (v w : Ket X R I)
    (P Q : A → R → ℝ) (d k e : ℝ) (hd : 0 ≤ d)
    (sv : Rewind.Sparse.supported ∅ q v) (sw : Rewind.Sparse.supported ∅ q w)
    (small : CellRead.weight R ≤ 1/2)
    (ih : ∀ j r,
      d * |(2*P j r - ‖sampleFrame (a j) r v‖^2) - (2*Q j r - ‖honest (a j) z r w‖^2)| ≤
        ‖sampleFrame (a j) r v - honest (a j) z r w‖^2 +
        k*‖sampleFrame (a j) r v‖^2 + e*‖honest (a j) z r w‖^2) :
    d * |(2*((∑ j, ∑ r, P j r)/Fintype.card A) - ‖v‖^2) -
        (2*((∑ j, ∑ r, Q j r)/Fintype.card A) - ‖w‖^2)| ≤
      ‖v-w‖^2 + (k + alpha R q 1 (Fintype.card A))*‖v‖^2 +
        (e + beta R q 1 (Fintype.card A))*‖w‖^2 := by
  have h := combine_ask a ∅ z v w P Q d k e hd sv sw
    (show (∅ : Finset X).card < 1 by simp) Fintype.card_pos small (fun j _ => ih j)
  simpa only [show Rewind.Sparse.available a ∅ = univ by simp [Rewind.Sparse.available],
    card_univ] using h

end Lift

private theorem centered (a : Code u c D M S R C M Z)
    {U : Finset (GHS5.Slot u c)} {g h d : ℕ} (cap : Bounded a U g h d)
    (l : History u C S) (v w : Ket (D × M × S) R Z)
    (q total : ℕ) (room : q + g + U.card ≤ total)
    (sv : Rewind.Sparse.supported ∅ q v) (sw : Rewind.Sparse.supported ∅ q w)
    (small : CellRead.weight R ≤ 1/2) (e : ℝ) (he : 0 ≤ e) :
    e * |(2 * roll T pk enc dummy b z true a l v - ‖v‖^2) -
      (2 * roll T pk enc dummy b z false a l w - ‖w‖^2)| ≤ ‖v-w‖^2 +
      charge e (alpha R total 1 (Fintype.card (M × S))) U.card * ‖v‖^2 +
      charge e (beta R total 1 (Fintype.card (M × S))) U.card * ‖w‖^2 := by
  induction a generalizing U g h d l v w q with
  | done E =>
    rw [roll,roll]
    apply (terminal (E ×ˢ univ) v w e he).trans
    have nn : 0 ≤ (Fintype.card (M × S) : ℝ) - (1:ℕ) + 1 := by simp; positivity
    rw [mul_add,←add_assoc]
    apply add_le_add (add_le_add le_rfl ?_) ?_
    · exact mul_le_mul_of_nonneg_right (charge_low e _ U.card (by unfold alpha; positivity)) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (charge_low e _ U.card (by unfold beta; positivity)) (sq_nonneg _)
  | gate A a ih =>
    have H := ih cap l _ _ q room (sv.compute A) (sw.compute A)
    simpa only [roll,compute_size,compute_diff] using H
  | final p a ih =>
    let A := fixedQuery p T.final
    have H := ih cap.2 l _ _ q room (sv.compute A) (sw.compute A)
    simpa only [roll,compute_size,compute_diff,A] using H
  | pair p a ih =>
    let P := seedPort T.pre p
    let A := Rewind.Frame.gRead P
    have H := ih cap.2 l (A v) (A w) (q+1) (read_step room cap.1)
      (sv.query P) (sw.query P)
    rw [← A.map_sub,A.norm_map,A.norm_map,A.norm_map] at H
    exact H
  | observe p a ih =>
    rw [roll,roll]
    have sub (i : Z) := ih i (cap i) l (Measured.visible p v i) (Measured.visible p w i) q room
      (cut_support sv (fun x => p x.1) i) (cut_support sw (fun x => p x.1) i)
    have H := sum_centered e _ _ he _ _ _ _ _ sub
    rw [visible_size,visible_size,visible_diff] at H
    exact H
  | decap i ct s a ih =>
    rw [roll,roll]
    split
    · exact ih none (cap.2 none) l v w q room sv sw
    · let p := fun zd : Z × DB (D × M × S) R => QuantumExtract.extraction (fibers enc (pk i) ct s) zd.2
      have sub (x) := ih (some (response T pk i ct s x)) (cap.2 _) l _ _ q room
        (cut_support sv p x) (cut_support sw p x)
      have H := sum_centered e _ _ he _ _ _ _ _ sub
      erw [part_mass p v,part_mass p w,part_dist p v w] at H
      exact H
  | challenge j a ih =>
    let A := Fresh.embed (pk j.1) (A:=M × S)
    let F (swap : Bool) (vec : Ket (D × M × S) R Z) (p : M × S) (y : R) :=
      let out := answer T pk enc dummy b j p y
      roll T pk enc dummy b z swap (a out) ((j.1,out.1,p.2)::l) (step pk z swap j p y vec)
    rw [roll, roll, ← charge_step e (alpha ..) cap.1, ← charge_step e (beta ..) cap.1]
    refine all_addresses z A v w (F true v) (F false w) e _ _ he
      (promote v (read_cap room) sv) (promote w (read_cap room) sw) small ?_
    intro p y
    let out := answer T pk enc dummy b j p y
    simp only [F,step,Bool.false_eq_true,↓reduceIte]
    exact ih out (cap.2 out) ((j.1,out.1,p.2)::l) (sampleFrame (A p) y v) (honest (A p) z y w) (q+1)
      (issue_step room (erased_card cap.1)) (account _ (A p) (support_swap sv (A p) y))
      (account _ (A p) (support_honest sw (A p) z y))

/-- The per-branch loss from replacing online reads by independent coins. -/
def seedCost (u c : ℕ) (M S R : Type) [Fintype M] [Fintype S] [Fintype R] (g : ℕ) : ℝ :=
  let N := Fintype.card (Slot u c)
  Real.sqrt (N * (5 / (Fintype.card R:ℝ) + 4 * ((g:ℝ)+N)/(Fintype.card M * (Fintype.card S:ℝ))))

private theorem small_weight (large : 4 ≤ Fintype.card R) : CellRead.weight R ≤ 1/2 := by
  have e : 2 ≤ Real.sqrt (Fintype.card R:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast large
  unfold CellRead.weight
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) e

private theorem optimize (M S R : Type) [Fintype M] [Fintype S] [Fintype R] (u c g : ℕ)
    (P Q : ℝ) (h : let n := Fintype.card (Slot u c)
                   |P-Q| * |(2*P-1)-(2*Q-1)| ≤
                    charge |P-Q| (alpha R (g+n) 1 (Fintype.card (M × S))) n +
                    charge |P-Q| (beta R (g+n) 1 (Fintype.card (M × S))) n) :
    |P-Q| ≤ seedCost u c M S R g := by
  apply Real.le_sqrt_of_sq_le
  have eq : |(2*P-1)-(2*Q-1)| = 2*|P-Q| := by
    rw [show 2*P-1-(2*Q-1) = 2*(P-Q) by ring, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  simp only [eq,charge,alpha,beta,CellRead.weight,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    Fintype.card_prod,Nat.cast_add,Nat.cast_one,sub_add_cancel,Nat.cast_mul] at h
  simp only [Fintype.card_prod,Nat.cast_mul]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem roll_gap (a : Code u c D M S R C M Z) (ψ : State Z) (unit : ‖ψ‖=1)
    {g h d : ℕ} (cap : Bounded a Finset.univ g h d) (large : 4 ≤ Fintype.card R) :
    |roll T pk enc dummy b z false a [] (emptyInit ψ) -
      roll T pk enc dummy b z true a [] (emptyInit ψ)| ≤ seedCost u c M S R g := by
  rw [abs_sub_comm]
  apply optimize
  let v : Ket (D × M × S) R Z := emptyInit ψ
  have hv : ‖v‖ = 1 := emptyInit_unit ψ unit
  have init : Rewind.Sparse.supported ∅ 0 v := Rewind.Sparse.initial ψ
  let P := roll T pk enc dummy b z true a [] v
  let Q := roll T pk enc dummy b z false a [] v
  have H := centered T pk enc dummy b z a cap [] v v 0 (g+Fintype.card (Slot u c))
    (by simp) init init (small_weight large) |P-Q| (abs_nonneg _)
  simpa only [hv,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),
    one_pow,zero_add,mul_one,card_univ] using H

end
end Frodo.Security.SeedOnly
