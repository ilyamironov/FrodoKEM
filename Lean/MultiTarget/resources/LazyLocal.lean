import LazyJoint

/-! Costs of the local Figure 5 operations around the cache. Induction is
on the original strategy, so refusals and private draws remain visible. -/
namespace Frodo.Security.Figure5Matching.Resources.Lazy
open Games OracleComp Figure5Game
open Figure5CrossReject (publicG₂)
open USimulation (Within)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {u cap : ℕ} {C M D S R SS K X : Type}

/-- The public log stores coins with the address. One input suffices for
each scan iteration, with no further random-function queries. -/
theorem scan_length [DecidableEq C] (parse : D → S → Bits → Option M) (enc : M → R → C)
    (dg : D) (ct : C × S) (q : Log R) :
    (scan parse enc dg ct q).length ≤ q.length := List.length_filterMap_le ..

/-- Track one optional address and the inspected positions of the
lexicographic comparison. A rejected input causes no comparison. -/
def compareHit (best : Option Bits) (row : M → Bits) (hit : Option M) : Option Bits × ℕ :=
  match hit, best with
  | none, _ => (best,0)
  | some m, none => (some (row m),0)
  | some m, some old =>
    let x := row m
    let r := earlier x old
    (some (if r.1 then x else old),r.2)

theorem compareHit_correct (best : Option Bits) (row : M → Bits) (hit : Option M)
    (width : ℕ) (size : ∀ m, (row m).length ≤ width) :
    (compareHit best row hit).1 = updateBest row best hit ∧
    (compareHit best row hit).2 ≤ width+1 := by
  cases hit with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some m =>
    cases best with
    | none => exact ⟨rfl,Nat.zero_le _⟩
    | some old => exact ⟨rfl,(earlier_spec (row m) old).2.trans (Nat.succ_le_succ (size m))⟩

/-- The second and third projections count inspected positions and
charged work respectively. Retain the result of each comparison. -/
def timedRows (p : Prices) (check : X → Option M) (row : M → Bits) :
    List X → Option Bits → Option Bits × ℕ × ℕ
  | [], best => (best,0,p.makeRow)
  | x :: xs, best =>
    let r := compareHit best row (check x)
    let rest := timedRows p check row xs r.1
    (rest.1,r.2 + rest.2.1,p.perCandidate + rest.2.2)

theorem timedRows_correct (p : Prices) (check : X → Option M) (row : M → Bits)
    (xs : List X) (best : Option Bits) (width : ℕ) (size : ∀ m, (row m).length ≤ width) :
    let z := timedRows p check row xs best
    z.1 = xs.foldl (fun current x => updateBest row current (check x)) best ∧
    z.2.1 ≤ xs.length * (width+1) ∧ z.2.2 = p.decTime xs.length := by
  induction xs generalizing best with
  | nil => simp [timedRows,Prices.decTime]
  | cons x xs ih =>
    have charge := compareHit_correct best row (check x) width size
    obtain ⟨out,len,work⟩ := ih (compareHit best row (check x)).1
    simp only [timedRows,List.foldl_cons,List.length_cons,Nat.succ_mul]
    refine ⟨out.trans (by rw [charge.1]),?_,?_⟩
    · have := charge.2
      omega
    · rw [work,Prices.decTime,Prices.decTime,Nat.succ_mul]
      omega

/-- Exact cost of the scan charged by the controller, even if distinct
messages re-encrypt to the same ciphertext. -/
theorem answer_cost [DecidableEq C] {PK : Type} (p : Prices) (w : Wire PK C M S D K K)
    (parse : D → S → Bits → Option M) (enc : M → R → C) (dg : D) (ct : C × S)
    (q : Log R) (width : ℕ) (size : ∀ m, (Figure5Public.addr w m ct.2 dg).length ≤ width) :
    let z := timedRows p (matchOne parse enc dg ct) (fun m => Figure5Public.addr w m ct.2 dg) q none
    z.1 = answer w parse enc dg ct q ∧ z.2.1 ≤ q.length * (width+1) ∧
      z.2.2 = p.decTime q.length :=
  timedRows_correct p _ _ q none width size

open Figure5Profile in
theorem profile_answer_cost (p : Frodo.KEM.Profile) (prices : Prices)
    (enc : Field p → Seed p → Body p) (dg : Field p) (ct : Body p × Salt p) (q : Log (Seed p)) :
    let z := timedRows prices (matchOne (parseRow p) enc dg ct)
      (fun m => Figure5Public.addr (wire p) m ct.2 dg) q none
    z.1 = answer (wire p) (parseRow p) enc dg ct q ∧
    z.2.1 ≤ q.length * (8*(2*p.secBytes + p.saltBytes)+1) ∧ z.2.2 = prices.decTime q.length := by
  apply answer_cost
  intro m
  change (Figure5Wire.field dg ++ Figure5Wire.field m ++ Figure5Wire.field ct.2).length ≤ _
  simp only [List.length_append, Figure5Wire.field_length]
  omega

def issues : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit) → ℕ
  | .inr (.inl ()) => 1
  | _ => 0

/-- Both logs grow by at most one slot per corresponding request. A
refused request may use less than the reserved allowance. -/
def fee (p : Prices) (cap h g : ℕ) (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit)) :=
  requestFee p cap i + match i with
    | .inl (.inl _) => p.draw
    | .inl (.inr .G₂) => p.readTime h
    | .inl (.inr _) => 0
    | .inr (.inl ()) => p.issueTime h g + p.draw
    | .inr (.inr ()) => p.decTime g

def localPrice (p : Prices) (cap : ℕ) :=
  p.controller + p.replay cap + p.draw + p.readTime 1 + p.issueTime 1 1 + p.decTime 1

def localWidth (p : Prices) (seedWidth : ℕ) := p.logs 1 1 + seedWidth

def live (p : Prices) (seedWidth h g : ℕ) := p.logs h g + g*seedWidth

theorem live_le (p : Prices) (w h g a : ℕ) (hh : h ≤ a) (hg : g ≤ a) :
    live p w h g ≤ space (localWidth p w) a := by
  unfold live space localWidth Prices.logs
  nlinarith [Nat.mul_le_mul_right p.rowSpace hh, Nat.mul_le_mul_right p.rowSpace hg,
    Nat.mul_le_mul_right p.messageSpace hg, Nat.mul_le_mul_right w hg]

theorem fee_le (p : Prices) (cap h g a : ℕ) (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit))
    (hh : h ≤ a) (hg : g ≤ a) : fee p cap h g i ≤ localPrice p cap * (a+1) := by
  have one : requestFee p cap i ≤ p.controller + p.replay cap := by
    rcases i with (_ | _) | (⟨⟩ | ⟨⟩) <;> simp only [requestFee,Prices.controller,Prices.replay] <;> omega
  have two : fee p cap h g i ≤
      p.controller + p.replay cap + p.draw + p.readTime h + p.issueTime h g + p.decTime g := by
    rcases i with (_ | (⟨⟩|⟨⟩|⟨⟩)) | (⟨⟩|⟨⟩) <;> simp only [fee] <;> omega
  apply two.trans
  unfold localPrice Prices.readTime Prices.issueTime Prices.decTime
  nlinarith [Nat.mul_le_mul_right p.compareRow hh, Nat.mul_le_mul_right p.compareRow hg,
    Nat.mul_le_mul_right p.perCandidate hg]

/-- The source tree carries upper lengths of the hidden and public logs
down each branch. Include the final return in the work allowance. -/
def Local (p : Prices) (cap width a : ℕ) (A : OracleComp (Source u D R K SS C S) X) :
    ℕ → ℕ → ℕ → Prop :=
  let endPath := fun h g t =>
    live p width h g ≤ space (localWidth p width) a ∧ p.dispatch ≤ t
  A.construct' (C := fun _ => ℕ → ℕ → ℕ → Prop)
    (fun _ => endPath)
    (fun i _ _ k h g t =>
      let r := fee p cap h g i
      live p width h g ≤ space (localWidth p width) a ∧ r ≤ t ∧
      ∀ z, k z (h + issues i) (g + publicG₂ i) (t-r))
    endPath

theorem local_from (p : Prices) (cap width a : ℕ) (A : OracleComp (Source u D R K SS C S) X)
    (h g t k : ℕ) (hs : Within (fun _ => 1) A k) (hh : h+k ≤ a) (hg : g+k ≤ a)
    (ht : localPrice p cap * (a+1) * (k+1) ≤ t) :
    Local p cap width a A h g t := by
  induction A using OracleComp.inductionOn generalizing h g t k with
  | pure | failure =>
    have small : p.dispatch ≤ localPrice p cap := by unfold localPrice Prices.controller; omega
    rw [Nat.mul_succ,Nat.mul_succ] at ht
    exact ⟨live_le p width _ _ _ (by omega) (by omega), by omega⟩
  | query_bind i x f ih =>
    obtain ⟨pos,tail⟩ := hs
    change 1 ≤ k at pos
    have cost := fee_le p cap h g a i (by omega) (by omega)
    have inc : issues i ≤ 1 ∧ publicG₂ i ≤ 1 := by
      rcases i with (_ | (⟨⟩|⟨⟩|⟨⟩)) | (⟨⟩|⟨⟩) <;> simp [issues,publicG₂]
    rw [Nat.mul_succ] at ht
    refine ⟨live_le p width h g a (by omega) (by omega), ?_, fun z =>
      ih z (h+issues i) (g+publicG₂ i) (t-fee p cap h g i) (k-1) (tail z) (by omega) (by omega) ?_⟩
    · omega
    rw [Nat.sub_add_cancel pos]
    omega

theorem local_checked (p : Prices) (cap width a : ℕ)
    (A : OracleComp (Source u D R K SS C S) X) (hs : Within (fun _ => 1) A a) :
    Local p cap width a A 0 0 (work (localPrice p cap) a) :=
  local_from p cap width a A 0 0 _ a hs (by omega) (by omega) (by simp [work,pow_two,mul_assoc])

end
end Frodo.Security.Figure5Matching.Resources.Lazy
