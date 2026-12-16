import SecurityProofs.Figure5.MatchingCompile
import SecurityProofs.Figure5.ResidualTree
import SecurityProofs.Figure5.ResidualFlow
import SecurityProofs.Figure5.EarlierFinalGame

/-! Control of the final-hash budget and the public interaction for the
classical reference experiment. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp OracleSpec Figure5Game Figure5CrossReject USimulation
open Figure5EarlierFinal (publicF)
noncomputable section

variable {PK SK C M R S D K SS X : Type} {u cap : ℕ}
private theorem slot_available (h : Hist u cap X) (i : Fin u) (room : (h.entries i).length < cap) :
    0 < u * cap - ∑ j, (h.entries j).length := by
  apply Nat.sub_pos_of_lt
  have lt := Finset.sum_lt_sum (s := Finset.univ) (f := fun j => (h.entries j).length)
    (g := fun _ => cap) (fun j _ => h.bounded j) ⟨i, Finset.mem_univ i, room⟩
  simpa using lt

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M] [Fintype SS] [Nonempty SS]

/-- Each public F call or decapsulation contributes at most one tested
address. The bound applies whether or not rejection addresses are tested. -/
theorem final_budget (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (digest : Bits → D) (coins : Bits → R) (finalHash : Bits → SS)
    (ks : Keys u PK SK K D) (A : OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) (b : Finset Bits)
    (cover : ∀ d m s, w.digest d ++ w.msg m ++ w.salt s ∈ b)
    (full : Bool) (qF qD : ℕ) (hf : Within publicF A qF) (hd : Within decapsCost A qD) :
    FinalBudget full b (compile P w digest coins finalHash ks A h)
      (u * cap - ∑ j, (h.entries j).length) (qF + qD) := by
  have total := UEmbedSolver.within_add publicF decapsCost A qF qD hf hd
  clear hf hd
  generalize qF + qD = q at total ⊢
  induction A using OracleComp.inductionOn generalizing h q with
  | pure | failure => exact True.intro
  | query_bind i t k ih =>
    rw [compile_query]
    obtain ⟨head,tail⟩ := total
    rcases i with (n | (⟨⟩|⟨⟩|⟨⟩)) | (⟨⟩|⟨⟩)
    · exact fun v => ih v h q (tail v)
    · exact ih (digest t) h q (tail _)
    · exact fun v => ih (coins t,v) h q (tail _)
    · exact ⟨head, ih (finalHash t) h (q-1) (tail _)⟩
    · simp only [compileStep]
      split
      next room =>
        simp only [FinalBudget]
        intro m
        refine ⟨slot_available h t room, fun s => ⟨cover _ _ _, ?_⟩⟩
        intro z
        let ct := ((issueRow P w digest coins (ks t).1 m s).1, s)
        have step := ih (ct,z) (h.record t ct room) q (tail _)
        rw [URepeated.record, ← Nat.sub_sub] at step
        exact step
      next => exact True.intro
    · obtain ⟨j,ct⟩ := t
      have more := fun y => ih y h q (Within.mono (tail y) (Nat.sub_le _ _))
      simp only [compileStep]
      split
      · exact more none
      · split
        · exact fun _ => ⟨head, ih _ h (q-1) (tail _)⟩
        · cases full
          · exact more _
          · exact ⟨head, ih _ h (q-1) (tail _)⟩

def publicFlowStep (w : Wire PK C M S D K K)
    (digest : Bits → D) (k : Bits → K) (finalHash : Bits → SS)
    (fb : Fin u → K) (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit))
    (t : (Source u D R K SS C S).domain i)
    (next : (Source u D R K SS C S).range i → Hist u cap (C × S) → Flow u C S R)
    (h : Hist u cap (C × S)) : Flow u C S R :=
  match i, t, next with
  | .inl (.inl n), _, cont => .draw (Fin (n + 1)) fun v => cont v h
  | .inl (.inr .G₁), x, cont => cont (digest x) h
  | .inl (.inr .G₂), x, cont => .read x fun r => cont (r,k x) h
  | .inl (.inr .F), a, cont => cont (finalHash a) h
  | .inr (.inl ()), j, cont =>
    if room : (h.entries j).length < cap then
      .issue j fun ct => .draw SS fun z => cont (ct,z) (h.record j ct room)
    else .stop
  | .inr (.inr ()), (j,ct), cont =>
    if ct ∈ h.entries j then cont none h else
    .dec j ct fun answer =>
      let v := answer.elim (fb j) k
      cont (some (finalHash (encode w ct v))) h

/-- The public controller uses no secret decryption key or encryption-coin
table. It asks for the complete ciphertext on issuance, and for an optional
derivation address on each permitted decapsulation. -/
def publicFlow (_P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (digest : Bits → D) (k : Bits → K) (finalHash : Bits → SS)
    (_pub : Fin u → PK) (fb : Fin u → K) (A : OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) : Flow u C S R :=
  A.construct' (C := fun _ => Hist u cap (C × S) → Flow u C S R)
    (fun _ _ => .stop)
    (fun i t _ => publicFlowStep w digest k finalHash fb i t)
    (fun _ => .stop) h

omit [Fintype M] [Nonempty M] in
theorem publicFlow_query (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (digest : Bits → D) (k : Bits → K) (finalHash : Bits → SS)
    (pub : Fin u → PK) (fb : Fin u → K) (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit))
    (t : (Source u D R K SS C S).domain i)
    (f : (Source u D R K SS C S).range i → OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) :
    publicFlow P w digest k finalHash pub fb (liftM (query i t) >>= f) h =
      publicFlowStep w digest k finalHash fb i t
        (fun v => publicFlow P w digest k finalHash pub fb (f v)) h := rfl

omit [Fintype M] [Nonempty M] in
/-- The control tree keeps the source's public G₂ and decapsulation caps. -/
theorem flow_fits (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (digest : Bits → D) (k : Bits → K) (finalHash : Bits → SS)
    (pub : Fin u → PK) (fb : Fin u → K) (A : OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) (g d : ℕ) (hg : Within publicG₂ A g) (hd : Within decapsCost A d) :
    Fits (publicFlow P w digest k finalHash pub fb A h) (u*cap - ∑ j, (h.entries j).length) g d := by
  induction A using OracleComp.inductionOn generalizing h g d with
  | pure | failure => exact True.intro
  | query_bind i t f ih =>
    rw [publicFlow_query]
    obtain ⟨cg,tg⟩ := hg
    obtain ⟨cd,td⟩ := hd
    rcases i with (n | (⟨⟩|⟨⟩|⟨⟩)) | (⟨⟩|⟨⟩)
    · exact fun v => ih v h g d (tg v) (td v)
    · exact ih (digest t) h g d (tg _) (td _)
    · exact ⟨cg, fun r => ih (r,k t) h (g-1) d (tg _) (td _)⟩
    · exact ih (finalHash t) h g d (tg _) (td _)
    · simp only [publicFlowStep]
      split
      next room =>
        refine ⟨slot_available h t room, fun ct => ?_⟩
        intro z
        have step := ih (ct,z) (h.record t ct room) g d (tg _) (td _)
        rw [URepeated.record, ← Nat.sub_sub] at step
        exact step
      next => exact True.intro
    · obtain ⟨j,ct⟩ := t
      simp only [publicFlowStep]
      split
      · exact ih none h g d (tg _) (Within.mono (td _) (Nat.sub_le _ _))
      · exact ⟨cd, fun _ => ih _ h g (d-1) (tg _) (td _)⟩

omit [Fintype M] [Nonempty M] in
/-- Every invocation of the issue interface uses a slot of the requested
user, even on branches that depend on previous ciphertexts. -/
theorem flow_quota (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (digest : Bits → D) (k : Bits → K) (finalHash : Bits → SS)
    (pub : Fin u → PK) (fb : Fin u → K) (A : OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) :
    Quota (publicFlow P w digest k finalHash pub fb A h) (fun i => cap - (h.entries i).length) := by
  induction A using OracleComp.inductionOn generalizing h with
  | pure | failure => exact True.intro
  | query_bind i t f ih =>
    rw [publicFlow_query]
    rcases i with (n | (⟨⟩|⟨⟩|⟨⟩)) | (⟨⟩|⟨⟩)
    · exact fun v => ih v h
    · exact ih (digest t) h
    · exact fun r => ih (r,k t) h
    · exact ih (finalHash t) h
    · simp only [publicFlowStep]
      split
      next room =>
        refine ⟨Nat.sub_pos_of_lt room, fun ct => ?_⟩
        intro z
        have eq : (fun i => cap - ((h.record t ct room).entries i).length) =
            fun i => if i = t then cap - (h.entries i).length - 1 else cap - (h.entries i).length := by
          funext i
          by_cases e : i = t
          · subst i
            rw [Hist.record_self, List.length_cons, ite_eq_left rfl, Nat.sub_sub]
          · rw [Hist.record_other _ _ _ _ _ e, ite_eq_right e]
        exact eq ▸ ih (ct,z) (h.record t ct room)
      next => exact True.intro
    · obtain ⟨j,ct⟩ := t
      simp only [publicFlowStep]
      split
      · exact ih none h
      · exact fun _ => ih _ h

end
end Frodo.Security.Figure5Matching
