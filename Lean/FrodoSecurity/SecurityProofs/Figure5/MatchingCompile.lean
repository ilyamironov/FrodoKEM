import SecurityProofs.Figure5.MatchingTree
import SecurityProofs.Figure5.CrossRejectBudget
import SecurityProofs.AppendixC.URepeated

/-! Compile the selected Figure 5 game into a trace after fixing the digest,
coins and final-hash tables. Public derivation calls and accepted decapsulations
read prekeys. Rejected decapsulations require only the coins and fallback. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp OracleSpec Figure5Game Figure5CrossReject USimulation
noncomputable section

variable {PK SK C M R S D K SS X : Type} {u cap : ℕ}

def encode (w : Wire PK C M S D K K) (ct : C × S) (k : K) : Bits :=
  w.ct ct.1 ++ w.salt ct.2 ++ w.key k

def issueRow (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (digest : Bits → D) (coins : Bits → R) (pk : PK) (m : M) (s : S) : C × Bits :=
  let x := w.digest (digest (w.pk pk)) ++ w.msg m ++ w.salt s
  (P.encrypt pk m (coins x), x)

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M] [Fintype SS] [Nonempty SS]

def compileStep (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (digest : Bits → D) (coins : Bits → R) (finalHash : Bits → SS)
    (ks : Keys u PK SK K D) (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit))
    (t : (Source u D R K SS C S).domain i)
    (next : (Source u D R K SS C S).range i → Hist u cap (C × S) → Tree C S K)
    (h : Hist u cap (C × S)) : Tree C S K :=
  match i, t, next with
  | .inl (.inl n), _, k => .draw (Fin (n + 1)) fun v => k v h
  | .inl (.inr .G₁), x, k => k (digest x) h
  | .inl (.inr .G₂), x, k => .read x fun v => k (coins x, v) h
  | .inl (.inr .F), a, k => .ordinary a (k (finalHash a) h)
  | .inr (.inl ()), j, k =>
    if room : (h.entries j).length < cap then
      .draw M fun m =>
        let row := issueRow P w digest coins (ks j).1 m
        .issue row fun s =>
          let ct := ((row s).1,s)
          .draw SS fun z => k (ct,z) (h.record j ct room)
    else .stop
  | .inr (.inr ()), (j,ct), k =>
    if ct ∈ h.entries j then k none h else
    let (sk,pk,fb,d) := (ks j).2
    let m := P.decrypt sk ct.1
    let x := w.digest d ++ w.msg m ++ w.salt ct.2
    if ct.1 = P.encrypt pk m (coins x) then
      .read x fun v =>
        let a := encode w ct v
        .ordinary a (k (some (finalHash a)) h)
    else .reject ct fb (k (some (finalHash (encode w ct fb))) h)

def compile (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (digest : Bits → D) (coins : Bits → R) (finalHash : Bits → SS)
    (ks : Keys u PK SK K D) (A : OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) : Tree C S K :=
  A.construct' (C := fun _ => Hist u cap (C × S) → Tree C S K)
    (fun _ _ => .stop)
    (fun i t _ => compileStep P w digest coins finalHash ks i t)
    (fun _ => .stop) h

theorem compile_query (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (digest : Bits → D) (coins : Bits → R) (finalHash : Bits → SS)
    (ks : Keys u PK SK K D) (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit))
    (t : (Source u D R K SS C S).domain i)
    (k : (Source u D R K SS C S).range i → OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) :
    compile P w digest coins finalHash ks (liftM (query i t) >>= k) h =
      compileStep P w digest coins finalHash ks i t
        (fun v => compile P w digest coins finalHash ks (k v)) h := rfl

/-- A challenge consumes exactly one slot from the issuing user's history.
An allowed decapsulation can generate at most one rejection. -/
theorem compile_good (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (digest : Bits → D) (coins : Bits → R) (finalHash : Bits → SS)
    (ks : Keys u PK SK K D) (A : OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) (b : Finset Bits)
    (cover : ∀ d m s, w.digest d ++ w.msg m ++ w.salt s ∈ b)
    (q : ℕ) (hd : Within decapsCost A q) :
    Good b (compile P w digest coins finalHash ks A h) (u * cap - ∑ j, (h.entries j).length) q := by
  induction A using OracleComp.inductionOn generalizing h q with
  | pure | failure => exact True.intro
  | query_bind i t k ih =>
    rw [compile_query]
    obtain ⟨head,tail⟩ := hd
    rcases i with (n | (⟨⟩|⟨⟩|⟨⟩)) | (⟨⟩|⟨⟩)
    · exact fun v => ih v h q (tail v)
    · exact ih (digest t) h q (tail _)
    · exact fun v => ih (coins t,v) h q (tail _)
    · exact ih (finalHash t) h q (tail _)
    · simp only [compileStep]
      split
      next room =>
        have lt := Finset.sum_lt_sum (s := Finset.univ) (f := fun j => (h.entries j).length)
          (g := fun _ => cap) (fun j _ => h.bounded j) ⟨t, Finset.mem_univ t, room⟩
        have rest : 0 < u * cap - ∑ j, (h.entries j).length := by
          apply Nat.sub_pos_of_lt
          simpa using lt
        simp only [Good]
        intro m
        refine ⟨rest, fun s => ⟨cover _ _ _, ?_⟩⟩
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
        · exact fun v => more _
        · exact ⟨head, ih _ h (q-1) (tail _)⟩

end
end Frodo.Security.Figure5Matching
