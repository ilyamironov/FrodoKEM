import IndexMatch
import IndexOwners

/-! Process each G₂ query when it occurs. Malformed strings are still
cached but never lead to a re-encryption. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Games OracleComp Figure5Game
open Figure5Public (addr)
open USimulation (Within)
open Figure5CrossReject (publicG₂)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {u cap : ℕ} {PK SK C M S D R K SS X : Type}
variable (k : Keys u D M S C) (w : Wire PK C M S D K K)
    (parse : D → S → Bits → Option M)
    (hs : ∀ x d m s, k.split x = some (d,m,s) ↔ x = addr w m s d)
    (hp : ∀ d s x m, parse d s x = some m ↔ x = addr w m s d)

def indexRow (owners : Owners u) (enc : Fin u → M → R → C)
    (t : Trie Bits) (x : Bits) (r : R) : Batch :=
  match k.split x with
  | none => ⟨t,0,0⟩
  | some (d,m,s) => bucketRun k (fun i => (enc i m r,s)) x t (owners.bucket (k.digest d))

def labels (dg : Fin u → D) := fun i => k.digest (dg i)

def perMatch := 3*k.cipherWidth + k.splitWidth + 4

theorem indexRow_cost (dg : Fin u → D) (enc : Fin u → M → R → C)
    (t : Trie Bits) (x : Bits) (r : R) :
    let b := indexRow k (Owners.build (labels k dg)) enc t x r
    b.calls ≤ Owners.mult (labels k dg) ∧ b.ticks ≤ b.calls*perMatch k ∧
      b.table.nodes ≤ t.nodes + b.calls*(k.cipherWidth+1) := by
  simp only [indexRow]
  cases e : k.split x with
  | none => simp
  | some z =>
    obtain ⟨d,m,s⟩ := z
    have len := k.split_len x d m s e
    obtain ⟨h,c,n⟩ := bucket_cost k (fun i => (enc i m r,s)) x t
      ((Owners.build (labels k dg)).bucket (k.digest d))
    simp only [h]
    exact ⟨Owners.le_mult _ _,c.trans (Nat.mul_le_mul_left _ (by unfold perMatch; omega)),n⟩

variable [DecidableEq C]

include hs hp in
theorem indexRow_get (dg : Fin u → D) (enc : Fin u → M → R → C)
    (t : Trie Bits) (q : Lazy.Log R) (x : Bits) (r : R) (i : Fin u) (ct : C × S)
    (good : t.get (k.cipher i ct) = Lazy.answer w parse (enc i) (dg i) ct q) :
    (indexRow k (Owners.build (labels k dg)) enc t x r).table.get (k.cipher i ct) =
      Lazy.answer w parse (enc i) (dg i) ct ((x,r)::q) := by
  rw [answer_cons _ _ _ _ _ _ _ _ hp]
  unfold indexRow
  cases h : k.split x with
  | none => simp [← hs,h,good]
  | some z =>
    obtain ⟨d,m,s⟩ := z
    dsimp only
    rw [bucket_get _ _ _ _ _ (Owners.nodup_build ..),good]
    obtain ⟨body,salt⟩ := ct
    have test : (i ∈ (Owners.build (labels k dg)).bucket (k.digest d) ∧
        (body,salt) = (enc i m r,s)) ↔
        ∃ m', x = addr w m' salt (dg i) ∧ body = enc i m' r := by
      simp only [Owners.mem_build, labels, k.digest_inj.eq_iff, Prod.mk.injEq, ← hs,h,Option.some.injEq]
      constructor
      · rintro ⟨e,eq,t⟩
        exact ⟨m,⟨e.symm,rfl,t.symm⟩,eq⟩
      · rintro ⟨m',⟨e,rfl,t⟩,eq⟩
        exact ⟨e.symm,eq,t.symm⟩
    simp only [test]

end
end Frodo.Security.Figure5Matching.Resources.Indexed
