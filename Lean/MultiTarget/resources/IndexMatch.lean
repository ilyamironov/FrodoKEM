import IndexTrie
import IndexKeys
import LazyFlow

/-! Inserting a derivation response. Store the least successful address
for each user and full ciphertext. Distinct users can share a digest. -/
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

def prefer (x : Bits) : Option Bits → Bits × ℕ
  | none => (x,0)
  | some y =>
    let b := earlier x y
    (if b.1 then x else y,b.2)

theorem prefer_eq (x : Bits) (old : Option Bits) :
    some (prefer x old).1 = keep old x ∧ (prefer x old).2 ≤ x.length+1 := by
  cases old with
  | none => exact ⟨rfl, Nat.zero_le _⟩
  | some y => exact ⟨rfl,(earlier_spec x y).2⟩

structure Batch where
  table : Trie Bits
  calls : ℕ
  ticks : ℕ

variable (k : Keys u D M S C)

/-- One encryption per member of the bucket. The clock here counts the
list visit, fetch, minimum comparison and put. Encryption and producing
the packed key are counted by calls. -/
def bucketRun (target : Fin u → C × S) (x : Bits) (t : Trie Bits) : List (Fin u) → Batch
  | [] => ⟨t,0,0⟩
  | i :: is =>
    let b := bucketRun target x t is
    let key := k.cipher i (target i)
    let old := b.table.fetch key
    let best := prefer x old.1
    let out := b.table.insert key best.1
    ⟨out.1,b.calls+1,b.ticks + (1+old.2+best.2+out.2)⟩

theorem bucket_cost (target : Fin u → C × S) (x : Bits) (t : Trie Bits) (is : List (Fin u)) :
    let b := bucketRun k target x t is
    b.calls = is.length ∧ b.ticks ≤ is.length*(3*k.cipherWidth+x.length+4) ∧
      b.table.nodes ≤ t.nodes + is.length*(k.cipherWidth+1) := by
  induction is with
  | nil => simp [bucketRun]
  | cons i is ih =>
    obtain ⟨e,h,b⟩ := ih
    simp only [bucketRun,Trie.fetch_eq,Trie.insert_eq,List.length_cons,Nat.succ_mul is.length]
    have l := k.cipher_len i (target i)
    have m := (prefer_eq x ((bucketRun k target x t is).table.get (k.cipher i (target i)))).2
    exact ⟨by omega,by omega,(Trie.nodes_put ..).trans (by omega)⟩

theorem cipher_eq (i j : Fin u) (v z : C × S) :
    k.cipher i v = k.cipher j z ↔ i = j ∧ v = z :=
  (k.cipher_inj.eq_iff (a:=(i,v)) (b:=(j,z))).trans (Iff.of_eq (Prod.mk.injEq ..))

theorem bucket_get (target : Fin u → C × S) (x : Bits) (t : Trie Bits) (is : List (Fin u))
    (nd : is.Nodup) (j : Fin u) (ct : C × S) :
    (bucketRun k target x t is).table.get (k.cipher j ct) =
      if j ∈ is ∧ ct = target j then keep (t.get (k.cipher j ct)) x else t.get (k.cipher j ct) := by
  induction is generalizing ct with
  | nil => simp [bucketRun]
  | cons i is ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    simp only [bucketRun,Trie.fetch_eq,Trie.insert_eq,Trie.get_put,cipher_eq]
    by_cases eq : j = i
    · subst j
      simp only [ih nd,(prefer_eq _ _).1]
      by_cases a : ct = target i <;> simp [fresh,a]
    · simp [eq,ih nd]

private theorem min_keep (x : Bits) (l : List Bits) : (x::l).min? = keep l.min? x := by
  rw [List.min?_cons]
  cases l.min? with
  | none => rfl
  | some y => rw [keep_some,min_comm]; rfl

variable [DecidableEq C] (w : Wire PK C M S D K K) (parse : D → S → Bits → Option M)

theorem answer_cons (enc : M → R → C) (d : D) (ct : C × S) (q : Lazy.Log R) (x : Bits) (r : R)
    (hp : ∀ d s x m, parse d s x = some m ↔ x = addr w m s d) :
    Lazy.answer w parse enc d ct ((x,r)::q) =
      if ∃ m, x = addr w m ct.2 d ∧ ct.1 = enc m r then
        keep (Lazy.answer w parse enc d ct q) x else Lazy.answer w parse enc d ct q := by
  have he : (∃ m, x = addr w m ct.2 d ∧ ct.1 = enc m r) ↔
      ∃ m, parse d ct.2 x = some m ∧ ct.1 = enc m r := by simp only [hp]
  rw [Lazy.answer_min,Lazy.answer_min, propext he]
  unfold Lazy.scan
  rw [List.filterMap_cons]
  cases hm : parse d ct.2 x with
  | none => simp [Lazy.matchOne,hm]
  | some m =>
    by_cases e : ct.1 = enc m r
    · have same := (hp _ _ _ _).mp hm
      simp [Lazy.matchOne,hm,e,← same, -List.min?_cons, min_keep]
    · simp [Lazy.matchOne,hm,e]

end
end Frodo.Security.Figure5Matching.Resources.Indexed
