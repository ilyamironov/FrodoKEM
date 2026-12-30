import IndexUpdate

/-! Four membership and count indices, plus the answer index. Repeated
challenge ciphertexts increment the user's counter even though the same
replay key is written again. -/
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

structure Store where
  quota : Trie ℕ := .empty
  replay : Trie Unit := .empty
  hidden : Trie Unit := .empty
  publicRows : Trie Unit := .empty
  matchesByKey : Trie Bits := .empty

def Store.size (s : Store) := s.quota.nodes + s.replay.nodes + s.hidden.nodes +
    s.publicRows.nodes + s.matchesByKey.nodes

variable (k : Keys u D M S C) (w : Wire PK C M S D K K)
    (parse : D → S → Bits → Option M)
    (hs : ∀ x d m s, k.split x = some (d,m,s) ↔ x = addr w m s d)
    (hp : ∀ d s x m, parse d s x = some m ↔ x = addr w m s d)

def count (s : Store) (i : Fin u) := (s.quota.get (k.user i)).getD 0

def issue (s : Store) (i : Fin u) (ct : C × S) (x : Bits) : Store :=
  {s with
    quota := s.quota.put (k.user i) (count k s i + 1),
    replay := s.replay.put (k.cipher i ct) (), hidden := s.hidden.put x ()}

/-- Store at most one bit beyond the width of a valid derivation address.
A longer public request can never equal a hidden row. Its *oracle* lookup
still uses the full address. -/
def cut (x : Bits) := x.take (k.splitWidth+1)

theorem cut_len (x : Bits) : (cut k x).length ≤ k.splitWidth+1 := by
  simp [cut]

theorem cut_eq (x y : Bits) (hy : y.length ≤ k.splitWidth) :
    cut k x = y ↔ x = y := by
  by_cases h : x.length ≤ k.splitWidth+1
  · rw [cut,List.take_of_length_le h]
  · have hx : (cut k x).length = k.splitWidth+1 := by simp [cut, min_eq_left (le_of_not_ge h)]
    exact iff_of_false (fun e => by rw [e] at hx;omega) (fun e => by rw [e] at h;omega)

def storeRow (s : Store) (x : Bits) (b : Batch) : Store :=
  {s with publicRows := s.publicRows.put (cut k x) (), matchesByKey := b.table}

theorem issue_size (s : Store) (i : Fin u) (ct : C × S) (x : Bits)
    (hx : x.length ≤ k.splitWidth) :
    (issue k s i ct x).size ≤ s.size + (k.userWidth+k.cipherWidth+k.splitWidth+3) := by
  have := s.quota.nodes_put (k.user i) (count k s i + 1)
  have := s.replay.nodes_put (k.cipher i ct) ()
  have := s.hidden.nodes_put x ()
  have := k.user_len i
  have := k.cipher_len i ct
  unfold Store.size issue
  dsimp only
  omega

theorem store_size (s : Store) (x : Bits) (b : Batch)
    (h : b.table.nodes ≤ s.matchesByKey.nodes + b.calls*(k.cipherWidth+1)) :
    (storeRow k s x b).size ≤ s.size + (k.splitWidth+2) + b.calls*(k.cipherWidth+1) := by
  have := s.publicRows.nodes_put (cut k x) ()
  have := cut_len k x
  simp only [storeRow,Store.size]
  omega

variable [DecidableEq C] [DecidableEq S] (dg : Fin u → D) (enc : Fin u → M → R → C)

structure Good (s : Store) (h : Hist u cap (C × S)) (hidden : List Bits) (q : Lazy.Log R) : Prop where
  counts : ∀ i, count k s i = (h.entries i).length
  played : ∀ i ct, (s.replay.get (k.cipher i ct)).isSome = true ↔ ct ∈ h.entries i
  secret : ∀ x, (s.hidden.get (cut k x)).isSome = true ↔ x ∈ hidden
  seen : ∀ x, x.length ≤ k.splitWidth → ((s.publicRows.get x).isSome = true ↔ x ∈ q.map Prod.fst)
  answer : ∀ i ct, s.matchesByKey.get (k.cipher i ct) = Lazy.answer w parse (enc i) (dg i) ct q

theorem start_good : Good k w parse dg enc ({} : Store) (Hist.empty : Hist u cap (C × S)) [] [] := by
  constructor <;> simp [count,Hist.empty,Lazy.answer,selectRows]

variable {st : Store} {h : Hist u cap (C × S)} {hid : List Bits} {q : Lazy.Log R}

theorem Good.issued (a : Good k w parse dg enc st h hid q)
    (i : Fin u) (ct : C × S) (x : Bits) (hx : x.length ≤ k.splitWidth)
    (room : (h.entries i).length < cap) :
    Good k w parse dg enc (issue k st i ct x) (h.record i ct room) (x::hid) q := by
  constructor
  · intro j
    by_cases e : j = i
    · subst j; simp [issue,count,← a.counts i]
    · simp [issue,count,k.user_inj.eq_iff,e,Hist.record]
      exact a.counts j
  · intro j z
    by_cases e : j = i
    · subst j
      by_cases hz : z = ct <;> simp [issue,cipher_eq,hz,a.played]
    · simp [issue,cipher_eq,e,Hist.record,a.played]
  · intro y
    by_cases e : y = x
    · subst y; simp [issue,(cut_eq k x x hx).mpr rfl]
    · simp [issue,cut_eq k y x hx,e,a.secret]
  · exact a.seen
  · exact a.answer

include hs hp in
theorem Good.logged (a : Good k w parse dg enc st h hid q) (x : Bits) (r : R) :
    Good k w parse dg enc
      (storeRow k st x (indexRow k (Owners.build (labels k dg)) enc st.matchesByKey x r))
      h hid ((x,r)::q) := by
  refine ⟨a.counts,a.played,a.secret,?_,fun i ct => indexRow_get k w parse hs hp dg enc _ q x r i ct (a.answer _ _)⟩
  intro y hy
  have eq : y = cut k x ↔ y = x := by rw [eq_comm,cut_eq k x y hy,eq_comm]
  by_cases e : y = x
  · subst y; simp [storeRow,(cut_eq k x x hy).mpr rfl]
  · simp [storeRow,eq,e,a.seen _ hy]

end
end Frodo.Security.Figure5Matching.Resources.Indexed
