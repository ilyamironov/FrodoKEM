import LazyLaw

/-! A streaming implementation of the matching test. Shared cache entries
pack digest, encryption seed, final hash and prekey in that order. -/
namespace Frodo.Security.Figure5Matching.Resources.Lazy
open Games OracleComp Figure5Game
open Figure5Public (addr)
open USimulation (Within)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

abbrev Cell (D R SS K : Type) := D × R × SS × K
abbrev Log (R : Type) := List (Bits × R)
variable {PK SK C M S D R K SS X : Type} {u cap : ℕ}

def matchOne [DecidableEq C] (parse : D → S → Bits → Option M) (enc : M → R → C)
    (dg : D) (ct : C × S) (e : Bits × R) : Option M := do
  let m ← parse dg ct.2 e.1
  if ct.1 = enc m e.2 then some m else none

/-- The candidate list is used to specify the re-encryption test. -/
def scan [DecidableEq C] (parse : D → S → Bits → Option M) (enc : M → R → C)
    (dg : D) (ct : C × S) (q : Log R) : List M :=
  q.filterMap (matchOne parse enc dg ct)

/-- The implementation keeps only the least matching address so far. -/
def answer [DecidableEq C] (w : Wire PK C M S D K K) (parse : D → S → Bits → Option M)
    (enc : M → R → C) (dg : D) (ct : C × S) (q : Log R) : Option Bits :=
  selectRows (matchOne parse enc dg ct) (fun m => addr w m ct.2 dg) q

theorem answer_min [DecidableEq C] (w : Wire PK C M S D K K) (parse : D → S → Bits → Option M)
    (enc : M → R → C) (dg : D) (ct : C × S) (q : Log R) :
    answer w parse enc dg ct q = ((scan parse enc dg ct q).map (fun m => addr w m ct.2 dg)).min? :=
  selectRows_min _ _ _

theorem answer_eq [DecidableEq C] (w : Wire PK C M S D K K)
    (parse : D → S → Bits → Option M)
    (ok : ∀ dg s x m, parse dg s x = some m ↔ x = addr w m s dg)
    (enc : Enc u M R C) (dg : Bits → D) (pub : Fin u → PK)
    (coins : Bits → R) (i : Fin u) (ct : C × S) (q : Log R) (valid : ∀ e ∈ q, e.2 = coins e.1) :
    answer w parse (enc i) (dg (w.pk (pub i))) ct q =
      reply (tagged w dg pub) enc coins (q.map Prod.fst).toFinset i ct := by
  let row := tagged w dg pub
  let d := dg (w.pk (pub i))
  have eq : (fun m => m ∈ scan parse (enc i) d ct q) =
      (fun m => row i m ct.2 ∈ (q.map Prod.fst).toFinset ∧
        ct.1 = enc i m (coins (row i m ct.2))) := by
    funext m
    apply propext
    rw [scan,List.mem_filterMap,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨e,he,got⟩
      unfold matchOne at got
      cases hm : parse d ct.2 e.1 with
      | none => simp [hm] at got
      | some y =>
        have same : e.1 = row i y ct.2 := (ok _ _ _ _).mp hm
        by_cases test : ct.1 = enc i y e.2
        · have hy : y = m := by simpa [hm,test] using got
          subst y
          exact ⟨⟨e,he,same⟩,by rw [← same,← valid e he]; exact test⟩
        · simp [hm,test] at got
    · rintro ⟨⟨e,he,same⟩,test⟩
      have hm : parse d ct.2 e.1 = some m := (ok _ _ _ _).mpr same
      have hit : ct.1 = enc i m e.2 := by rw [valid e he,same]; exact test
      exact ⟨e,he,by simp [matchOne,hm,hit]⟩
  rw [answer_min]
  exact (reply_eq_min row enc coins _ i ct (scan parse (enc i) d ct q)
    (fun m => Iff.of_eq (congrFun eq m))).symm

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M]
  [Fintype S] [Nonempty S] [Fintype SS] [Nonempty SS]

def step (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (parse : D → S → Bits → Option M) (pub : Fin u → PK) (fb : Fin u → K)
    (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit)) (t : (Source u D R K SS C S).domain i)
    (next : (Source u D R K SS C S).range i → Hist u cap (C × S) →
      List Bits → Log R → Tree (Cell D R SS K) u M C)
    (h : Hist u cap (C × S)) (hid : List Bits) (q : Log R) : Tree (Cell D R SS K) u M C :=
  match i, t, next with
  | .inl (.inl n), _, k => .draw (Fin (n+1)) fun y => k y h hid q
  | .inl (.inr .G₁), x, k => .read x fun y => k y.1 h hid q
  | .inl (.inr .G₂), x, k =>
    if x ∈ hid then .done true else
      .read x fun y => k (y.2.1,y.2.2.2) h hid ((x,y.2.1)::q)
  | .inl (.inr .F), x, k => .read x fun y => k y.2.2.1 h hid q
  | .inr (.inl ()), i, k =>
    if room : (h.entries i).length < cap then
      .draw M fun m => .draw S fun s => .read (w.pk (pub i)) fun dg =>
        let x := w.digest dg.1 ++ w.msg m ++ w.salt s
        if x ∈ q.map Prod.fst ∨ x ∈ hid then .done true else
          .challenge i dummy m fun c => .draw SS fun z =>
            k ((c,s),z) (h.record i (c,s) room) (x::hid) q
    else .done false
  | .inr (.inr ()), (i,ct), k =>
    if ct ∈ h.entries i then k none h hid q else
      .read (w.pk (pub i)) fun dg =>
        let finish := fun v => Tree.read (encode w ct v)
          fun y : Cell D R SS K => k (some y.2.2.1) h hid q
        match answer w parse (P.encrypt (pub i)) dg.1 ct q with
        | some x => .read x fun y => finish y.2.2.2
        | none => finish (fb i)

def stream (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (parse : D → S → Bits → Option M) (pub : Fin u → PK) (fb : Fin u → K)
    (A : OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) (hid : List Bits) (q : Log R) : Tree (Cell D R SS K) u M C :=
  A.construct' (C := fun _ => Hist u cap (C × S) → List Bits → Log R → Tree (Cell D R SS K) u M C)
    (fun _ _ _ _ => .done false) (fun i t _ => step P w dummy parse pub fb i t)
    (fun _ _ _ => .done false) h hid q

theorem stream_query (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (parse : D → S → Bits → Option M) (pub : Fin u → PK) (fb : Fin u → K)
    (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit)) (t : (Source u D R K SS C S).domain i)
    (f : (Source u D R K SS C S).range i → OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) (hid : List Bits) (q : Log R) :
    stream P w dummy parse pub fb (liftM (OracleSpec.query i t) >>= f) h hid q =
      step P w dummy parse pub fb i t (fun v => stream P w dummy parse pub fb (f v)) h hid q := rfl

end
end Frodo.Security.Figure5Matching.Resources.Lazy
