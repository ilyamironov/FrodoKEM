import IndexPlan
import LazyTest

/-! Indexed classical matching. Only public derivation calls build the
answer index. A cache hit for a different role does not create a row. -/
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

variable [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype SS] [Nonempty SS]
variable (P : ExplicitPKE PK SK C M R) (dummy : M) (pub : Fin u → PK)

def step (cap : ℕ) (fb : Fin u → K) (owners : Owners u)
    (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit)) (t : (Source u D R K SS C S).domain i)
    (next : (Source u D R K SS C S).range i → Store → Plan (Lazy.Cell D R SS K) u M C)
    (st : Store) : Plan (Lazy.Cell D R SS K) u M C :=
  match i, t, next with
  | .inl (.inl n), _, f => .draw (Fin (n+1)) fun y => f y st
  | .inl (.inr .G₁), x, f => .read x fun y => f y.1 st
  | .inl (.inr .G₂), x, f =>
    if (st.hidden.get (cut k x)).isSome then .done true else
      .read x fun y =>
        let b := indexRow k owners (fun i => P.encrypt (pub i)) st.matchesByKey x y.2.1
        let fresh := storeRow k st x b
        .bill (batchWork k b) (fresh.size-st.size) b.calls (f (y.2.1,y.2.2.2) fresh)
  | .inl (.inr .F), x, f => .read x fun y => f y.2.2.1 st
  | .inr (.inl ()), i, f =>
    if count k st i < cap then
      .draw M fun m => .draw S fun s => .read (w.pk (pub i)) fun dg =>
        let x := addr w m s dg.1
        if (st.publicRows.get x).isSome ∨ (st.hidden.get (cut k x)).isSome then .done true else
          .challenge i dummy m fun c => .draw SS fun z =>
            let fresh := issue k st i (c,s) x
            .bill 0 (fresh.size-st.size) 0 (f ((c,s),z) fresh)
    else .done false
  | .inr (.inr ()), (i,ct), f =>
    if (st.replay.get (k.cipher i ct)).isSome then f none st else
      let finish := fun v => Plan.read (encode w ct v)
        fun y : Lazy.Cell D R SS K => f (some y.2.2.1) st
      match st.matchesByKey.get (k.cipher i ct) with
      | some x => .read x fun y => finish y.2.2.2
      | none => finish (fb i)

def stream (cap : ℕ) (fb : Fin u → K) (owners : Owners u)
    (A : OracleComp (Source u D R K SS C S) X) (st : Store) : Plan (Lazy.Cell D R SS K) u M C :=
  A.construct' (C := fun _ => Store → Plan (Lazy.Cell D R SS K) u M C)
    (fun _ _ => .done false) (fun i t _ next s =>
      .bill (request k i) 0 0 (step k w P dummy pub cap fb owners i t next s))
    (fun _ => .done false) st

theorem stream_query (cap : ℕ) (fb : Fin u → K) (owners : Owners u)
    (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit)) (t : (Source u D R K SS C S).domain i)
    (f : (Source u D R K SS C S).range i → OracleComp (Source u D R K SS C S) X)
    (st : Store) :
    stream k w P dummy pub cap fb owners (liftM (OracleSpec.query i t) >>= f) st =
      .bill (request k i) 0 0 (step k w P dummy pub cap fb owners i t
        (fun v => stream k w P dummy pub cap fb owners (f v)) st) := rfl

def warm : List (Fin u) → (Owners u → Plan (Lazy.Cell D R SS K) u M C) →
    Plan (Lazy.Cell D R SS K) u M C
  | [], f => f .empty
  | i::is, f => warm is fun t =>
    .read (w.pk (pub i)) fun y =>
      let key := k.digest y.1
      .bill (5*key.length+16) (key.length+4) 0 (f (Owners.add t key i))

variable [Fintype K] [Nonempty K]

def program (cap : ℕ) (A : Attack u PK D R K SS C S) : Plan (Lazy.Cell D R SS K) u M C :=
  .draw (Fin u → K) fun fb =>
    warm k w pub (List.finRange u) fun owners => stream k w P dummy pub cap fb owners (A pub) {}

end
end Frodo.Security.Figure5Matching.Resources.Indexed
