import Selector.ExplicitCompiler
import Selector.ClassicalCCA

/-!
# Explicit rejection at fixed G and H tables

The source is the classical GHS25 query interface. The challenge bit is
shared by all users. A true bit requests independent keys. The per-user
history blocks only previously issued ciphertexts, including their salts.
Both the public refusal and ordinary rejection give the answer `none`.
-/

namespace Frodo.Security.GHS.ClassicalExplicit
open Games OracleComp OracleSpec
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {PK SK M S C R K α : Type} {u cap : ℕ}
  [DecidableEq PK] [DecidableEq C] [DecidableEq S]
  [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
  (P : STU.Base PK SK C M R) (ks : Fin u → PK × SK) (b sim : Bool)
  (g : PK × M → S → R) (f : PK × M → C × S → K)

/-- With `sim = false` use the secret decoder and the full re-encryption
check. With `sim = true` use only the log of public G responses. -/
def fixed (a : OracleComp (Theorem8.Source u PK M S C R K) α) :
    List ((PK × M × S) × R) → Hist u cap (C × S) → ProbComp α :=
  a.construct' (fun x _ _ => pure x)
    (fun i t _ next seen h => match i,t,next with
    | .inl (.inl n),t,k => OracleComp.lift (query (spec:=unifSpec) n t) >>= fun v => k v seen h
    | .inl (.inr (.inl ())),((p,m),s),k =>
      let r := g (p,m) s
      k r (((p,m,s),r) :: seen) h
    | .inl (.inr (.inr ())),a,k => k (f a.1 a.2) seen h
    | .inr (.inl ()),j,k =>
      if room : (h.entries j).length < cap then do
        let m ← STU.draw M
        let s ← STU.draw S
        let fresh ← Games.uniform K
        let p := (ks j).1
        let ct := (P.enc p m (g (p,m) s),s)
        k (ct,if b then fresh else f (p,m) ct) seen (h.record j ct room)
      else failure
    | .inr (.inr ()),(j,c,s),k =>
      let p := (ks j).1
      let ans := if (c,s) ∈ h.entries j then none
                 else if sim then findMessage P.enc p c s seen
                 else STU.checked P (fun m => g (p,m)) p (ks j).2 (c,s)
      k (ans.map fun m => f (p,m) (c,s)) seen h)
    (fun _ _ => failure)

variable (seen : List ((PK × M × S) × R)) (h : Hist u cap (C × S))

@[simp] theorem fixed_pure (x : α) :
    fixed P ks b sim g f (pure x) seen h = pure x := rfl

@[simp] theorem fixed_failure :
    fixed P ks b sim g f (α:=α) failure seen h = failure := rfl

local notation "Src" => Theorem8.Source u PK M S C R K

@[simp] theorem fixed_coin (n : ℕ) (t : Unit) (k : Fin (n+1) → OracleComp Src α) :
    fixed P ks b sim g f (OracleComp.lift (query (spec:=Src) (.inl (.inl n)) t) >>= k) seen h =
      (OracleComp.lift (query (spec:=unifSpec) n t) >>= fun v =>
        fixed P ks b sim g f (k v) seen h) := rfl

@[simp] theorem fixed_g (p : PK) (m : M) (s : S) (k : R → OracleComp Src α) :
    fixed P ks b sim g f
      (OracleComp.lift (query (spec:=Src) (.inl (.inr (.inl ()))) ((p,m),s)) >>= k) seen h =
    fixed P ks b sim g f (k (g (p,m) s)) (((p,m,s),g (p,m) s) :: seen) h := rfl

@[simp] theorem fixed_f (a : (PK × M) × C × S) (k : K → OracleComp Src α) :
    fixed P ks b sim g f
      (OracleComp.lift (query (spec:=Src) (.inl (.inr (.inr ()))) a) >>= k) seen h =
    fixed P ks b sim g f (k (f a.1 a.2)) seen h := rfl

@[simp] theorem fixed_challenge (j : Fin u) (k : (C × S) × K → OracleComp Src α) :
    fixed P ks b sim g f
      (OracleComp.lift (query (spec:=Src) (.inr (.inl ())) j) >>= k) seen h =
      (if room : (h.entries j).length < cap then do
        let m ← STU.draw M
        let s ← STU.draw S
        let fresh ← Games.uniform K
        let p := (ks j).1
        let ct := (P.enc p m (g (p,m) s),s)
        fixed P ks b sim g f (k (ct,if b then fresh else f (p,m) ct)) seen (h.record j ct room)
      else failure) := rfl

@[simp] theorem fixed_decap (j : Fin u) (c : C) (s : S) (k : Option K → OracleComp Src α) :
    fixed P ks b sim g f
      (OracleComp.lift (query (spec:=Src) (.inr (.inr ())) (j,c,s)) >>= k) seen h =
      (let p := (ks j).1
       let ans := if (c,s) ∈ h.entries j then none
                  else if sim then findMessage P.enc p c s seen
                  else STU.checked P (fun m => g (p,m)) p (ks j).2 (c,s)
       fixed P ks b sim g f (k (ans.map fun m => f (p,m) (c,s))) seen h) := rfl

end
end Frodo.Security.GHS.ClassicalExplicit
