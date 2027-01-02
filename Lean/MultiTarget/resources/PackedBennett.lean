/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in CSLib-LICENSE.
Original author: Samuel Schlesinger

Modified for this project. Lean 4.36 port of the De Morgan gate templates
and Bennett XOR construction in CslibFrontier/Computability/Circuit/Quantum/
Reversible.lean and ReversibleArith.lean, cslib-community/cslib-frontier
48326125909bb4936cc542bfe2571c8a462d8cc0. Use Local gates, typed postorder
operands, an additional bit comparison, and amplitude semantics here.
-/
import DirectEventTape
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Bennett
open QuantumPuncture QuantumSparseStorage.Reversible Physical.HeaderGate StructExpr
open scoped Classical
noncomputable section
set_option maxHeartbeats 740000
set_option maxRecDepth 8800
variable {H I : Type} {n : ℕ}

inductive Bin where
  | and | or | eq

def Bin.eval : Bin → Bool → Bool → Bool
  | .and => (· && ·)
  | .or => (· || ·)
  | .eq => (· == ·)

def gateCodes (H : Type) (a b t : Fin n) : Bin → List (Local H n)
  | .and => [.ccx a b t]
  | .or => [.cx a t, .cx b t, .ccx a b t]
  | .eq => [.cx a t, .cx b t, .x t]

theorem gateCodes_ok (H : Type) [Fintype H] (x : Word n) {a b t : Fin n}
    (ha : a ≠ t) (hb : b ≠ t) (hab : a ≠ b) (g : Bin) :
    Goes (gateCodes H a b t g) x (put x t (g.eval (x a) (x b))) := by
  have cc (w : Word n) :
      Goes ([.ccx a b t] : List (Local H n)) w (put w t (w a && w b)) := by
    intro h s
    change (Local.ccx a b t).run s _ = _
    rw [Local.run,dite_eq_left (And.intro ha (And.intro hb hab))]
    exact toggle_put h _ _ (fun y => y.2 a && y.2 b) _ s
  have first := (copy H x ha).cat (copy H _ hb)
  rw [other _ _ hb,put_put] at first
  cases g with
  | and => exact cc x
  | or =>
    have q := first.cat (cc _)
    rw [other _ _ ha,other _ _ hb,put_put] at q
    have e : ((x a ^^ x b) ^^ (x a && x b)) = (x a || x b) := by
      cases x a <;> cases x b <;> rfl
    rw [e] at q
    exact q
  | eq =>
    have q := first.cat (flip H _ t)
    rw [put_put] at q
    have e : ((x a ^^ x b) ^^ true) = (x a == x b) := by
      cases x a <;> cases x b <;> rfl
    rw [e] at q
    exact q

inductive Formula (I : Type) where
  | var (i : I)
  | bit (v : Bool)
  | join (g : Bin) (l r : Formula I)

namespace Formula

def eval (x : I → Bool) : Formula I → Bool
  | .var i => x i
  | .bit v => v
  | .join g l r => g.eval (eval x l) (eval x r)

def nodes : Formula I → ℕ
  | .var _ | .bit _ => 1
  | .join _ l r => l.nodes + r.nodes + 1

theorem pos (f : Formula I) : 0 < f.nodes := by cases f <;> simp [nodes]

def last (f : Formula I) (k : ℕ) := k + (f.nodes - 1)

theorem last_succ (f : Formula I) (k : ℕ) : f.last k + 1 = k + f.nodes := by
  have := f.pos
  unfold last
  omega

def codes (B : StructExpr.Bank I n) (H : Type) : Formula I → ℕ → List (Local H n)
  | .var i, k => [.cx (B.src i) (B.pos k)]
  | .bit v, k => if v then [.x (B.pos k)] else []
  | .join g l r, k =>
    let a := l.last k
    let b := r.last (a+1)
    l.codes B H k ++ r.codes B H (a+1) ++ gateCodes H (B.pos a) (B.pos b) (B.pos (b+1)) g

theorem codes_ok {B : StructExpr.Bank I n} (H : Type) [Fintype H] (h : Good B)
    (f : Formula I) (k : ℕ) (x : Word n)
    (fr : Fresh B k x) (fit : f.last k < B.cap) :
    ∃ y, Trace B (f.codes B H k) k (f.last k+1) x y ∧
      y (B.pos (f.last k)) = f.eval (x ∘ B.src) := by
  induction f generalizing k x with
  | var i =>
    change k < B.cap at fit
    refine ⟨_,write h fit fr (x (B.src i)) _ ?_⟩
    intro b
    have a := copy H (put x B.dst b) (h.clear i k fit.le)
    rw [other _ _ (h.sep i)] at a
    exact a
  | bit v =>
    change k < B.cap at fit
    refine ⟨_,write h fit fr v _ ?_⟩
    intro b
    cases v
    · rw [put_off]; exact fun _ _ => rfl
    · exact flip H _ _
  | join g l r hl hr =>
    let i := l.last k
    let j := r.last (i+1)
    have ki : k ≤ i := Nat.le_add_right _ _
    have ij : i < j := Nat.le_add_right _ _
    have eq : last (join g l r) k = j + 1 := by
      have := l.pos
      have := r.pos
      simp only [j,i,last,nodes]
      omega
    rw [eq] at fit ⊢
    obtain ⟨y,ty,vy⟩ := hl k x fr (by omega)
    obtain ⟨z,tz,vz⟩ := hr (i+1) y ty.fresh (by omega)
    have step : ∃ w, Trace B (gateCodes H (B.pos i) (B.pos j) (B.pos (j+1)) g)
        (j+1) (j+1+1) z w ∧ w (B.pos (j+1)) = g.eval (z (B.pos i)) (z (B.pos j)) := by
      refine ⟨_,write h fit tz.fresh _ _ ?_⟩
      intro b
      have u := gateCodes_ok H (put z B.dst b)
        (h.inj i (j+1) (by omega) (by omega) (by omega))
        (h.inj j (j+1) (by omega) (by omega) (by omega))
        (h.inj i j (by omega) (by omega) (by omega)) g
      rw [other _ _ (h.far i (by omega)),other _ _ (h.far j (by omega))] at u
      exact u
    obtain ⟨w,tw,vw⟩ := step
    refine ⟨w,(ty.cat tz (by omega)).cat tw (by omega),?_⟩
    change z (B.pos j) = _ at vz
    change y (B.pos i) = _ at vy
    rw [vw,tz.low i (by omega),vy,vz,ty.same,eval]

end Formula

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Bennett
