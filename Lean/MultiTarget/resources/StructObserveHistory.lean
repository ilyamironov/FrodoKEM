import StructObserveRecord

/-! # Place the visible state and all lower history cells injectively -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open StepCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}
namespace Observation
namespace Record
open Physical.HeaderGate Rewind
variable {a n k d : ℕ}
variable {I Y : Type} [Fintype I] [Fintype Y]

variable (t : PrivateCoins.Tape p) (T : Table p) (i : Fin n)

private theorem action_along (r : Word k) (e : Y ↪ Word a)
    (f : Control.Space I Y d → Register p n)
    (test : I → Bool) (read : ∀ s, (f s).2 i = test (Control.visible I Y d s))
    (b : Y) (out : Bool → Y) (V : Unitary (Register p ((a+n)+k)))
    (action : ∀ (h : Header p) (s : Word a) (x : Word n) (ψ : State (Register p ((a+n)+k))),
      V ψ (h,packed (Equiv.swap (e b) ((e ∘ out) (x i)) s) x r) =
      ψ (h,packed s x r)) :
    Along (putRecord e f r) (Control.record b (out ∘ test) d) V := by
  intro ψ ρ agree v
  rcases v with ⟨v,s⟩
  let bit := test (Control.visible I Y d s)
  let u := Equiv.swap b (out bit) v
  have h := action (f s).1 (e u) (f s).2 ρ
  rw [read s,Function.comp_apply,mapped] at h
  have undo : Equiv.swap b (out (test (Control.visible I Y d s))) u = v :=
    Equiv.swap_apply_self _ _ _
  rw [undo] at h
  change _ = ψ (u,s)
  refine Eq.trans ?_ (agree (u,s))
  simp only [putRecord]
  exact h

theorem block_along (m : Scratch a k) (r : Word k) (free : clean m r)
    (e : Y ↪ Word a) (f : Control.Space I Y d → Register p n)
    (test : I → Bool) (read : ∀ s, (f s).2 i = test (Control.visible I Y d s))
    (b : Y) (out : Bool → Y) :
    Along (putRecord e f r) (Control.record b (out ∘ test) d)
      (Assembly.gate t T (block ((atoms m (e b) (e ∘ out) i).map (emit p)))) :=
  action_along i r e f test read b out _ (record_pull t T m (e b) (e ∘ out) i r free)

/-- Realize the same permutation as Control.build at any history depth.
No condition is placed on the old label, including when blank = reply. -/
theorem record_along (m : Scratch a (k+1)) (r : Word (k+1)) (free : clean m r)
    (e : Y ↪ Word a) (f : Control.Space I Y d → Register p n)
    (test : I → Bool) (read : ∀ s, (f s).2 i = test (Control.visible I Y d s))
    (b : Y) (out : Bool → Y) :
    Along (putRecord e f r) (Control.record b (out ∘ test) d)
      (Assembly.gate t T (parse ((a+n)+k) (code (e b) (e ∘ out) i p m)).boot) := by
  rewrite [parse_code]
  exact block_along t T i m r free e f test read b out

def width (a n : ℕ) : ℕ → ℕ
  | 0 => n
  | d+1 => a + width a n d

theorem width_eq : width a n d = n + a*d := by
  induction d with
  | zero => simp [width]
  | succ d ih => rw [width,ih,Nat.mul_succ]; omega

theorem merge_inj {u v : Word a} {x y : Word n} (h : merge u x = merge v y) :
    u = v ∧ x = y := by
  constructor
  · funext j
    simpa using congrFun h (Fin.castAdd n j)
  · funext j
    simpa using congrFun h (Fin.natAdd a j)

def join (e : Y ↪ Word a) (f : I ↪ Register p n) : (Y × I) ↪ Register p (a+n) where
  toFun q := ((f q.2).1,merge (e q.1) (f q.2).2)
  inj' := by
    intro s t h
    have b := merge_inj (congrArg Prod.snd h)
    have hfst := congrArg Prod.fst h
    exact Prod.ext (e.injective b.1) (f.injective (Prod.ext hfst b.2))

def lift (e : Y ↪ Word a) (f : I ↪ Register p n) :
    (d : ℕ) → Control.Space I Y d ↪ Register p (width a n d)
  | 0 => f
  | d+1 => join e (lift e f d)

def index (a : ℕ) (i : Fin n) : (d : ℕ) → Fin (width a n d)
  | 0 => i
  | d+1 => Fin.natAdd a (index a i d)

theorem lift_read (e : Y ↪ Word a) (f : I ↪ Register p n) (i : Fin n)
    (s : Control.Space I Y d) :
    (lift e f d s).2 (index a i d) = (f (Control.visible I Y d s)).2 i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change merge (e s.1) (lift e f d s.2).2 (Fin.natAdd a (index a i d)) = _
    rw [hi]
    exact ih s.2

theorem putRecord_injective (e : Y ↪ Word a) (f : Control.Space I Y d ↪ Register p n)
    (r : Word k) : Function.Injective (putRecord e f r) := by
  intro s t h
  have b := merge_inj (merge_inj (congrArg Prod.snd h)).1
  have hfst := congrArg Prod.fst h
  exact Prod.ext (e.injective b.1) (f.injective (Prod.ext hfst b.2))

/-- Position of the source target, below the previous d history cells. -/
def target (a d : ℕ) (r : Cursors p w u) :=
  index a (Fin.natAdd (Translate.spill p) r.target) d

def source (p : Profile) (w : ℕ) (e : Y ↪ Word a) (d : ℕ) :=
  lift e (Translate.reorder p w).toEmbedding d

theorem source_read (e : Y ↪ Word a) (r : Cursors p w u) (s : Control.Space (Wires p w) Y d) :
    (source p w e d s).2 (target a d r) =
      (Control.visible (Wires p w) Y d s).2.2.2 r.target := by
  unfold source target
  rw [lift_read]
  simp [Translate.reorder,Translate.extend,view,concat,finSumFinEquiv]

/-- Exact parsed implementation for the original observation, allowing a
tagging of its label into the larger alphabet of the history machine. -/
theorem source_record (d : ℕ)
    (m : Scratch a (k+1)) (q : Word (k+1)) (free : clean m q)
    (e : Y ↪ Word a) (r : Cursors p w u) (b : Y) (tag : Wires p w → Y) :
    Along (putRecord e (source p w e d) q) (Control.record b (tag ∘ label r) d)
      (Assembly.gate t T (parse ((a + width a (Translate.width p w) d) + k)
        (code (e b) (e ∘ (fun bit => tag (blank p w bit))) (target a d r) p m)).boot) := by
  exact record_along t T (target a d r) m q free e (source p w e d)
    (fun v => v.2.2.2 r.target) (source_read e r) b (fun bit => tag (blank p w bit))

end Record
end Observation
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
