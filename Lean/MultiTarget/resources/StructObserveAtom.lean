import StructObserveSparse
import StructAtom

/-! # Live packed columns for an observation record

The history update is a permutation of the outermost record. An arbitrary
predicate on the lower history, including its sparse occupancy, is invariant.
No global injectivity of the sparse encoding or agreement premise is needed. -/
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
set_option maxHeartbeats 80000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}
namespace Observation
namespace Record
open Physical.HeaderGate Rewind
variable {a n k d : ℕ}
variable {I Y K : Type} [Fintype I] [Fintype Y] [Fintype K]

theorem column_of_pull (V : Unitary K) (x y : K) (pull : ∀ ψ, V ψ y = ψ x) (c : ℂ) :
    V (EuclideanSpace.single x c) = EuclideanSpace.single y c := by
  apply ext_inner_right ℂ
  intro z
  obtain ⟨ψ,rfl⟩ := V.surjective z
  rw [V.inner_map_map,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left,pull]

variable (t : PrivateCoins.Tape p) (T : Table p)
theorem perm_columns {wt : I → ℕ} {B : ℕ} (L : Assembly.Layout wt B K)
    (P : I → Prop) (σ : Equiv.Perm I) (keep : ∀ x, P x → P (σ x)) (V : Unitary K)
    (g : I → K) (align : L.label = g)
    (pull : ∀ x ψ, V ψ (g (σ x)) = ψ (g x)) :
    ∀ x, P x → V (L.pack (EuclideanSpace.single x 1)) =
      L.pack (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ (EuclideanSpace.single x 1)) ∧
      Routed.On P (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ (EuclideanSpace.single x 1)) := by
  intro x hx
  rw [EuclideanSpace.piLpCongrLeft_single,L.single,L.single,align]
  exact ⟨column_of_pull _ _ _ (pull x) _,Routed.single_on _ (keep x hx)⟩

variable (i : Fin n) (e : Y ↪ Word a) (f : Control.Space I Y d → Register p n)
  (test : I → Bool) (read : ∀ s, (f s).2 i = test (Control.visible I Y d s))
  (b : Y) (out : Bool → Y)

include read in
theorem action_pull (r : Word k) (V : Unitary (Register p ((a+n)+k)))
    (action : ∀ (h : Header p) (s : Word a) (x : Word n) (ψ : State (Register p ((a+n)+k))),
      V ψ (h,packed (Equiv.swap (e b) ((e ∘ out) (x i)) s) x r) =
        ψ (h,packed s x r))
    (v : Y × Control.Space I Y d) (ψ : State (Register p ((a+n)+k))) :
    V ψ (putRecord e f r (Control.recordPerm b (out ∘ test) d v)) =
      ψ (putRecord e f r v) := by
  rcases v with ⟨y,s⟩
  have h := action (f s).1 (e y) (f s).2 ψ
  rw [read s,Function.comp_apply,mapped] at h
  simp only [putRecord,Control.recordPerm,Equiv.coe_fn_mk,Function.comp_apply]
  exact h

include read in
theorem block_action_pull (m : Scratch a k) (r : Word k) (free : clean m r)
    (v : Y × Control.Space I Y d) (ψ : State (Register p ((a+n)+k))) :
    Assembly.gate t T (block ((atoms m (e b) (e ∘ out) i).map (emit p)))
      ψ (putRecord e f r (Control.recordPerm b (out ∘ test) d v)) =
      ψ (putRecord e f r v) :=
  action_pull i e f test read b out r
    (Assembly.gate t T (block ((atoms m (e b) (e ∘ out) i).map (emit p))))
    (record_pull t T m (e b) (e ∘ out) i r free) v ψ

theorem atom_of_pull {wt : I → ℕ} {B : ℕ}
    (L : Assembly.Layout wt B (Register p (w+1))) (l : Routed.Ops p w)
    (P : I → Prop) (σ : Equiv.Perm I) (keep : ∀ x, P x → P (σ x))
    (U : Unitary I) (hu : U = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ)
    (g : I → Register p (w+1)) (align : L.label = g)
    (pull : ∀ x ψ, Assembly.gate t T (block l) ψ (g (σ x)) = ψ (g x)) :
    Routed.Atom L t T P P U l := by
  subst U
  exact perm_columns L P σ keep (Assembly.gate t T (block l)) g align pull

include read in
theorem abstract_atom {wt : Y × Control.Space I Y d → ℕ} {B : ℕ}
    (r : Word (k+1)) (L : Assembly.Layout wt B (Register p ((a+n)+k+1)))
    (align : L.label = putRecord (a:=a) (n:=n) (k:=k+1) e f r) (P : Control.Space I Y d → Prop)
    (l : List (Op p ((a+n)+(k+1))))
    (h : ∀ (v : Y × Control.Space I Y d) (ψ : State (Register p ((a+n)+(k+1)))),
      Assembly.gate t T (block l) ψ
        (putRecord (a:=a) (n:=n) (k:=k+1) e f r (Control.recordPerm b (out ∘ test) d v)) =
      ψ (putRecord (a:=a) (n:=n) (k:=k+1) e f r v)) :
    Routed.Atom L t T (fun x => P x.2) (fun x => P x.2) (Control.record b (out ∘ test) d) l :=
  atom_of_pull t T L l (fun x => P x.2)
    (Control.recordPerm b (out ∘ test) d) (fun _ h => h) (Control.record b (out ∘ test) d)
    rfl (putRecord (a:=a) (n:=n) (k:=k+1) e f r) align h

include read in
theorem record_atom {wt : Y × Control.Space I Y d → ℕ} {B : ℕ}
    (m : Scratch a (k+1)) (r : Word (k+1)) (free : clean m r)
    (L : Assembly.Layout wt B (Register p ((a+n)+k+1)))
    (align : L.label = putRecord (a:=a) (n:=n) (k:=k+1) e f r) (P : Control.Space I Y d → Prop) :
    Routed.Atom L t T (fun x => P x.2) (fun x => P x.2) (Control.record b (out ∘ test) d)
      ((atoms (a:=a) (n:=n) (k:=k+1) m (e b) (e ∘ out) i).map (emit p)) :=
  abstract_atom t T i e f test read b out r L align P
    ((atoms (a:=a) (n:=n) (k:=k+1) m (e b) (e ∘ out) i).map (emit p))
    (block_action_pull (a:=a) (n:=n) (k:=k+1) t T i e f test read b out m r free)

end Record
end Observation
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
