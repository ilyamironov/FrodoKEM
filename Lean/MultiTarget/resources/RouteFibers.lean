import RouteExactTape

/-! Place a finite collection of exact blocks in a common width. Different
histories or public tapes may have different register types. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {D : J → Type} [∀ j, Fintype (D j)] (U : ∀ j, Unitary (D j))

def Together (p : Profile) (n : ℕ) :=
  ∃ e : (Σ j, D j) ↪ Register p n, ∃ xs : List (Local (Header p) n),
    ∀ j, Along (fun i => e ⟨j,i⟩) (U j) (exec xs)

theorem Together.place {n : ℕ} (h : Together U p n) (le : n ≤ w)
    (e : (Σ j, D j) ↪ Register p w) :
    ∃ ys : Pad p w, ∀ j, Along (fun i => extend (e ⟨j,i⟩)) (U j) (exec ys) := by
  obtain ⟨f,xs,hx⟩ := h
  let g := f.trans (increase (p:=p) le)
  let idx : Fin n ↪ Fin w := ⟨Fin.castLE le,fun _ _ a => Fin.ext (congrArg (@Fin.val w) a)⟩
  let zs := xs.map (Placement.wire idx)
  have stage (j : J) : Along (fun i => g ⟨j,i⟩) (U j) (exec zs) :=
    nest (f:=fun i => f ⟨j,i⟩) (g:=increase le) (hx j) (widen idx (fun _ => false) xs)
  obtain ⟨m,hm⟩ := ext_along zs
  obtain ⟨a,_,ha⟩ := renameAll e g
  obtain ⟨b,_,hb⟩ := renameAll g e
  refine ⟨a ++ m ++ b,?_⟩
  intro j s t ht i
  rw [chain_cat,chain_cat,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply]
  exact (hb _ ⟨j,i⟩).trans (nest (f:=fun i => g ⟨j,i⟩) (g:=extEmb p w) (stage j) hm s (exec a t)
    (fun x => (ha _ ⟨j,x⟩).trans (ht x)) i)

def group (p : Profile) (n : ℕ) (f : ∀ j, D j ↪ Register p n) :
    (Σ j, D j) ↪ Register p (n+Fintype.card J) where
  toFun x := Physical.Suffix.append (digits J x.1) (f x.1 x.2)
  inj' := by
    rintro ⟨j,i⟩ ⟨k,r⟩ h
    simp only [Physical.Suffix.append, Prod.mk.injEq, Equiv.apply_eq_iff_eq] at h
    have e := (digits J).injective h.2.2
    subst k
    exact congrArg (Sigma.mk j) ((f j).injective (Prod.ext h.1 h.2.1))

theorem Together.trans {V : ∀ j, Unitary (D j)} (a : Together U p n)
    (b : Together V p w) : Together (fun j => (U j).trans (V j)) p (reserve (max n w)) := by
  let e := a.choose.trans (increase (Nat.le_max_left n w))
  obtain ⟨r,hr⟩ := Together.place U a (Nat.le_max_left n w) e
  obtain ⟨s,hs⟩ := Together.place V b (Nat.le_max_right n w) e
  refine ⟨e.trans (extEmb p _),r ++ s,fun j => ?_⟩
  rw [chain_cat];exact (hr j).then_gate (hs j)

def tagging (b : Bool) : Register p n ↪ Register p (n+2) where
  toFun := tag b false
  inj' := by
    intro a c h; simp only [Structural.Control.tag,Physical.Suffix.append,
      Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2.1

def choice (j : J) (s : Finset J) := if j ∈ s then U j else LinearIsometryEquiv.refl ℂ _

theorem singleArm (f : ∀ j, D j ↪ Register p n)
    (gs : ∀ _ : J, List (Local (Header p) n))
    (ok : ∀ j, Along (f j) (U j) (exec (gs j))) (j : J) :
    Together (fun i => choice U i {j}) p (n+2+Fintype.card J) := by
  let a (i : J) := (f i).trans (tagging (decide (i = j)))
  let g := compileAll (gs j)
  refine ⟨group p _ a,g.map (Placement.wire (front _ _)),?_⟩
  intro i
  have h : Along (a i) (choice U i {j}) (exec g) := by
    by_cases ne : i = j
    · subst i
      simp only [a,decide_true,choice,Finset.mem_singleton,ite_true]
      exact nest (f:=f j) (g:=tag true false) (ok j) (all_ok true (gs j))
    · simp only [a,decide_eq_false ne,choice,Finset.mem_singleton,ite_eq_right ne]
      have idle : Along (f i) (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _) :=
        fun _ _ h => h
      exact nest (f:=f i) (g:=tag false false) idle (all_ok false (gs j))
  exact nest (f:=a i) (g:=Physical.Suffix.append (digits J i)) h (append_along _ _)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
