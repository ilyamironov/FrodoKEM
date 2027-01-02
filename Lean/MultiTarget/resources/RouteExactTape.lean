import RouteCommon

/-! Each fixed completion of an XOR port is a permutation. The public
compiler will multiplex these circuits by the values fetched at boot. -/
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

open QROM (wordXor wordXor_cancel)

theorem Exact.ofInvolution (p : Profile) (U : Unitary I) (f : I → I)
    (hf : Function.Involutive f) (eq : ∀ s i, U s i = s (f i)) : Exact p U := by
  let e : Equiv.Perm I := ⟨f,f,hf,hf⟩
  have u : U = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e := by
    apply LinearIsometryEquiv.ext
    intro s; ext i; exact eq s i
  rw [u]
  exact Exact.perm p e

theorem Exact.op (h : Tape p) (T : Table p) (x : Op p n) :
    Exact p (Assembly.gate h T x.lower) := by
  cases x with
  | localGate g =>
    refine ⟨n,Function.Embedding.refl _,[g],?_⟩
    intro s t h
    have ht : t = s := by ext i; exact h i
    subst t; intro i; rfl
  | tap j i =>
    let f := Local.toggle (H:=Header p) i (fun x => ReplyPin.get x.1 j)
    refine Exact.ofInvolution p _ f ?_ (fun _ _ => rfl)
    rintro ⟨y,z⟩
    by_cases b : ReplyPin.get y j = true <;> simp [f,Local.toggle,b]
  | drive s j i =>
    let f : Register p n → Register p n := fun x => (ReplyPin.drive s j x.1 (x.2 i), x.2)
    exact Exact.ofInvolution p _ f (fun _ => Prod.ext (ReplyPin.drive_twice _ _ _ _) rfl)
      (fun _ _ => rfl)
  | shared =>
    let f : Register p n → Register p n := fun x =>
      (((x.1.1.1,wordXor x.1.1.2 (publicCode p (Shared.read T x.1.1.1))),x.1.2),x.2)
    exact Exact.ofInvolution p _ f (by intro x; simp only [f,wordXor_cancel]) (fun _ _ => rfl)
  | privateHash =>
    let f : Register p n → Register p n := fun x =>
      ((x.1.1,x.1.2.1,wordXor x.1.2.2 (privateCode p (h x.1.2.1))),x.2)
    exact Exact.ofInvolution p _ f (by intro x; simp only [f,wordXor_cancel]) (fun _ _ => rfl)

theorem Exact.tape (h : Tape p) (T : Table p) (xs : List (Op p n)) :
    Exact p (Assembly.gate h T (block xs)) := by
  induction xs with
  | nil => exact Exact.id p _
  | cons x xs ih => exact (Exact.op h T x).trans ih

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
