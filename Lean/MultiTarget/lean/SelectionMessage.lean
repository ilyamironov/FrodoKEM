import PublicSelectionGame

/-! Selecting a message together with the user does not change the
success probability when the user's marginal distribution is fixed. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open private Figure5QuantumCPA.mean_bind Figure5QuantumCPA.mean_pure
  from SecurityProofs.Quantum.Figure5.QuantumRecovery
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4500

abbrev MessageSelection (p : Profile) (u : ℕ) :=
  (Seed p → Row p .enc) → (Fin u → Pub p) → PMF (Option (Fin u × Field p))

variable {p : Profile} {u : ℕ} (base : Ietf.Primitives)

def MessageSelection.user (s : MessageSelection p u) : Selection p u :=
  fun E pk => (s E pk).map (Option.map Prod.fst)

def Selection.withZero (s : Selection p u) : MessageSelection p u :=
  fun E pk => (s E pk).map (Option.map (fun i => (i,Vector.replicate p.secBytes 0)))

theorem Selection.user_withZero (s : Selection p u) : s.withZero.user = s := by
  funext E pk
  rw [MessageSelection.user, Selection.withZero,PMF.map_comp]
  have h : (Option.map Prod.fst ∘ Option.map
      (fun i : Fin u => (i,Vector.replicate p.secBytes (0:UInt8)))) = id := by
    funext i
    cases i <;> rfl
  rw [h,PMF.map_id]

def selFailMessage (s : MessageSelection p u) : ℝ :=
  mean (tableLaw p) fun T => mean (flat (Fin u → Material p)) fun key =>
    mean (s (T .enc) (fun i => (plainKey base T (key i)).1)) fun j =>
      j.elim 0 (fun pair => freshError base T (key pair.1) pair.2)

theorem selFailMessage_eq (s : MessageSelection p u) :
    selFailMessage base s = selFail base s.user := by
  unfold selFailMessage selFail MessageSelection.user
  simp only [PMF.map,Function.comp_apply,Figure5QuantumCPA.mean_bind,Figure5QuantumCPA.mean_pure,
    freshError_eq_rate]
  apply congrArg (mean (tableLaw p))
  funext T
  apply congrArg (mean (flat (Fin u → Material p)))
  funext key
  apply congrArg (mean (s (T .enc) (fun i => (plainKey base T (key i)).1)))
  funext j
  cases j <;> rfl

theorem selFail_withZero (s : Selection p u) :
    selFailMessage base s.withZero = selFail base s := by
  rw [selFailMessage_eq,Selection.user_withZero]

end
end Frodo.Security.SeedOnly.Wire
