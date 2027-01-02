import AddressWireGates
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open WidePort.Switch (Lane)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w q : ℕ}

/-! Multiplexed addresses are supplied as work bits. The static routing
does not inspect the values. Multiple destinations may share a control. -/
def transfers (port : Fin n → Pin p) (src : Fin n → Fin w) (js : List (Fin n)) :=
  js.map fun j => Instr.write (src j) (port j)

def routeT (src : Fin (keyBits p) → Fin w) : List (Instr p w) :=
  transfers Sum.inl src (List.finRange _)

def routeH (src : Fin (bits p) → Fin w) : List (Instr p w) :=
  transfers Sum.inr src (List.finRange _)

private def scatter (x s : Bits n) : List (Fin n) → Bits n
  | [] => x
  | i::is => flipAt i (s i) (scatter x s is)

private theorem scatter_at (x s : Bits n) (js : List (Fin n)) (hj : js.Nodup) (i : Fin n) :
    scatter x s js i = if i ∈ js then (x i ^^ s i) else x i := by
  induction js with
  | nil => simp [scatter]
  | cons j js ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp hj
    by_cases hji : i = j
    · subst j
      cases hb : s i <;> simp [scatter,flipAt,hb,Local.flip,ih nd,h]
    · cases hb : s j <;> simp [scatter,flipAt,hb,Local.flip,hji,ih nd]

private theorem scatter_all (x s : Bits n) :
    scatter x s (List.finRange _) = QROM.wordXor x s := by
  funext i
  rw [scatter_at _ _ _ (List.nodup_finRange _),ite_eq_left (by simp)]
  rfl

variable (h : Tape p) (T : Table p) (ψ : State (Space p w))
variable (x : Bits (keyBits p)) (y : Bits (bits p)) (u : Header p) (r : Bits w)

private theorem writeT (src : Fin (keyBits p) → Fin w) (js : List (Fin (keyBits p))) :
    gate h T (run (transfers Sum.inl src js)) ψ ((x,y),u,r) =
      ψ ((scatter x (r ∘ src) js,y),u,r) := by
  induction js generalizing ψ with
  | nil => rfl
  | cons j js ih =>
    let a : Instr p w := .write (src j) (.inl j)
    change gate h T (run (transfers Sum.inl src js)) (gate h T a.lower ψ) ((x,y),u,r) = _
    rw [ih]
    rfl

private theorem writeH (src : Fin (bits p) → Fin w) (js : List (Fin (bits p))) :
    gate h T (run (transfers Sum.inr src js)) ψ ((x,y),u,r) =
      ψ ((x,scatter y (r ∘ src) js),u,r) := by
  induction js generalizing ψ with
  | nil => rfl
  | cons j js ih =>
    let a : Instr p w := .write (src j) (.inr j)
    change gate h T (run (transfers Sum.inr src js)) (gate h T a.lower ψ) ((x,y),u,r) = _
    rw [ih]
    rfl

theorem routeT_at (src : Fin (keyBits p) → Fin w) :
    gate h T (run (routeT src)) ψ ((x,y),u,r) =
      ψ ((QROM.wordXor x (r ∘ src),y),u,r) := by
  rw [routeT,writeT,scatter_all]

theorem routeH_at (src : Fin (bits p) → Fin w) :
    gate h T (run (routeH src)) ψ ((x,y),u,r) =
      ψ ((x,QROM.wordXor y (r ∘ src)),u,r) := by
  rw [routeH,writeH,scatter_all]

theorem twiceT (src : Fin (keyBits p) → Fin w) :
    gate h T (run (routeT src ++ routeT src)) ψ = ψ := by
  rw [run_append]
  ext ⟨⟨x,y⟩,u,r⟩
  rw [LinearIsometryEquiv.trans_apply,routeT_at,routeT_at,QROM.wordXor_cancel]

theorem twiceH (src : Fin (bits p) → Fin w) :
    gate h T (run (routeH src ++ routeH src)) ψ = ψ := by
  rw [run_append]
  ext ⟨⟨x,y⟩,u,r⟩
  rw [LinearIsometryEquiv.trans_apply,routeH_at,routeH_at,QROM.wordXor_cancel]

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
