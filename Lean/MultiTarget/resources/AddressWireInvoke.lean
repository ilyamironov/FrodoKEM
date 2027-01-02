import AddressWireRoute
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

/-! A full request loads the address, performs one oracle action,
and uncomputes the address. The equalities are pointwise in arbitrary
input amplitudes, so they also cover superposed work registers. -/
def invokeT (src : Fin (keyBits p) → Fin w) : List (Instr p w) :=
  routeT src ++ [Instr.queryT] ++ routeT src

def invokeH (src : Fin (bits p) → Fin w) : List (Instr p w) :=
  routeH src ++ [Instr.queryH] ++ routeH src

variable (h : Tape p) (T : Table p) (ψ : State (Space p w))

theorem invokeT_at (src : Fin (keyBits p) → Fin w) (s : Shared.Address p)
    (x : Bits (keyBits p)) (y : Bits (bits p)) (a : Shared.Address p)
    (b : Bits (rowBits p)) (v : PortH p) (r : Bits w)
    (ok : QROM.wordXor x (r ∘ src) = publicAddr p s) :
    gate h T (run (invokeT src)) ψ ((x,y),((a,b),v),r) =
      ψ ((x,y),((a,QROM.wordXor b (publicCode p (Shared.read T s))),v),r) := by
  rw [invokeT,run_append,run_append,LinearIsometryEquiv.trans_apply,routeT_at,
    LinearIsometryEquiv.trans_apply,ok]
  change gate h T (shared p w) (gate h T (run (routeT src)) ψ) _ = _
  rw [public_ok,routeT_at,← ok,QROM.wordXor_cancel]

theorem invokeH_at (src : Fin (bits p) → Fin w) (s : Figure5QuantumCPA.Addr p)
    (x : Bits (keyBits p)) (y : Bits (bits p)) (u : PortT p)
    (b : Bits (p.secBytes*8)) (r : Bits w)
    (ok : QROM.wordXor y (r ∘ src) = privateAddr p s) :
    gate h T (run (invokeH src)) ψ ((x,y),(u,blank p,b),r) =
      ψ ((x,y),(u,blank p,QROM.wordXor b (privateCode p (h s))),r) := by
  rw [invokeH,run_append,run_append,LinearIsometryEquiv.trans_apply,routeH_at,
    LinearIsometryEquiv.trans_apply,ok]
  change gate h T (privateHash p w) (gate h T (run (routeH src)) ψ) _ = _
  rw [private_ok,routeH_at,← ok,QROM.wordXor_cancel]

theorem invokeT_clean (src : Fin (keyBits p) → Fin w) (s : Shared.Address p)
    (a : Shared.Address p) (b : Bits (rowBits p)) (v : PortH p) (r : Bits w)
    (ok : r ∘ src = publicAddr p s) :
    gate h T (run (invokeT src)) ψ (empty p,((a,b),v),r) =
      ψ (empty p,((a,QROM.wordXor b (publicCode p (Shared.read T s))),v),r) :=
  invokeT_at h T ψ src s _ _ a b v r (by rw [ok];funext i;exact Bool.false_xor _)

theorem invokeH_clean (src : Fin (bits p) → Fin w) (s : Figure5QuantumCPA.Addr p)
    (u : PortT p) (b : Bits (p.secBytes*8)) (r : Bits w)
    (ok : r ∘ src = privateAddr p s) :
    gate h T (run (invokeH src)) ψ (empty p,(u,blank p,b),r) =
      ψ (empty p,(u,blank p,QROM.wordXor b (privateCode p (h s))),r) :=
  invokeH_at h T ψ src s _ _ u b r (by rw [ok];funext i;exact Bool.false_xor _)

/-- Match the old operation under the work-to-address placement.
The legacy address is left intact at its original value. -/
theorem invokeT_legacy (src : Fin (keyBits p) → Fin w) (s : Shared.Address p)
    (b : Bits (rowBits p)) (v : PortH p) (r : Bits w) (ok : r ∘ src = publicAddr p s) :
    gate h T (run (invokeT src)) ψ (empty p,((s,b),v),r) =
      gate h T (Op.shared (p:=p) (w:=w)).lower
        (WithLp.toLp 2 fun i => ψ (empty p,i)) (((s,b),v),r) := by
  rw [invokeT_clean h T ψ src s _ _ _ _ ok]
  exact (expand_apply T (WithLp.toLp 2 fun i => ψ (empty p,i)) s b v r).symm

def park (s : Figure5QuantumCPA.Addr p) : Equiv.Perm (Register p w) where
  toFun i := ((i.1.1,Equiv.swap s (blank p) i.1.2.1,i.1.2.2),i.2)
  invFun i := ((i.1.1,Equiv.swap s (blank p) i.1.2.1,i.1.2.2),i.2)
  left_inv i := by simp
  right_inv i := by simp

theorem invokeH_legacy (src : Fin (bits p) → Fin w) (s : Figure5QuantumCPA.Addr p)
    (u : PortT p) (b : Bits (p.secBytes*8)) (r : Bits w) (ok : r ∘ src = privateAddr p s) :
    gate h T (run (invokeH src)) ψ (empty p,(u,blank p,b),r) =
      gate h T (Op.privateHash (p:=p) (w:=w)).lower
        (WithLp.toLp 2 fun i => ψ (empty p,park s i)) ((u,s,b),r) := by
  rw [invokeH_clean h T ψ src s _ _ _ ok]
  let v : State (Register p w) := WithLp.toLp 2 fun i => ψ (empty p,park s i)
  have e : gate h T (Op.privateHash (p:=p) (w:=w)).lower v ((u,s,b),r) =
      v ((u,s,QROM.wordXor b (privateCode p (h s))),r) :=
    Program.xor_apply (viewH p w) (privateCode p) h v s b (u,r)
  refine Eq.trans ?_ e.symm
  simp only [v,park,Equiv.coe_fn_mk,Equiv.swap_apply_left]

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
