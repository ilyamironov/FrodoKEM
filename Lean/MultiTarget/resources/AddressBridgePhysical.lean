import AddressBridgeCopy
import AddressBridgeCost
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open StructPort Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w m q : ℕ} {A I R D : Type}

attribute [local irreducible] exchange

theorem compiled_exchange {e : Header p ≃ D × Bits n} (f : Router e) (dst : Fin n ↪ Fin w)
    (c : Coins p q) :
    compile c (exchange f dst) = (run (exchange f dst)).lower (PrivateCoins.eval c) := by
  have aux (js : List (Fin n)) : compile c (sweep f dst js) =
      (run (sweep f dst js)).lower (PrivateCoins.eval c) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      change compile c (drive f dst j :: tap f dst j :: drive f dst j :: sweep f dst js) = _
      rw [compile,compile,compile,ih]
      rfl
  rw [exchange]
  exact aux _

variable [Fintype I] [Fintype R] (work : I → Bits w)

theorem compiledT (src : Fin (keyBits p) → Fin w) (dst : Fin (rowBits p) ↪ Fin w)
    (c : Coins p q) (T : Table p) :
    (compile c (lookupT src dst)).run T = gate (PrivateCoins.eval c) T (run (lookupT src dst)) := by
  rw [lookupT,compile_append,compile_append,compiled_exchange,compileT,run_append,run_append]
  rfl

theorem compiledH (view : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R (p.secBytes*8))
    (src : Fin (bits p) → Fin w) (dst : Fin (p.secBytes*8) ↪ Fin w)
    (route : Route work view (privateAddr p) src dst) (c : Coins p q) (T : Table p)
    (t : State (Space p w)) (i : I) :
    (compile c (lookupH src dst)).run T t (embed work i) =
    gate (PrivateCoins.eval c) T (run (lookupH src dst)) t (embed work i) := by
  obtain ⟨⟨a,b,r⟩,rfl⟩ := view.symm.surjective i
  let u := (initial p 0).1.1
  let v := fun y => work (view.symm (a,y,r))
  have move := moveH dst v (route.fits a r) u (PrivateCoins.eval c) T
  have act : (compile c (exchange (hashRouter p) dst)).run T =
      gate (PrivateCoins.eval c) T (run (exchange (hashRouter p) dst)) := by rw [compiled_exchange];rfl
  let pt := (empty p,(u,blank p,fun _ : Fin (p.secBytes*8) => false),v b)
  have place : embed (p:=p) work (view.symm (a,b,r)) = pt := rfl
  rw [place,lookupH,compile_append,compile_append,act,run_append,run_append]
  unfold pt
  simp only [LinearIsometryEquiv.trans_apply,move]
  exact compileH_ok c T (gate (PrivateCoins.eval c) T (run (exchange (hashRouter p) dst)) t) src a u b _ (route.address a (fun _ => false) r)

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge
