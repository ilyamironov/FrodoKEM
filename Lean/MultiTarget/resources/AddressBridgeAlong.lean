import AddressBridgeCopy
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
set_option maxHeartbeats 900000
attribute [local irreducible] exchange
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w m q : ℕ} {A I R D : Type}

variable [Fintype I] [Fintype R] (work : I → Bits w)

theorem alongT (view : I ≃ QROM.Basis (Shared.Address p) R (rowBits p))
    (src : Fin (keyBits p) → Fin w) (dst : Fin (rowBits p) ↪ Fin w)
    (route : Route work view (publicAddr p) src dst) (h : Tape p) (T : Table p) :
    Along (embed work)
      (gate h T (.block (.lookup view (publicCode p))))
      (gate h T (run (lookupT (p:=p) src dst))) := by
  intro s t eq i
  obtain ⟨⟨a,b,r⟩,rfl⟩ := view.symm.surjective i
  let d := ((initial p 0).1.1.1,(initial p 0).1.2)
  let v := fun y => work (view.symm (a,y,r))
  have move := moveT dst v (route.fits a r) d.1 d.2 h T
  change gate h T (run (lookupT (p:=p) src dst)) t (empty p,((d.1,fun _ => false),d.2),v b) =
    Shared.query view (publicCode p) T s (view.symm (a,b,r))
  rw [lookupT,run_append,run_append,LinearIsometryEquiv.trans_apply,move,
    LinearIsometryEquiv.trans_apply,invokeT_clean h T _ src a _ _ _ _ (route.address a (fun _ => false) r),
    move,Shared.query_apply]
  exact eq _

theorem alongH (view : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R (p.secBytes*8))
    (src : Fin (bits p) → Fin w) (dst : Fin (p.secBytes*8) ↪ Fin w)
    (route : Route work view (privateAddr p) src dst) (h : Tape p) (T : Table p) :
    Along (embed work)
      (gate h T (.lookup view (privateCode p)))
      (gate h T (run (lookupH (p:=p) src dst))) := by
  intro s t eq i
  obtain ⟨⟨a,b,r⟩,rfl⟩ := view.symm.surjective i
  let u := (initial p 0).1.1
  let v := fun y => work (view.symm (a,y,r))
  have move := moveH dst v (route.fits a r) u h T
  change gate h T (run (lookupH (p:=p) src dst)) t (empty p,(u,blank p,fun _ => false),v b) =
    xorGate view (privateCode p) h s (view.symm (a,b,r))
  rw [lookupH,run_append,run_append,LinearIsometryEquiv.trans_apply,move,
    LinearIsometryEquiv.trans_apply,invokeH_clean h T _ src a _ _ _ (route.address a (fun _ => false) r),
    move,Program.xor_apply]
  exact eq _

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge
