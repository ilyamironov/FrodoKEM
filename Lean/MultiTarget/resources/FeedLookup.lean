import RouteLift
import RoutePrintPin
import MonitorOracle

/-! Flat printing of a shared expansion query on the padded register.
Installation translates the source and reply pins by the same offset.
All public, private and reply ports retain their original numbering. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 320000
set_option pp.maxSteps 250
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open AddressWire
open UniformCircuit.Routine.Streaming
variable {p : Profile}

section
variable {n w : ℕ} (f : Fin n ↪ Fin w)

theorem install_lookupT (src : Fin (keyBits p) → Fin n) (dst : Fin (rowBits p) ↪ Fin n) :
    Install.code f (Bridge.lookupT (p:=p) src dst) =
      Bridge.lookupT (p:=p) (f ∘ src) (dst.trans f) := by
  have swap : Install.code f (Bridge.exchange (StructPort.sharedRouter p) dst) =
      Bridge.exchange (StructPort.sharedRouter p) (dst.trans f) := by
    simp only [Install.code,Bridge.exchange,Bridge.sweep,List.map_flatMap]
    rfl
  have pins : Install.code f (routeT (p:=p) src) = routeT (p:=p) (f ∘ src) := by
    simp only [Install.code,routeT,transfers,List.map_map]
    rfl
  simp only [Bridge.lookupT,invokeT,Install.append,pins,swap]
  rfl

end

variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
    (d : ℕ)
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "In" => packetInput p users caps true
local notation "shifted" => fun j => Route.shift (dataBits p (users j)) (pool p (users j))
  (placeWidth a sz j)
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange

theorem lift_lookupT (j : ℕ) :
    Route.lift a sz j (OracleKernel.scan a sz j).code =
    Bridge.lookupT (p:=p) (shifted j ∘ OracleKernel.scanSrc a sz j)
      ((OracleKernel.scanDst a sz j).trans (shifted j)) :=
  install_lookupT (p:=p) (shifted j) (OracleKernel.scanSrc a sz j) (OracleKernel.scanDst a sz j)

def lookupPrint : UniformCircuit.Routine.Streaming.Script In d (fun j _ _ =>
    AddressWire.Binary.encode (Route.lift a sz j (OracleKernel.scan a sz j).code)) :=
  let src := fun j => shifted j ∘ OracleKernel.scanSrc a sz j
  let dst := fun j => (OracleKernel.scanDst a sz j).trans (shifted j)
  (AddressWire.Print.lookupT (p:=p) (W:=Route.width a sz) (input:=In) (d:=d)
    (fun j _ _ => src j)
    (fun k => (offsetCount a sz (d:=d)).add (OracleKernel.pin a sz d OracleKernel.publicStart k.val
      (f:=fun i => (OracleKernel.scanSrc a sz i k).val)
      (fun i => OracleKernel.scan_src a sz i k)))
    (fun j _ _ => dst j)
    (fun k => (offsetCount a sz (d:=d)).add (OracleKernel.pin a sz d
      (OracleKernel.publicStart + OracleKernel.publicKey) k.val
      (f:=fun i => (OracleKernel.scanDst a sz i k).val)
      (fun i => OracleKernel.scan_dst a sz i k)))).congr
      (fun j _ _ _ => congrArg AddressWire.Binary.encode (lift_lookupT a sz j).symm)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
