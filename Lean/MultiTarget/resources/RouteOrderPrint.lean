import RouteSweep
import StreamOfFn
import ReaderWindow

/-! A uniform counter enumerates users. The inner sweep visits the
profile's fixed list of pin indices in exactly the semantic order. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Simulation UniformCircuit UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open Source.Adaptive.Readout (Rank)
open AddressWire.Binary (encode_append)
open Routed.Joint.Switch.Focus (index0 index0_val)
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {X : ℕ → Type} {input : ∀ j, X j → List Bool} {d : ℕ}
  {w U : ℕ → ℕ} [∀ j, NeZero (U j)]
  {xs : ∀ j, X j → List ℕ → Fin (U j) × Pin p → List (AddressWire.Instr p (w j+1))}
  (count : Counter input d (fun j _ _ => U j))
  (pr : ∀ b : Pin p, Script input (d+2) (fun j x r =>
    AddressWire.Binary.encode (xs j x (r.drop 2) (index0 (U j) (atReg 1 r), b))))

private def pinsPrint : (bs : List (Pin p)) → Script input (d+2) (fun j x r =>
    AddressWire.Binary.encode ((bs.map (Prod.mk (index0 (U j) (atReg 1 r)))).flatMap (xs j x (r.drop 2))))
  | [] => Script.fixed []
  | b :: bs => ((pr b).append (pinsPrint bs)).congr (by
      intro j x r _
      rw [List.map_cons,List.flatMap_cons,encode_append])

def orderPrint : Script input d (fun j x r => AddressWire.Binary.encode ((order p (U j)).flatMap (xs j x r))) :=
  let body := pinsPrint (xs:=xs) pr (Rank.ordered (Pin p))
  (Script.each count (g:=fun j x r k => AddressWire.Binary.encode
      (((Rank.ordered (Pin p)).map (Prod.mk (index0 (U j) k))).flatMap (xs j x r)))
    body (by intros; rfl)).congr (by
      intro j x r _
      simp only [index0_val,order,AddressWire.Binary.encode,List.flatMap_assoc]
      rw [List.flatMap_def,List.finRange,List.map_ofFn]
      rfl)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
