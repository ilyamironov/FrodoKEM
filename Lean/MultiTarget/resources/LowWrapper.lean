import LowEnable
import PresentPrintZero
import RouteNumbers
import LowNoHash
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange

open UniformCircuit.Routine.Streaming
open AddressWire.Binary (encode encode_append)
local notation "In" => packetInput p users caps true

def rowGate (j : ℕ) (b : Fin 20) : AddressWire.Instr p (placeWidth a sz j+1) :=
  .legacy (.localGate (.cx (Route.wire a sz j 0 (.op b)) (enable a sz j)))

def tagScript {d : ℕ} (b : Fin 20) :
    Script In d (fun j _ _ => AddressWire.Binary.encode [rowGate a sz j b]) :=
  Route.Present.cxPrint (p:=p) (w:=placeWidth a sz)
    (u:=fun j _ _ => Route.wire a sz j 0 (.op b))
    (v:=fun j _ _ => enable a sz j)
    (Route.opNumber a sz b) (Counter.const (portWidth p+0))

def guardScript {d : ℕ} : (bs : List (Fin 20)) →
    Script In d (fun j _ _ => AddressWire.Binary.encode (bs.map (rowGate a sz j)))
  | [] => Script.fixed []
  | b :: bs => ((tagScript a sz b).append (guardScript bs)).congr (by
      intro j z r _
      simp only [AddressWire.Binary.encode,List.map_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil])

def enableEngine (r : Kind) : Engine a sz where
  code j _ := guard a sz j r
  print := guardScript a sz (tags r)

def wrap (r : Kind) (e : Engine a sz) : Engine a sz :=
  let head := enableEngine a sz r
  Route.Completion.assemble a sz (Route.Completion.assemble a sz head e) head

def guarded (piece : Kind → Engine a sz) : Engine a sz :=
  assemble a sz (fun r => wrap a sz r (piece r))

variable (piece : Kind → Engine a sz) (j : ℕ) (z : Packet p (users j) (caps j))

theorem wrap_code (r : Kind) (e : Engine a sz) :
    (wrap a sz r e).code j z = guard a sz j r ++ e.code j z ++ guard a sz j r := rfl

theorem wrap_charge (r : Kind) (e : Engine a sz) (fee : ℕ) :
    AddressWire.charge fee ((wrap a sz r e).code j z) =
      AddressWire.charge fee (e.code j z) + 2*(tags r).length := by
  rw [wrap_code,AddressWire.charge_append,AddressWire.charge_append,
    Route.elementary_charge _ (guard_elementary a sz j r),guard_length]
  omega

theorem guarded_charge (fee : ℕ) :
    AddressWire.charge fee ((guarded a sz piece).code j z) =
      AddressWire.charge fee ((assemble a sz piece).code j z) + 30 := by
  have add (rs : List Kind) :
      (rs.map fun r => AddressWire.charge fee ((wrap a sz r (piece r)).code j z)).sum =
        (rs.map fun r => AddressWire.charge fee ((piece r).code j z)).sum +
          (rs.map fun r => 2*(tags r).length).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih,wrap_charge]
      omega
  rw [guarded,exact_charge,exact_charge,add,← Nat.add_assoc]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
