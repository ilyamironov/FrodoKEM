import LaneProgram
import LaneClip
import LaneNumber

/-! One binary instruction printer for the guarded lane block. A public
    bounded counter selects the sparse circuit. The frame preparation,
    reverse preparation and final call are shared by all capacities. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open PublicGen (Expr)
open private Mark.Route.Flat.number from FlatControl
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9300
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
variable {p : Profile} {users widths caps : ℕ → ℕ} {m d : ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]

local notation "In" => packetInput p users caps true
local notation "M" => fun i => count p (a.uniform.time i)
local notation "D" => fun i => placeWidth a sz i+1
local notation "G" => fun m => Bank.code p m (addressWidth p) (Source.Translate.spill p)
attribute [local irreducible] placeWidth Panel.prepare Panel.finish Bank.code limit

def faceNumber (j : ℕ) (i : Fin (Panel.width p)) :=
  position (m:=0) a sz j (.face i)

def middleNumber (k j : ℕ) (i : Fin (SpaceBank p k+2)) :=
  position a sz j (contact p k i)

def faceScript (ops : List (Op p (Panel.width p))) :
    Script In d (fun j _ _ => Fixed.encode (faceNumber a sz j) ops) :=
  Fixed.script (fun j _ _ => faceNumber a sz j)
    (fun i => positionScript (m:=0) a sz (.face i)) ops

def middleScript : Script In d
    (fun j _ _ => Fixed.encode (middleNumber a sz (M j) j) (G (M j))) :=
  let c := Mark.Route.Flat.number a sz (d:=d) (2*(Expr.q + Expr.q))
  Fixed.select (f:=fun k j _ _ => Fixed.encode (middleNumber a sz k j) (G k))
    (limit p) c (fun k => Fixed.script (fun j _ _ => middleNumber a sz k j)
      (fun i => positionScript a sz (contact p k i)) (G k))

variable (L : ∀ j, Layout p (count p (a.uniform.time j)) (placeWidth a sz j+1))
    (ok : ∀ j i, position a sz j i = ((L j).pin i).val)

def printFrom : Script In d (fun j _ _ => AddressWire.Binary.encode (L j).code) :=
  ((((faceScript a sz (Panel.prepare p)).append (middleScript a sz)).append
    (faceScript a sz (daggerBlock (Panel.prepare p)))).append
    (faceScript a sz (Panel.finish p))).congr (by
      intro j _ _ _
      have faceEq (ops : List (Op p (Panel.width p))) :
          Fixed.encode (faceNumber a sz j) ops =
          AddressWire.Binary.encode ((UniformGate.Placement.lift (L j).face ops).map AddressWire.Instr.legacy) :=
        Fixed.correct (faceNumber a sz j) ops (L j).face (fun i => ok j (.face i))
      have midEq : Fixed.encode (middleNumber a sz (M j) j) (G (M j)) =
          AddressWire.Binary.encode ((L j).middle.map AddressWire.Instr.legacy) :=
        Fixed.correct (middleNumber a sz (M j) j) (G (M j)) (L j).bank (fun i => ok j (contact p (M j) i))
      simp only [Layout.code,Layout.program,List.map_append,AddressWire.Binary.encode_append,
        faceEq,midEq]
      rfl)

def engineFrom : Machine.Engine a sz where
  code j _ := (L j).code
  print := printFrom a sz L ok

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
