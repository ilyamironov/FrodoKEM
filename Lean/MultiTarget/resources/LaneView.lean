import LaneProgram
import LaneLast

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9500
set_option maxHeartbeats 1150000
set_option pp.maxSteps 460
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout Physical Physical.Suffix
open AddressWire.Install (Moves)
open StructPort.Measured (coding)
open Source.Translate (spill)
open Figure5LimitedEncoding (bits)
variable {p : Profile} {n m w d : ℕ}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "cx" => BitRecord.Select.direct p
local notation "s₀" => spill p
local notation "A" => addressWidth p
local notation "K" => StructPort.Route.extra (spill p)
local notation "ix₀" => StructPort.Route.ix (m+2) A s₀ K
local notation "SR" => StructPort.Route.wiresUsed m A s₀

open StructPort (Measured.stage Measured.retain)
open BitSparse.Read (plug plug_visible)
local notation "I" => Label p w d
local notation "V" => Control.visible (Base p w) (Entry p w) d
local notation "frame₀" => fun x : I => Prod.fst (Source.view p w (Prod.fst (Prod.snd (V x))))

/-- The source frame is in binary on the common register. -/
def frameAt (x : I) := frame₀ x

def exposed (m : ℕ) (x : I) : Register p (SpaceBank p m) :=
  let y := (V x).2.1
  StructPort.Route.live m (fun _ => y.1 0) cx (coding p) (StructPort.Measured.stage y)
    (QuantumSparseStorage.encode (V x).2.2)

variable (L : Layout p m n) (e : Bool) (r : Label p w d → Register p n)

def staged (x : I) : Register p n :=
  UniformGate.Placement.put L.face (r x).2 (Panel.output e (frameAt x))

structure Ready : Prop where
  header : ∀ x, (r x).1 = (initial p 0).1
  panel : ∀ x i, (r x).2 (L.face i) = (Panel.input e (frameAt x)).2 i
  cell : ∀ x i, (r x).2 (L.pin (.cell i)) = rowBank cx m (V x).2.2 i
  space : ∀ x i, (r x).2 (L.pin (.aux i)) = false
  tmp : ∀ x, (r x).2 (L.pin .tmp) = false
  same : ∀ x y : I, records (emptyEntry p w) d x = records (emptyEntry p w) d y →
    (V x).1 = (V y).1 → (V x).2.1.2.2.2 = (V y).2.1.2.2.2 →
    ∀ k, (∀ i, L.face i ≠ k) → (∀ i, L.pin (.cell i) ≠ k) → (r x).2 k = (r y).2 k

variable {L : Layout p m n} {e : Bool} {r : Label p w d → Register p n}

theorem Ready.original (ok : Ready L e r) (x : I) :
    UniformGate.Placement.put L.face (r x).2 (Panel.input e (frameAt x)) = r x :=
  UniformGate.Placement.put_eq _ _ _ _ (ok.header x).symm (fun i => (ok.panel x i).symm)
    (fun _ _ => rfl)

theorem face_read (x : I) (i : Fin (Panel.width p)) :
    (staged L e r x).2 (L.face i) = (Panel.output e (frameAt x)).2 i :=
  UniformGate.Placement.read ..

theorem staged_else (x : I) (j : Fin n) (outside : ∀ i, L.face i ≠ j) :
    (staged L e r x).2 j = (r x).2 j := UniformGate.Placement.outside _ _ _ _ outside

theorem Layout.out_cell (i : TableWire p A m) (k : Fin (Panel.width p)) :
    L.face k ≠ L.pin (.cell i) := by intro h; cases L.pin.injective h
theorem Layout.out_aux (i : Extra p m) (k : Fin (Panel.width p)) :
    L.face k ≠ L.pin (.aux i) := by intro h; cases L.pin.injective h
theorem Layout.out_tmp (k : Fin (Panel.width p)) :
    L.face k ≠ L.pin .tmp := by intro h; cases L.pin.injective h

theorem output_group (x : I) (k : Fin (A+K)) :
    (Panel.output e (frameAt x)).2 (group p k) =
      let z := StructPort.Measured.stage (V x).2.1
      concat (NormalForm.BitCircuit.wires ((cx).encode z.1),
        StructPort.Route.pad z.2.2.2.1 z.2.2.2.2) k := by
  simp only [Panel.output,group,sigAt,BitSparse.Packed.pad,HeaderGate.pack,HeaderGate.packed,
    HeaderGate.address,HeaderGate.lo,Panel.stage,high]
  rfl

theorem output_enable (x : I) :
    (Panel.output e (frameAt x)).2 (sigAt p 0) = e := by
  change (Panel.output e _).2 (sigAt p (Fin.castAdd (Panel.sig p) (0 : Fin 1))) = _
  simp only [Panel.output,sigAt,BitSparse.Packed.pad,HeaderGate.pack,HeaderGate.packed,
    HeaderGate.address,HeaderGate.lo,Panel.stage,high,low]

theorem output_else (x y : I) (same : (V x).2.1.1 0 = (V y).2.1.1 0)
    (k : Fin (Panel.width p)) (out : ∀ i, group p i ≠ k) :
    (Panel.output e (frameAt x)).2 k = (Panel.output e (frameAt y)).2 k := by
  revert out
  refine Fin.addCases ?_ ?_ k
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro t _
        simp only [Panel.output,BitSparse.Packed.pad,HeaderGate.pack,HeaderGate.packed,HeaderGate.lo,
          Panel.stage,low]
      intro t
      refine Fin.addCases ?_ ?_ t
      · intro t _
        simp only [Panel.output,BitSparse.Packed.pad,HeaderGate.pack,HeaderGate.packed,HeaderGate.lo,
          Panel.stage,high,low]
      intro t
      refine Fin.addCases ?_ ?_ t
      · intro t _
        simp only [Panel.output,BitSparse.Packed.pad,HeaderGate.pack,HeaderGate.packed,HeaderGate.lo,
          Panel.stage,high,low]
        exact congrArg (fun a => privateAddr p a t) same
      · intro t no
        exact (no t rfl).elim
    · intro t _
      simp only [Panel.output,BitSparse.Packed.pad,HeaderGate.pack,HeaderGate.packed,HeaderGate.lo,HeaderGate.hi]
  · intro t _
    simp only [Panel.output,BitSparse.Packed.pad,HeaderGate.pack,HeaderGate.packed,HeaderGate.hi]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
