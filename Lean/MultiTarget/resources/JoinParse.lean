import JoinNormalize
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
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


/-- Raw query tags in execution order in the suffix. -/
def tags : List Bool := List.replicate 4 false ++ List.replicate 20 true

theorem tags_length : tags.length = 24 := by simp [tags]

/-- A zero marks an externally supplied unitary. A one is followed by
    the raw-bus query selector. The last zero closes the schedule. -/
def frameBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => false :: true :: b :: frameBits bs

def header := frameBits tags

theorem header_length : header.length = 73 := by
  have len (bs : List Bool) : (frameBits bs).length = 3*bs.length + 1 := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [frameBits,List.length_cons,ih]
      omega
  rw [header,len,tags_length]

/-- The unitaries themselves do not appear in this erasure. -/
def erase {K : Type} [Fintype K] (xs : List (Item K)) : List Bool :=
  xs.flatMap (fun u => match u with | .fixed _ => [false] | .ask b => [true,b])

theorem erase_weave {K : Type} [Fintype K] (slots : List (Unitary K)) (bs : List Bool) :
    erase (Item.weave slots bs) = frameBits bs := by
  induction bs generalizing slots with
  | nil => rfl
  | cons b bs ih =>
    change false :: true :: b :: erase (Item.weave slots.tail bs) = _
    rw [ih,frameBits]

def readFrame : ℕ → List Bool → Option (List Bool × List Bool)
  | 0, false :: rest => some ([],rest)
  | k+1, false :: true :: b :: rest =>
    (readFrame k rest).map (fun x => (b :: x.1,x.2))
  | _, _ => none

theorem read_frame (bs tail : List Bool) :
    readFrame bs.length (frameBits bs ++ tail) = some (bs,tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [frameBits,List.length_cons,List.cons_append,readFrame,ih,Option.map_some]

variable {p : Profile} {w : ℕ}
local notation "ops" => List (AddressWire.Instr p (w+1))
local notation "reg" => AddressWire.Space p (w+1)

/-- The header is first on the tape. The parser returns the selection
    circuit first, then the suffix, in execution order. -/
def parse (p : Profile) (w : ℕ) (slots : List (Unitary (AddressWire.Space p (w+1))))
    (raw : List Bool) :
    Option (List (AddressWire.Instr p (w+1)) × List (Item (AddressWire.Space p (w+1)))) := do
  guard (slots.length = 25)
  let (bs,tail) ← readFrame tags.length raw
  guard (bs = tags)
  let flat ← AddressWire.Binary.parse p w tail
  return (flat,Item.weave slots bs)

theorem parse_emit (slots : List (Unitary reg)) (len : slots.length = 25) (flat : ops) :
    parse p w slots (header ++ AddressWire.Binary.encode flat) =
      some (flat,Item.weave slots tags) := by
  simp [parse,header,len,read_frame]

theorem parse_normalize (xs : List (Item reg)) (shape : Item.calls xs = tags) (flat : ops) :
    parse p w (Item.normalize xs) (header ++ AddressWire.Binary.encode flat) =
      some (flat,Item.weave (Item.normalize xs) tags) ∧
    (∀ q, Item.eval q (Item.weave (Item.normalize xs) tags) = Item.eval q xs) := by
  constructor
  · exact parse_emit _ (by rw [Item.normalize_length,shape,tags_length]) flat
  · intro q
    rw [← shape,Item.eval_weave]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
