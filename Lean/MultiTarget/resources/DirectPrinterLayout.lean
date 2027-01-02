import DirectPrinterSource
import PhysLayoutCost
import StructControlWire
import QAssembler

/-! The physical listing with a fresh wire for each measurement. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct.Series
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open SparseDB QuantumSparseStorage.SlotGates

def Kind.target (p : Profile) {v : ℕ} (i : Fin v) : Kind → Op p v
  | .x => .localGate (.x i)
  | .had => .localGate (.had i)
  | .t => .localGate (.t i)
  | .tdg => .localGate (.tdg i)
  | .expand => .shared

variable (p : Profile) (s : List Kind) (n : ℕ)

abbrev extra := 1 + Physical.allocated p n (addressWidth p) (2*(g s n+g s n)) n 0
abbrev last := Source.Translate.width p n + (n + extra p s n)

def i : Fin (last p s n+1) :=
  Fin.castAdd (n+extra p s n+1) (Fin.natAdd (Source.Translate.spill p) (0 : Fin (n+1)))

def r (j : Fin n) : Fin (last p s n+1) :=
  Fin.natAdd (Source.Translate.width p n) (Fin.castAdd (extra p s n+1) j)

def part (j : Fin n) : List (Op p (last p s n+1)) :=
  s.map (Kind.target p (i p s n)) ++ [.localGate (.cx (i p s n) (r p s n j))] ++
    (Structural.Control.controlledH (r p s n j) (i p s n)).map Op.localGate

def listing : Assembler.Listing p (last p s n) where
  boot := (List.ofFn (part p s n)).flatten
  probes := List.replicate (g s n+g s n) ⟨[],[],[],Fin.last (last p s n)⟩
  tail := []
  signal := i p s n

def widths : Repeater (last p s) :=
  let one := Repeater.const 1
  let port := (Repeater.const (Source.Translate.spill p)).add (Repeater.size.add one)
  let tag := one.add ((one.add (((Repeater.const (Source.frameWidth p)).add
    (Repeater.size.add one)).add (Repeater.const (1+addressWidth p)))).add (Repeater.const (8*p.secBytes)))
  let slots := (Repeater.const 2).mul ((clock s).add (clock s))
  let tab := (slots.add (.const 2)).mul (.const (1+(addressWidth p+(1+8*p.seedSEBytes))))
  let bank := port.add ((one.add ((Repeater.const (8*p.secBytes)).add
    (tab.add ((Repeater.size.mul tag).add (.const 0))))).add one)
  port.add (Repeater.size.add (one.add bank))
end
end Frodo.Security.SeedOnly.UniformGate.Direct.Series

namespace Frodo.Security.SeedOnly.UniformGate.Direct.UniformDemo
open Frodo.KEM (Profile)
noncomputable section
variable (p : Profile)
abbrev extra := Series.extra p [.had]
abbrev last := Series.last p [.had]
abbrev i := Series.i p [.had]
abbrev r := Series.r p [.had]
abbrev part := Series.part p [.had]
abbrev listing := Series.listing p [.had]
abbrev widths := Series.widths p [.had]
end
end Frodo.Security.SeedOnly.UniformGate.Direct.UniformDemo
