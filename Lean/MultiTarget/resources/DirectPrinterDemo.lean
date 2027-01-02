import DirectPrinterLayout
import DirectPrinterSchedule

/-! A single finite printer for a varying-width sequence of
measurement-controlled operations. No matrix lookup or finite table of
packet outputs is used. -/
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

open UniformCircuit.Routine.Indexed Direct.Indexed
variable (p : Profile) (s : List Kind) {u c : ℕ → ℕ} (sz : Sizes u c)

def iterations : Iterator (fun n => g s n+g s n) :=
  let one := Iterator.const 1
  let inc := Iterator.size.add one
  let t := (((inc.add inc).add ((Iterator.size.mul (.const (s.length+3+1))).add one)).add one).add one
  t.add t

def stages : Plan p (last p s) (fun n => g s n+g s n) where
  boot n _ := (List.ofFn (part p s n)).flatten
  probes n _ _ := ⟨[],[],[],Fin.last (last p s n)⟩
  tail _ _ := []
  signal := i p s

def target {d : ℕ} : Direct.Indexed.Position (last p s) d :=
  ⟨fun n _ => i p s n, Count.const (Source.Translate.spill p)⟩

def recordWire {d : ℕ} (j : Index (fun n => n) d) (h : Count (values j)) :
    Direct.Indexed.Position (last p s) d :=
  ⟨fun n c => r p s n (j n c),
    ((Count.const (Source.Translate.spill p)).add
      (Iterator.size.count.add (.const 1))).add h⟩

def Kind.indexed {d : ℕ} (j : Direct.Indexed.Position (last p s) d) :
    Kind → Direct.Indexed.Gate p (last p s) d
  | .x => .x j
  | .had => .had j
  | .t => .t j
  | .tdg => .tdg j
  | .expand => .shared

def first {d : ℕ} : Direct.Indexed.Program (w:=last p s) (d:=d)
    (fun n _ _ => s.map (Kind.target p (i p s n))) := by
  let x := target p s (d:=d)
  apply (Direct.Indexed.Gate.sequence (s.map (Kind.indexed p s x))).congr
  intro n bs c
  rw [List.map_map]
  have eq : Direct.Indexed.Gate.op n c ∘ Kind.indexed p s x = Kind.target p (i p s n) := by
    funext a; cases a <;> rfl
  rw [eq]

def iteration {d : ℕ} (j : Index (fun n => n) d) (h : Count (values j)) :
    Direct.Indexed.Program (w:=last p s) (d:=d) (fun n _ c => part p s n (j n c)) :=
  let x := target p s (d:=d)
  let y := recordWire p s j h
  by
    unfold part
    simp only [List.append_assoc]
    exact Direct.Indexed.Program.append (first p s (d:=d)) (Direct.Indexed.Program.sequence (p:=p)
      [.cx x y,
      .tdg x,.tdg x,.had x,.t x,.had x,.t x,.t x,.cx y x,
      .tdg x,.tdg x,.had x,.tdg x,.had x,.t x,.t x])

def initialGates :
    Gen (fun n bs => Assembler.ins ((stages p s).boot n bs)) :=
  Direct.Indexed.Program.close
    (Direct.Indexed.Program.tabulate Iterator.size
      (x:=fun n _ (_ : Ctx 0 n) j => part p s n j)
      (fun _ j h => iteration p s j h))

def sized {d : ℕ} : Count (d:=d) (fun n _ => last p s n) where
  write {_} _ {_} t :=
    Writer.lift (((widths p s).build (Gen.fixed [t])).congr (y:=fun n _ => List.replicate (last p s n) t)
      (fun _ _ => copies_single _ _))

def plan : (stages p s).Printable where
  loop := iterations s
  boot := initialGates p s
  cell {_} _ _ :=
    ⟨Writer.fixed [],Writer.fixed [],Writer.fixed [],fun n _ => Fin.last (last p s n),sized p s,
      fun _ _ _ => rfl⟩
  tail := Gen.fixed []
  signal := (target p s).count

def schedule : MatrixOracle.Schedule p u c (last p s) :=
  (plan p s).schedule sz (widths p s).unary false

theorem listing_eq (n : ℕ) (bs : List Bool) :
    (stages p s).listing n bs = listing p s n := by
  unfold stages Plan.listing listing
  simp only [List.ofFn_const]

theorem emitted (n : ℕ) (z : MatrixOracle.Packet p (u n) (c n)) :
    (schedule p s sz).words n z = Assembler.emit (listing p s n) :=
  congrArg Assembler.emit (listing_eq p s n (MatrixOracle.serial false z))

theorem generated (n : ℕ) (z : MatrixOracle.Packet p (u n) (c n)) :
    let b := schedule p s sz
    b.uniform.machine.emits n (MatrixOracle.serial false z)
      (unaryValue b.boundGen n) (Assembler.emit (listing p s n)) := by
  dsimp only
  rw [← emitted p s sz n z,unaryValue_eq]
  exact (schedule p s sz).uniform.generates n z

theorem parsed (n : ℕ) (z : MatrixOracle.Packet p (u n) (c n)) :
    let b := schedule p s sz
    parse (last p s n)
      (b.uniform.machine.run n (MatrixOracle.serial false z) (unaryValue b.boundGen n)).output =
      Assembler.script (listing p s n) := by
  dsimp only
  rw [(generated p s sz n z).2,Assembler.parse_emit]
end
end Frodo.Security.SeedOnly.UniformGate.Direct.Series

namespace Frodo.Security.SeedOnly.UniformGate.Direct.UniformDemo
open Frodo.KEM (Profile)
noncomputable section
variable (p : Profile) {u c : ℕ → ℕ} (sz : Sizes u c)
abbrev schedule := Series.schedule p [.had] sz

theorem emitted (n : ℕ) (z : MatrixOracle.Packet p (u n) (c n)) :
    (schedule p sz).words n z = Assembler.emit (listing p n) :=
  Series.emitted p [.had] sz n z
end
end Frodo.Security.SeedOnly.UniformGate.Direct.UniformDemo
