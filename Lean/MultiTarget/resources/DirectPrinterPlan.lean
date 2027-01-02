import DirectPrinterAssembly

/-! Uniform emission of a listing whose probes may have different
gate lists and signals. Each independent pass can call the same nested
loops and refer to the enclosing probe index. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct.Indexed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Indexed
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w f : ℕ → ℕ} {d : ℕ}
open Assembler (literal ins instruction)

structure Plan (p : Profile) (w f : ℕ → ℕ) where
  boot : ∀ n, List Bool → List (Op p (w n+1))
  probes : ∀ n, List Bool → Fin (f n) → Segment p (w n+1)
  tail : ∀ n, List Bool → List (Op p (w n+1))
  signal : ∀ n, Fin (w n+1)

namespace Plan

variable (P : Plan p w f)

def listing (n : ℕ) (bs : List Bool) : Assembler.Listing p (w n) where
  boot := P.boot n bs
  probes := List.ofFn (P.probes n bs)
  tail := P.tail n bs
  signal := P.signal n

structure Cell {d : ℕ} (s : ∀ n, List Bool → Ctx d n → Segment p (w n+1)) where
  pre : Program (fun n bs (c : Ctx d n) => (s n bs c).pre)
  test : Program (fun n bs (c : Ctx d n) => (s n bs c).test)
  post : Program (fun n bs (c : Ctx d n) => (s n bs c).post)
  index : ∀ n, Ctx d n → Fin (w n+1)
  count : Count (fun n c => (index n c).val)
  eq : ∀ n bs c, (s n bs c).signal = index n c

def Cell.write {s : ∀ n, List Bool → Ctx d n → Segment p (w n+1)} (a : Cell s) :
    Writer (fun n bs c => Assembler.segment (s n bs c)) := by
  let i : Position w d := ⟨a.index,a.count⟩
  let y₁ := (Writer.fixed [literal (p:=p) .reset,literal .pre]).append a.pre
  let y₂ := (y₁.append (Writer.fixed [literal .test])).append a.test
  let y₃ := (y₂.append (Writer.fixed [literal .post])).append a.post
  apply ((y₃.append (i.move .zero .zero p)).append (Writer.fixed [literal .close])).congr
  intro n bs c
  rw [Assembler.segment,a.eq]
  rfl

structure Printable where
  loop : Iterator f
  boot : Gen (fun n bs => ins (P.boot n bs))
  cell : ∀ {d} (j : Index f d), Count (values j) →
    Cell (fun n bs c => P.probes n bs (j n c))
  tail : Gen (fun n bs => ins (P.tail n bs))
  signal : Count (d:=0) (fun n _ => (P.signal n).val)

namespace Printable

variable {P} (a : Printable P)

def probes :
    Gen (fun n bs => Assembler.segments (P.listing n bs).probes) := by
  let l := a.loop.loop (x:=fun n bs (_ : Ctx 0 n) j => Assembler.segment (P.probes n bs j))
    (fun _ j h => (a.cell j h).write)
  apply (l.close.append (Gen.fixed [literal (p:=p) .reset,literal .tail])).congr
  intro n bs
  rw [Assembler.segments,listing]
  simp only [List.flatMap_def,List.map_ofFn,Function.comp_def]

def generate : Gen (fun n bs => Assembler.emit (P.listing n bs)) :=
  let i : Position w 0 := ⟨fun n _ => P.signal n,a.signal⟩
  let m := ((Gen.fixed [literal (p:=p) .boot]).append a.boot).append a.probes
  (m.append a.tail).append (i.move .zero .zero p).close

end Printable
end Plan
end
end Frodo.Security.SeedOnly.UniformGate.Direct.Indexed
