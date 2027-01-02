import StreamOfFn
import RoutePrintFamily

/-! Uniform assembly of fully indexed pass bodies. Each pass can inspect
the packet, source, probe and tick. Both loop counts are compiled from
the source's own unary clock, without changing that clock. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}
open Assembler (ins literal)
open MatrixOracle (Packet serial)
open Streaming (atReg Counter)

abbrev ScriptAt (p : Profile) (u c : ℕ → ℕ) :=
  Streaming.Script (fun n => @serial p (u n) (c n) true) (α:=Token p)

structure IndexedBlocks (b : Blocks p u c w) where
  start : ScriptAt p u c 0 (fun n z _ => ins (b n z).start)
  boot : ScriptAt p u c 2 (fun n z r => ins ((b n z).step .boot (atReg 1 r)))
  pre : ScriptAt p u c 4 (fun n z r => ins ((b n z).step (.pre (atReg 3 r)) (atReg 1 r)))
  test : ScriptAt p u c 2 (fun n z r => ins ((b n z).read (some (atReg 1 r))))
  post : ScriptAt p u c 4 (fun n z r => ins ((b n z).step (.post (atReg 3 r)) (atReg 1 r)))
  probeMove : ScriptAt p u c 2 (fun n z r =>
    Assembler.move (p:=p) ((b n z).out (some (atReg 1 r))) 0 0)
  tail : ScriptAt p u c 0 (fun n z _ => ins ((b n z).read none))
  finalMove : ScriptAt p u c 0 (fun n z _ => Assembler.move (p:=p) ((b n z).out none) 0 0)

namespace IndexedBlocks
variable (a : Source.Family p u v) {b : Blocks p u c w} (t : IndexedBlocks b)
open Streaming.Script (fixed forCounter iterations_ofFn)

theorem sweep_list {m : ℕ} (f : ℕ → Ops p m) (k : ℕ) :
    ins (sweep f k) = (List.ofFn (fun j : Fin k => ins (f j.val))).flatten := by
  induction k generalizing f with
  | zero => simp [sweep,ins]
  | succ k ih =>
    rw [sweep,List.ofFn_succ,List.flatten_cons]
    simp only [Fin.val_succ]
    rw [← ih (fun j => f (j+1))]
    exact List.flatMap_append

def runSweep {d : ℕ} {body : ∀ n, Packet p (u n) (c n) → List ℕ → List (Token p)}
    (f : ∀ n, Packet p (u n) (c n) → List ℕ → ℕ → Ops p (w n))
    (q : ScriptAt p u c (d+2) body)
    (eq : ∀ n z ctx i j, body n z (i::j::ctx) = ins (f n z ctx j)) :
    ScriptAt p u c d (fun n z ctx => ins (sweep (f n z ctx) (depth a n))) :=
  (forCounter (Counter.unary a.boundGen 4) q).congr (fun n z ctx _ => by
    rw [iterations_ofFn _ _ _ _ (fun j => ins (f n z ctx j)) (eq n z ctx),sweep_list]
    simp only [Nat.zero_add,depth])

def beginPass : ScriptAt p u c 0 (fun n z _ => ins (listing (b n z) (depth a n) (probes a n)).boot) :=
  let g := runSweep (p:=p) (w:=w) (c:=c) (d:=0) a (fun n z _ => (b n z).step .boot)
    t.boot (by intros;rfl)
  (t.start.append g).congr (by intros;unfold ins;rw [listing,List.flatMap_append])

def oneProbe : ScriptAt p u c 2 (fun n z r =>
    Assembler.segment (segment (b n z) (depth a n) (atReg 1 r))) :=
  let pre := runSweep (p:=p) (w:=w) (c:=c) (d:=2) a
    (fun n z r => (b n z).step (.pre (atReg 1 r))) t.pre (by intros;rfl)
  let post := runSweep (p:=p) (w:=w) (c:=c) (d:=2) a
    (fun n z r => (b n z).step (.post (atReg 1 r))) t.post (by intros;rfl)
  let g := (fixed [literal .reset,literal .pre]).append pre
  let g := (g.append (fixed [literal .test])).append t.test
  let g := (g.append (fixed [literal .post])).append post
  (g.append t.probeMove).append (fixed [literal .close])

def allProbes : ScriptAt p u c 0 (fun n z _ =>
    Assembler.segments (listing (b n z) (depth a n) (probes a n)).probes) :=
  let g := forCounter (d:=0) (Counter.unary a.boundGen 2) (t.oneProbe a)
  (g.append (fixed [literal .reset,literal .tail])).congr (fun n z ctx _ => by
    rw [iterations_ofFn _ _ _ _ (fun j => Assembler.segment (segment (b n z) (depth a n) j))
      (by intros;rfl)]
    simp only [Nat.zero_add,Assembler.segments,listing,List.flatMap_def,List.map_ofFn,
      Function.comp_def,probes,two_mul]
    rfl)

def generator : ScriptAt p u c 0 (fun n z _ => words a b n z) :=
  let g := (fixed [literal .boot]).append (t.beginPass a)
  let g := (g.append (t.allProbes a)).append t.tail
  g.append t.finalMove

def printer (width : Streaming.Box.Unary w) : Printer a b :=
  Printer.ofUniform a b width (t.generator a).uniform

theorem built (width : Streaming.Box.Unary w)
    (n : ℕ) (A : MatrixOracle.Oracle p) (z : Wire.PublicData p (u n) (c n)) :
    let g := t.printer a width
    let pkt := (z,MatrixOracle.registered A z.keys)
    let L := listing (b n pkt) (depth a n) (probes a n)
    g.print.machine.emits n (serial true pkt) (g.print.time n) (Assembler.emit L) ∧
    (schedule a b g).build n A z = Assembler.script L := by
  dsimp only
  refine ⟨(t.printer a width).print.generates n _,?_⟩
  rw [MatrixOracle.Schedule.build_eq]
  exact Assembler.parse_emit _

end IndexedBlocks
end
end Frodo.Security.SeedOnly.UniformGate.Routed
