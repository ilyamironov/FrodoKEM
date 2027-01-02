import RoutePrintBatch
import StructFamily

/-! A printer for repeated sweeps. The initialization, boot, pre, post,
test and tail batches may be different and packet dependent. The same
batch is replayed on every tick of its pass. Neither the number of ticks
nor the wire count is required to be constant. -/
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
variable {p : Profile} {u c w f : ℕ → ℕ}
open Assembler (instruction ins literal)
open Routine.Gen (copies)

open MatrixOracle (Packet serial)
variable {v : ℕ → ℕ} (a : Source.Family p u v)

/-- Any one uniform producer suffices once the width has a producer.
In particular there is no additional computability obligation for the
producer's time certificate. -/
def Printer.ofUniform (b : Blocks p u c w)
    (width : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (w n) true))
    (g : Uniform (fun _ => serial true) (words a b)) : Printer a b :=
  ⟨g.withClock.1,width,g.withClock.2⟩

def Printer.ofGen (b : Blocks p u c w) (sz : Sizes u c)
    (width : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (w n) true))
    {y : Stream (Token p)} (g : Gen y)
    (h : ∀ n z, y n (serial true z) = words a b n z) : Printer a b :=
  let m := g.uniform (fun n => @serial p (u n) (c n) true)
    (fun n => inputSize p (u n) (c n) + u n * (p.n*(p.n*p.d)))
    ((inputSize_poly p sz.polynomial.1 sz.polynomial.2).add (sz.polynomial.1.mul (Poly.const _)))
    (fun _ z => MatrixOracle.serial_exact true z)
  Printer.ofUniform a b width ⟨m.machine,m.time,m.polynomial,fun n z => by
    rw [← h]; exact m.generates n z⟩

structure Template (p : Profile) (w : ℕ → ℕ) where
  start : Batch p w
  boot : Batch p w
  pre : Batch p w
  test : Batch p w
  post : Batch p w
  tail : Batch p w
  probeBit : Position w
  finalBit : Position w

namespace Template
variable (t : Template p w)

def pieces (n : ℕ) (bs : List Bool) : Pieces p (w n) where
  start := t.start.ops n bs
  step pass _ := match pass with
    | .off => []
    | .boot => t.boot.ops n bs
    | .pre _ => t.pre.ops n bs
    | .post _ => t.post.ops n bs
  read b := if b.isSome then t.test.ops n bs else t.tail.ops n bs
  out b := if b.isSome then t.probeBit.wire n else t.finalBit.wire n

def blocks (u c : ℕ → ℕ) : Blocks p u c w :=
  fun n z => t.pieces n (serial true z)

theorem sweep_copies {r : ℕ} (k : ℕ) (l : Ops p r) :
    sweep (fun _ => l) k = copies k l := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sweep,ih]
    simp [copies,List.replicate_succ]

def sweepGen (v : Repeater f) (b : Batch p w) :
    Gen (fun n bs => ins (sweep (fun _ => b.ops n bs) (f n))) :=
  (b.times v).generate.congr fun _ _ => by rw [sweep_copies]; rfl

def segmentGen (v : Repeater f) :
    Gen (fun n bs => Assembler.segment (segment (t.pieces n bs) (f n) 0)) :=
  let g := (Gen.fixed [literal .reset,literal .pre]).append (sweepGen v t.pre)
  let g := (g.append (Gen.fixed [literal .test])).append t.test.generate
  let g := (g.append (Gen.fixed [literal .post])).append (sweepGen v t.post)
  (g.append (Position.move t.probeBit .zero .zero p)).append (Gen.fixed [literal .close])

theorem repeated {r : ℕ} (k : ℕ) (s : Segment p (r+1)) :
    (List.ofFn (fun _ : Fin k => s)).flatMap Assembler.segment =
      copies k (Assembler.segment s) := by
  rw [List.ofFn_const]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.flatMap_cons,ih]
    simp [copies,List.replicate_succ]

def probesGen {q : ℕ → ℕ} (v : Repeater f) (u : Repeater q) :
    Gen (fun n bs => Assembler.segments (listing (t.pieces n bs) (f n) (q n)).probes) :=
  ((u.build (t.segmentGen v)).append (Gen.fixed [literal .reset,literal .tail])).congr
    (fun n bs => congrArg (· ++ [literal .reset,literal .tail])
      (repeated (q n) (segment (t.pieces n bs) (f n) 0)).symm)

def generate {q : ℕ → ℕ} (v : Repeater f) (u : Repeater q) :
    Gen (fun n bs => emit (t.pieces n bs) (f n) (q n)) :=
  let boot : Gen (fun n bs => ins (listing (t.pieces n bs) (f n) (q n)).boot) :=
    (t.start.generate.append (sweepGen v t.boot)).congr (fun n bs => by
      unfold ins
      rw [listing,List.flatMap_append]
      rfl)
  let g := (Gen.fixed [literal .boot]).append boot
  let g := (g.append (t.probesGen v u)).append t.tail.generate
  g.append (Position.move t.finalBit .zero .zero p)

def printer (sz : Sizes u c) (width : Repeater w) (clock : Repeater a.uniform.time) :
    Printer a (t.blocks u c) :=
  Printer.ofGen a (t.blocks u c) sz width.unary
    (t.generate ((Repeater.const 4).mul clock) (clock.add clock)) (fun _ _ => rfl)

/-- Both the machine's output tape and the schedule parser give the
specified public listing, including the cached matrix rows. -/
theorem built (sz : Sizes u c) (width : Repeater w) (clock : Repeater a.uniform.time)
    (n : ℕ) (A : MatrixOracle.Oracle p) (z : Wire.PublicData p (u n) (c n)) :
    let g := t.printer a sz width clock
    let pkt := (z,MatrixOracle.registered A z.keys)
    let L := listing (t.pieces n (serial true pkt)) (depth a n) (probes a n)
    g.print.machine.emits n (serial true pkt) (g.print.time n) (Assembler.emit L) ∧
    (schedule a (t.blocks u c) g).build n A z = Assembler.script L := by
  dsimp only
  refine ⟨(t.printer a sz width clock).print.generates n _,?_⟩
  rw [MatrixOracle.Schedule.build_eq]
  exact Assembler.parse_emit _

end Template

/-- Replacing a proof-only upper bound may change the probe schedule.
This version explicitly indexes the resulting schedule by the padded
source family. It preserves the source code and the strategy exactly. -/
def padClock : Source.Family p u v where
  code := a.code
  uniform := a.uniform.withClock.1
  widthGen := a.widthGen
  boundGen := a.uniform.withClock.2

def padRepeater : Repeater (padClock a).uniform.time :=
  (Repeater.const a.uniform.polynomial.choose).mul
    ((Repeater.size.add (.const 1)).pow a.uniform.polynomial.choose_spec.choose)

theorem pad_strategy (n : ℕ) [NeZero (u n)] (T : Table p) :
    (padClock a).strategy n T = a.strategy n T := rfl

theorem pad_bound (n : ℕ) : a.uniform.time n ≤ (padClock a).uniform.time n :=
  a.uniform.polynomial.choose_spec.choose_spec n

def Template.paddedPrinter (t : Template p w) (sz : Sizes u c) (width : Repeater w) :
    Printer (padClock a) (t.blocks u c) :=
  t.printer (padClock a) sz width (padRepeater a)

end
end Frodo.Security.SeedOnly.UniformGate.Routed
