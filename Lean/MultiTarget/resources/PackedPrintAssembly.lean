import PackedPrint
import BitStreamPoint

/-! Binary adaptive assembly. The loop and punctuation costs arise from the
actual finite controls. Both the program and its tick limit are generated
uniformly. No maximum across packets or choice of degree occurs here. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}
open Assembler (ins literal)
open Streaming (atReg Counter)
open Streaming.Box (Unary marks)
open Streaming.Script (iterations forCounter)
open Demand.Binary (encode encoded_size)
open Routed
open Streaming.Script (iterations_ofFn)
open Layer (loop fixed fixedCost loopCap frame)
variable (a : Source.Family p u v)

abbrev probesScope := nested root (fun n => 2*a.uniform.time n)
abbrev ticksScope (Γ : Scope) := nested Γ (depth a)
abbrev At (p : Profile) (u c : ℕ → ℕ) (d : ℕ) (Γ : Scope) :=
  Layer (p:=p) (u:=u) (c:=c) d Γ

structure Plan (b : Blocks p u c w) where
  start : At p u c 0 root (fun n z _ => ins (b n z).start)
  boot : At p u c 2 (ticksScope a root) (fun n z r => ins ((b n z).step .boot (atReg 1 r)))
  pre : At p u c 4 (ticksScope a (probesScope a))
    (fun n z r => ins ((b n z).step (.pre (atReg 3 r)) (atReg 1 r)))
  test : At p u c 2 (probesScope a) (fun n z r => ins ((b n z).read (some (atReg 1 r))))
  post : At p u c 4 (ticksScope a (probesScope a))
    (fun n z r => ins ((b n z).step (.post (atReg 3 r)) (atReg 1 r)))
  probeMove : At p u c 2 (probesScope a)
    (fun n z r => Assembler.move (p:=p) ((b n z).out (some (atReg 1 r))) 0 0)
  tail : At p u c 0 root (fun n z _ => ins ((b n z).read none))
  finalMove : At p u c 0 root (fun n z _ => Assembler.move (p:=p) ((b n z).out none) 0 0)

namespace Plan
variable {a} {b : Blocks p u c w} (t : Plan a b)

def runSweep {d : ℕ} {Γ : Scope} {body : Words p u c}
    (f : ∀ n, Packet p (u n) (c n) → List ℕ → ℕ → Ops p (w n))
    (q : Layer (d+2) (ticksScope a Γ) body)
    (eq : ∀ n z ctx i j, body n z (i::j::ctx) = ins (f n z ctx j)) :
    Layer d Γ (fun n z ctx => ins (sweep (f n z ctx) (depth a n))) :=
  (loop a.boundGen 4 q).congr (fun n z ctx _ => by
    rw [iterations_ofFn _ _ _ _ (fun j => ins (f n z ctx j)) (eq n z ctx),
      IndexedBlocks.sweep_list]
    simp only [Nat.zero_add,depth])

def beginPass : At p u c 0 root (fun n z _ => ins (listing (b n z) (depth a n) (probes a n)).boot) :=
  let g := runSweep (a:=a) (w:=w) (d:=0) (Γ:=root) (fun n z _ => (b n z).step .boot)
    t.boot (by intros;rfl)
  (t.start.append g).congr (by intros;unfold ins;rw [listing,List.flatMap_append])

def oneProbe : At p u c 2 (probesScope a) (fun n z r =>
    Assembler.segment (segment (b n z) (depth a n) (atReg 1 r))) :=
  let pre := runSweep (a:=a) (w:=w) (d:=2) (Γ:=probesScope a)
    (fun n z r => (b n z).step (.pre (atReg 1 r))) t.pre (by intros;rfl)
  let post := runSweep (a:=a) (w:=w) (d:=2) (Γ:=probesScope a)
    (fun n z r => (b n z).step (.post (atReg 1 r))) t.post (by intros;rfl)
  let g := (fixed [literal .reset,literal .pre]).append pre
  let g := (g.append (fixed [literal .test])).append t.test
  let g := (g.append (fixed [literal .post])).append post
  (g.append t.probeMove).append (fixed [literal .close])

def allProbes : At p u c 0 root (fun n z _ =>
    Assembler.segments (listing (b n z) (depth a n) (probes a n)).probes) :=
  let g := loop (d:=0) (Γ:=root) a.boundGen 2 t.oneProbe
  (g.append (fixed [literal .reset,literal .tail])).congr (fun n z ctx _ => by
    rw [iterations_ofFn _ _ _ _ (fun j => Assembler.segment (segment (b n z) (depth a n) j))
      (by intros;rfl)]
    simp only [Nat.zero_add,Assembler.segments,listing,List.flatMap_def,List.map_ofFn,
      Function.comp_def,probes,two_mul]
    rfl)

def assembled : At p u c 0 root (fun n z _ => words a b n z) :=
  let g := (fixed [literal .boot]).append t.beginPass
  let g := (g.append t.allProbes).append t.tail
  g.append t.finalMove

def printer (width : Unary w) : Streamed.Printer a b where
  print := (t.assembled.body.congr (fun n z r _ => (t.assembled.spec n z r trivial).1)).uniform
  width := width
  ticks := t.assembled.ticks
  limit := t.assembled.clock.uniform
  fit n z := (t.assembled.spec n z [] trivial).2

def target (width : Unary w) := Streamed.target a b (t.printer width)

def probeCost (n R : ℕ) :=
  let g := a.boundGen
  fixedCost p 2 + loopCap g 4 n R (t.pre.meter n (frame g 4 n R)) +
  fixedCost p 1 + t.test.meter n R + fixedCost p 1 +
  loopCap g 4 n R (t.post.meter n (frame g 4 n R)) + t.probeMove.meter n R + fixedCost p 1

def cost (n : ℕ) :=
  let g := a.boundGen
  fixedCost p 1 + (t.start.meter n 0 + loopCap g 4 n 0 (t.boot.meter n (frame g 4 n 0))) +
    (loopCap g 2 n 0 (t.probeCost n (frame g 2 n 0)) + fixedCost p 2) +
    t.tail.meter n 0 + t.finalMove.meter n 0

private theorem join {d n R X Y : ℕ} {Γ : Scope} {f g : Words p u c}
    {x : Layer d Γ f} {y : Layer d Γ g} (hx : x.meter n R ≤ X) (hy : y.meter n R ≤ Y) :
    (x.append y).meter n R ≤ X + Y :=
  (Layer.append_meter x y n R).le.trans (Nat.add_le_add hx hy)

theorem probe_le (n R : ℕ) : t.oneProbe.meter n R ≤ t.probeCost n R := by
  have pre := Layer.loop_meter (Γ:=probesScope a) (d:=2) a.boundGen 4 t.pre n R _ le_rfl
  have post := Layer.loop_meter (Γ:=probesScope a) (d:=2) a.boundGen 4 t.post n R _ le_rfl
  have literalCost (ts : List (Token p)) :=
    (Layer.fixed_meter (u:=u) (c:=c) (Γ:=probesScope a) (d:=2) ts n R).le
  have test := le_refl (t.test.meter n R)
  have move := le_refl (t.probeMove.meter n R)
  have i := join (literalCost [literal .reset,literal .pre]) pre
  have j := join (join i (literalCost [literal .test])) test
  have k := join (join j (literalCost [literal .post])) post
  exact join (join k move) (literalCost [literal .close])

theorem assembled_le (n : ℕ) : t.assembled.meter n 0 ≤ t.cost n := by
  have boot := Layer.loop_meter (Γ:=root) (d:=0) a.boundGen 4 t.boot n 0 _ le_rfl
  have all := Layer.loop_meter (Γ:=root) (d:=0) a.boundGen 2 t.oneProbe n 0 _ (t.probe_le _ _)
  have literalCost (ts : List (Token p)) :=
    (Layer.fixed_meter (u:=u) (c:=c) (Γ:=root) (d:=0) ts n 0).le
  have i := join (literalCost [literal .boot]) (join (le_refl (t.start.meter n 0)) boot)
  have j := join i (join all (literalCost [literal .reset, literal .tail]))
  exact join (join j (le_refl (t.tail.meter n 0))) (le_refl (t.finalMove.meter n 0))

end Plan
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
