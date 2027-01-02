import PackedPrintPoly

/-! Cross-profile theorem. A single coefficient list pays for the five
reader layers and the source and scratch generators. All other control,
width, clocks, binary output, workspace and primitive charges follow. -/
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
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Layer (countTime frame loopCap fixedCost)
open Sparse (Readers widthTicker row)
open BitBudget (Fits)
namespace Diagonal

structure Job where
  profile : Profile
  users : ℕ → ℕ
  caps : ℕ → ℕ
  work : ℕ → ℕ
  scratch : ℕ → ℕ
  sizes : Sizes users caps
  source : Source.Family profile users work
  memory : Unary scratch
  tape : BitSparse.Output profile users caps work scratch source
  read : Readers source tape
  index : ℕ
  log : ℕ
  valid : BitContract.Allowed (probes source index) log

namespace Job

def result (x : Job) : Streamed.Instance :=
  ⟨x.profile,x.users,x.caps,x.work,_,x.sizes,x.source,x.read.target x.memory,x.index,x.log,x.valid⟩

def length (x : Job) := BitContract.size (caps:=x.caps) x.source x.index

def outer (x : Job) := frame x.source.boundGen 2 x.index 0

def inner (x : Job) (R : ℕ) := frame x.source.boundGen 4 x.index R

/-- These hypotheses mention only inputs to the compiler. All layer
meters include the control and time of both binary emitters. -/
structure Inputs (x : Job) (cs : List ℕ) : Prop where
  users : Fits x.sizes.users x.index (BitBudget.eval cs x.length)
  caps : Fits x.sizes.caps x.index (BitBudget.eval cs x.length)
  width : Fits x.source.widthGen x.index (BitBudget.eval cs x.length)
  clock : Fits x.source.boundGen x.index (BitBudget.eval cs x.length)
  scratch : Fits x.memory x.index (BitBudget.eval cs x.length)
  boot : x.read.boot.meter x.index (x.inner 0) ≤ BitBudget.eval cs x.length
  pre : x.read.pre.meter x.index (x.inner x.outer) ≤ BitBudget.eval cs x.length
  test : x.read.test.meter x.index x.outer ≤ BitBudget.eval cs x.length
  post : x.read.post.meter x.index (x.inner x.outer) ≤ BitBudget.eval cs x.length
  tail : x.read.tail.meter x.index 0 ≤ BitBudget.eval cs x.length

theorem basic (x : Job) : x.index ≤ x.length ∧ portWidth x.profile ≤ x.length := by
  unfold length BitContract.size BitContract.scale
  omega

def baseW (p : Profile) := Source.Translate.width p 0 + 1 + 8*p.secBytes + 2*row p

def entryW (p : Profile) := 2*row p + Physical.entryWidth p 0

theorem widths (p : Profile) :
    baseW p ≤ 32*(portWidth p+1) ∧ entryW p ≤ 32*(portWidth p+1) := by
  unfold baseW entryW Source.Translate.width Source.Translate.spill Physical.entryWidth
    Source.frameWidth Sparse.row addressWidth portWidth keyBits Figure5QuantumCPA.width
    Figure5LimitedEncoding.bits Figure5LimitedEncoding.extra
  omega

variable (jobs : ℕ → Job) (cs : List ℕ)
  (small : Poly fun i => (jobs i).length) (h : ∀ i, (jobs i).Inputs cs)

theorem width_cost (small : Poly fun i => (jobs i).length)
    (hs : Good (fun i => (jobs i).index) (fun i => (jobs i).source.boundGen))
    (hw : Good (fun i => (jobs i).index) (fun i => (jobs i).source.widthGen))
    (hk : Good (fun i => (jobs i).index) (fun i => (jobs i).memory)) :
    Poly (fun i => (widthTicker (jobs i).source (jobs i).memory).cap (jobs i).index 0) := by
  have port : Poly (fun i => portWidth (jobs i).profile) :=
    small.of_le (fun i => (jobs i).basic.2)
  have b := (Poly.const 32).mul (port.add (Poly.const 1))
  have base : Poly (fun i => baseW (jobs i).profile) := b.of_le (fun i => (widths _).1)
  have entry : Poly (fun i => entryW (jobs i).profile) := b.of_le (fun i => (widths _).2)
  have zero := Poly.const 0
  have t := hs.register 2 zero
  have m := ((Poly.const 2).mul (entry.add (Poly.const 1))).add (hw.unary 2 t)
  have top := (((Poly.const 2).mul (base.add (Poly.const 1))).add (hw.unary 0 zero)).add
    (hk.unary 0 zero)
  exact top.add ((hs.table 2 m).add (hs.steps 2 zero m))

private theorem unary_good {N F : ℕ → ℕ} {v : ℕ → ℕ → ℕ}
    {a : ∀ i, Unary (v i)} (n : Poly N) (p : Poly F) (b : ∀ i, Fits (a i) (N i) (F i)) :
    Good N a :=
  ⟨n,p.of_le (fun i => (b i).1), p.of_le (fun i => (b i).2)⟩

include small h

theorem cap_poly :
    Poly (fun i => (jobs i).read.cap (jobs i).memory (jobs i).sizes (jobs i).index) := by
  have pay := BitBudget.eval_poly cs small
  have n : Poly (fun i => (jobs i).index) := small.of_le (fun i => (jobs i).basic.1)
  have port : Poly (fun i => portWidth (jobs i).profile) := small.of_le (fun i => (jobs i).basic.2)
  have hu := unary_good n pay (fun i => (h i).users)
  have hc := unary_good n pay (fun i => (h i).caps)
  have hw := unary_good n pay (fun i => (h i).width)
  have hs := unary_good n pay (fun i => (h i).clock)
  have hk := unary_good n pay (fun i => (h i).scratch)
  have wt := width_cost jobs small hs hw hk
  have wz := unary_good n wt (fun i => (widthTicker (jobs i).source (jobs i).memory).fits _)
  have head := (((((hu.control.add hu.clock).add hc.control).add hc.clock).add
    hs.control).add hs.clock).add wt
  have c0 := fixed port 0
  have c1 := fixed port 1
  have c2 := fixed port 2
  have z := Poly.const 0
  have outer := hs.register 2 z
  have boot := hs.loop 4 z (pay.of_le (fun i => (h i).boot))
  have pre := hs.loop 4 outer (pay.of_le (fun i => (h i).pre))
  have post := hs.loop 4 outer (pay.of_le (fun i => (h i).post))
  have flag := c1.add (wz.loop 1 outer c1)
  have final := c1.add (wz.loop 1 z c1)
  have test := pay.of_le (fun i => (h i).test)
  have tail := pay.of_le (fun i => (h i).tail)
  have seg := (((((((c2.add pre).add c1).add test).add c1).add post).add flag).add c1)
  exact head.add ((((c1.add (c0.add boot)).add ((hs.loop 2 z seg).add c2)).add tail).add final)

theorem varying :
    Poly (fun i => (jobs i).result.bill.time) ∧ Poly (fun i => (jobs i).result.bill.space) :=
  Streamed.measured_family (fun i => (jobs i).result) small
    ((cap_poly jobs cs small h).of_le
      (fun i => (jobs i).read.meter_bound (jobs i).memory (jobs i).sizes (jobs i).index))

end Job
end Diagonal
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
