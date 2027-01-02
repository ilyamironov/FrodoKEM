import SynthReaderFamily

/-! Explicit time and space bounds for indexed decoding and execution
of the startup, selector pairs, and detectors. These are reader costs.
The cost of generating the directory from the public packet lies outside this bill.
No enumeration of the header, address or reply alphabet is charged as
a constant. The source clock and every primitive width may vary.
-/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k q m t : ℕ}

open Source.Adaptive.Readout QuantumChallengeCell Control.Structural
open QuantumSparseStorage.SlotGates Wire Hardware NormalForm.BitCircuit
open Structural.Control StructPort.Route
open BitSparse.Packed (reserveSize)
open Source.Adaptive.Readout.Packed

namespace Batch
variable (a : Batch p w m t)

def elapsed (i : Fin m) := reader.time (scale p w m t) + charge (a.rows i) (cap p w t)

theorem elapsed_le (i : Fin m) : a.elapsed i ≤ readTime p w m t := (a.cost i).1


/-- Peak tape and parser storage over every address and every step,
including the complete directory and emitted bits in the machine state. -/
def peak :=
  let s := scale p w m t
  let g := cap p w t
  Finset.univ.sup fun i : Fin m =>
    Finset.univ.sup fun j : Fin (reader.time s + 1) =>
      (reader.machine.run s (a.tape i) j.val).space + (tokens (a.rows i)).length * slot p (w-1) g

theorem peak_le : a.peak ≤ readSpace p w m t := by
  unfold peak
  dsimp only
  exact Finset.sup_le fun i _ => Finset.sup_le fun j _ => (a.cost i).2 j.val (Nat.le_of_lt_succ j.isLt)

end Batch

namespace Bill

def startup (p : Profile) (n : ℕ) :=
  readTime p (Wide.span p n+1) 1 (portWidth p) + (portWidth p + 1)

theorem startup_le (p : Profile) (n t : ℕ) :
    (Startup.batch p n).elapsed 0 + blockPhysical t ((Startup.batch p n).rows 0) ≤ startup p n :=
  Nat.add_le_add ((Startup.batch p n).elapsed_le 0) (Startup.primitive_bound p n t).1

def pair (p : Profile) (w u c q n : ℕ) :=
  let width := Tick.Sweep.wires p w u c q n
  let steps := Tick.time p w u c (4*q) q
  2 * readTime p width (Selector.count q) steps + 2*(steps+1)

def pairSpace (p : Profile) (w u c q n : ℕ) :=
  let width := Tick.Sweep.wires p w u c q n
  let steps := Tick.time p w u c (4*q) q
  2 * readSpace p width (Selector.count q) steps + (portWidth p + width)

theorem pair_le [NeZero u] (w n : ℕ) (z : Packet p u c)
    (ops : List (Source.Opcode p)) (fit : ops.length ≤ q)
    (a : Selector.Phase q) (j : Fin (4*q)) (tariff : ℕ) :
    let i := Selector.address q (a,j)
    let gs := Selector.forward w n z ops fit (Selector.pass a) j.val
    (Selector.batch w n z ops fit false).elapsed i +
      (Selector.batch w n z ops fit true).elapsed i +
      (blockPhysical tariff gs + blockPhysical tariff (daggerBlock gs)) ≤ pair p w u c q n := by
  intro i gs
  unfold pair
  dsimp only
  rw [two_mul (readTime ..)]
  exact Nat.add_le_add (Nat.add_le_add (Batch.elapsed_le _ _) (Batch.elapsed_le _ _))
    (Selector.primitive_bound w n z ops fit a j tariff)

def test (p : Profile) (w u c q k t : ℕ) :=
  let width := WideRead.Board.width p w u c q k + 1
  let steps := WideRead.Board.operations p w u c q
  readTime p width (Detector.count q) steps + 2 * readTime p width 1 steps +
    (Shadow.setup p t + WideRead.Board.time p w u c q t)

def testSpace (p : Profile) (w u c q k t : ℕ) :=
  let width := WideRead.Board.width p w u c q k + 1
  let steps := WideRead.Board.operations p w u c q
  readSpace p width (Detector.count q) steps + 2 * readSpace p width 1 steps +
    WideRead.Board.linkedSpace p w u c q k t

theorem test_le [NeZero u] (w q k : ℕ) (z : Packet p u c) (ops : List (Source.Opcode p))
    (fit : ops.length ≤ q) (i : Fin (Detector.count q)) (coin : Coins p t)
    (x : Bits (PackedDetector.A p)) (y : Bits (PackedDetector.F p)) :
    let a := Detector.before w q k z ops fit
    let b := Detector.addressBatch w q k z
    let d := Detector.decisionBatch w q k z
    a.elapsed i + (b.elapsed 0 + d.elapsed 0) +
      (Shadow.setup p t + (blockPhysical t (a.rows i) +
        (blockPhysical t (b.rows 0) + (WidePort.machine coin x y).2 + blockPhysical t (d.rows 0)))) ≤
      test p w u c q k t := by
  intro a b d
  unfold test
  dsimp only
  rw [two_mul (readTime ..)]
  exact Nat.add_le_add (Nat.add_le_add (a.elapsed_le i)
    (Nat.add_le_add (b.elapsed_le 0) (d.elapsed_le 0)))
    (Nat.add_le_add_left (Detector.primitive_bound w q k z ops fit i coin x y) _)

/-- One initial sweep, a forward and inverse pair for each probe pass,
and one detector per probe plus the terminal detector. -/
def time (p : Profile) (w u c q n k t : ℕ) :=
  let r := reserveSize p w q k
  startup p (WideRead.span p w q r) +
    ((1+8*q)*(4*q))*pair p w u c q n + (q+q+1)*test p w u c q r t

def space (p : Profile) (w u c q n k t : ℕ) :=
  let r := reserveSize p w q k
  readSpace p (Wide.span p (WideRead.span p w q r)+1) 1 (portWidth p) +
    pairSpace p w u c q n + testSpace p w u c q r t

private theorem sum_le {d B : ℕ} (f : Fin d → ℕ) (h : ∀ i, f i ≤ B) :
    ∑ i, f i ≤ d*B := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

section
variable [NeZero u] (w n k : ℕ) (z : Packet p u c) (ops : List (Source.Opcode p))
    (fit : ops.length ≤ q) (coin : Coins p t)
    (x : Fin (Detector.count q) → Bits (PackedDetector.A p))
    (y : Fin (Detector.count q) → Bits (PackedDetector.F p))

def spentPair (a : Selector.Phase q) (j : Fin (4*q)) (tariff : ℕ) :=
  let i := Selector.address q (a,j)
  let gs := Selector.forward w n z ops fit (Selector.pass a) j.val
  (Selector.batch w n z ops fit false).elapsed i +
    (Selector.batch w n z ops fit true).elapsed i +
    (blockPhysical tariff gs + blockPhysical tariff (daggerBlock gs))

def spentTest (i : Fin (Detector.count q)) :=
  let s := reserveSize p w q k
  let a := Detector.before w q s z ops fit
  let b := Detector.addressBatch w q s z
  let d := Detector.decisionBatch w q s z
  a.elapsed i + (b.elapsed 0 + d.elapsed 0) +
    (Shadow.setup p t + (blockPhysical t (a.rows i) +
      (blockPhysical t (b.rows 0) + (WidePort.machine coin (x i) (y i)).2 +
        blockPhysical t (d.rows 0))))

def sumPass (a : Selector.Phase q) (tariff : ℕ) :=
  ∑ j, spentPair w n z ops fit a j tariff

def spent :=
  let r := reserveSize p w q k
  let initialBatch := Startup.batch p (WideRead.span p w q r)
  let run := fun a => sumPass w n z ops fit a t
  initialBatch.elapsed 0 + blockPhysical t (initialBatch.rows 0) +
    (run (.inl 0) + 2 * ∑ i : Fin (q+q), (run (.inr (.inl i)) + run (.inr (.inr i)))) +
    ∑ i, spentTest w k z ops fit coin x y i

theorem spent_le : spent w n k z ops fit coin x y ≤ time p w u c q n k t := by
  let r := reserveSize p w q k
  let B := (4*q)*pair p w u c q n
  have pass (a : Selector.Phase q) : sumPass w n z ops fit a t ≤ B :=
    sum_le _ (fun j => pair_le w n z ops fit a j t)
  have probes : (∑ i : Fin (q+q),
      (sumPass w n z ops fit (.inr (.inl i)) t + sumPass w n z ops fit (.inr (.inr i)) t)) ≤
      (q+q)*(B+B) :=
    sum_le _ (fun i => Nat.add_le_add (pass (.inr (.inl i))) (pass (.inr (.inr i))))
  refine Nat.add_le_add (Nat.add_le_add (startup_le p (WideRead.span p w q r) t)
    ((Nat.add_le_add (pass (.inl 0)) (Nat.mul_le_mul_left 2 probes)).trans ?_))
    (sum_le _ (fun i => test_le w q r z ops fit i coin (x i) (y i)))
  unfold B
  exact le_of_eq (by ring)

/-- All six directory readers may be resident at once. Forward and
reverse rows share a board. The probe/terminal detector uses the same
register as startup, plus the private primitive workspace. -/
def live (tariff : ℕ) :=
  let r := reserveSize p w q k
  let b := Startup.batch p (WideRead.span p w q r)
  let f := Selector.batch w n z ops fit false
  let d := Selector.batch w n z ops fit true
  let prep := Detector.before w q r z ops fit
  let addr := Detector.addressBatch w q r z
  let finish := Detector.decisionBatch w q r z
  let hw := Shadow.setup p tariff + (portWidth p + (WideRead.Board.width p w u c q r + 1)) +
    (portWidth p + 1) + Horner.scratch p (2*tariff) + Wide.extra p
  b.peak + (f.peak + d.peak + (portWidth p + Tick.Sweep.wires p w u c q n)) +
    ((prep.peak + (addr.peak + finish.peak)) + hw)

theorem live_le (tariff : ℕ) :
    live w n k z ops fit tariff ≤ space p w u c q n k tariff := by
  unfold live space pairSpace testSpace
  dsimp only
  rw [two_mul (readSpace ..),two_mul (readSpace ..)]
  exact Nat.add_le_add
    (Nat.add_le_add (Batch.peak_le _)
      (Nat.add_le_add_right (Nat.add_le_add (Batch.peak_le _) (Batch.peak_le _)) _))
    (Nat.add_le_add
      (Nat.add_le_add (Batch.peak_le _) (Nat.add_le_add (Batch.peak_le _) (Batch.peak_le _)))
      (WideRead.Board.linked_space w u c q (reserveSize p w q k) tariff))

end

theorem varying {P : ℕ → Profile} {W U C Q N K D : ℕ → ℕ} [∀ i, NeZero (U i)]
    (hw : Poly W) (hu : Poly U) (hc : Poly C) (hq : Poly Q) (hN : Poly N)
    (hk : Poly K) (hD : Poly D)
    (hn : Poly fun i => (P i).n) (hd : Poly fun i => (P i).d)
    (hs : Poly fun i => 8*(P i).seedSEBytes)
    (hf : Poly fun i => 8*(P i).secBytes) (hz : Poly fun i => 8*(P i).saltBytes) :
    Poly (fun i => time (P i) (W i) (U i) (C i) (Q i) (N i) (K i) (D i)) ∧
    Poly (fun i => space (P i) (W i) (U i) (C i) (Q i) (N i) (K i) (D i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have four := (Poly.const 4).mul hq
  have probes := hq.add hq
  obtain ⟨ht,hwk⟩ := Tick.full_sweep_poly hw hu hc hq hn hd hs hf hz
  obtain ⟨hp,hl,hr,ha⟩ := Tick.profile_lengths hn hd hs hf hz
  have hy := (Tick.lengths_poly hw hu hc four hq hp hs hf hl hr ha).1
  have hE : Poly (fun i => Physical.entryWidth (P i) (W i)) := by
    simp only [Physical.entryWidth,Pulse.Payload.frame_bits]
    exact one.add ((one.add (((hp.add hs).add (hw.add one)).add (one.add ha))).add hf)
  have wire : Poly fun i => Tick.Sweep.wires (P i) (W i) (U i) (C i) (Q i) (N i) :=
    (hN.mul hE).add (hy.add hwk)
  obtain ⟨_,sel,selSpace⟩ := cost_poly wire ht ((one.add (probes.add probes)).mul four) hp
  have row : Poly (fun i => rowBits (P i)) :=
    (((Poly.const 512).mul hn).add (Poly.const 1025)).of_le
      (fun i => (MatrixOracle.BitContract.row_length (P i)).le)
  have addr : Poly (fun i => PackedDetector.A (P i)) := hp.of_le (by
    intro i
    unfold portWidth PackedDetector.A
    omega)
  let R := fun i => reserveSize (P i) (W i) (Q i) (K i)
  have room : Poly R := WidePort.Sparse.reserveSize_poly hs hf hz row addr hw hq hk
  obtain ⟨htest,hspace,hops⟩ := WideRead.Board.varying hu hc hw hq room hD hf hs hz row addr hl hr ha
  have detWidth : Poly (fun i => WideRead.Board.width (P i) (W i) (U i) (C i) (Q i) (R i)+1) :=
    hspace.of_le (by intro i; unfold WideRead.Board.space; omega)
  have initial : Poly fun i => Wide.span (P i) (WideRead.span (P i) (W i) (Q i) (R i))+1 :=
    hspace.of_le (by
      intro i
      have h := WideRead.Board.covers_step (P i) (W i) (U i) (C i) (Q i) (K i) (D i)
      dsimp only [WideRead.Board.linkedSpace,Wide.extra] at h
      unfold R
      omega)
  obtain ⟨_,prep,preSpace⟩ := cost_poly detWidth hops (probes.add one) hp
  obtain ⟨_,endpt,endSpace⟩ := cost_poly detWidth hops one hp
  obtain ⟨_,start,initSpace⟩ := cost_poly initial hp one hp
  have freq := (one.add ((Poly.const 8).mul hq)).mul four
  have pairs := (two.mul sel).add (two.mul (ht.add one))
  have det := (prep.add (two.mul endpt)).add htest
  exact ⟨((start.add (hp.add one)).add (freq.mul pairs)).add ((probes.add one).mul det),
    (initSpace.add ((two.mul selSpace).add (hp.add wire))).add
      ((preSpace.add (two.mul endSpace)).add hspace)⟩

end Bill

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
