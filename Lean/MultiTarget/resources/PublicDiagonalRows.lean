import PublicDecision
import SynthReaderBounds
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 120000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub


/-! Costs after generation, at the exact binary budgets of the public
readers. Count the bits, decoder steps, slots and primitive resources
separately from the cost of generating those bits. The size parameters
and the primitive depth may all vary along the diagonal. -/
namespace DiagonalRows
open Source.Adaptive.Readout
open Source.Adaptive.Readout.Packed
open SynthReader (bits tokens charge recover cap bits_le recover_bits)
open SynthReader.Detector (count)
open WideRead.Board (operations prepareOps)
open Structural.Control StructPort.Route

structure Cost where
  time : ℕ
  space : ℕ
  output : ℕ

namespace Cost

def add (a b : Cost) : Cost := ⟨a.time+b.time,a.space+b.space,a.output+b.output⟩

/-- Execute sequentially and reuse scratch across successive rows. -/
def repeatRows (a : Cost) (n : ℕ) : Cost := ⟨n*a.time,a.space,n*a.output⟩

def total {n : ℕ} (a : Fin n → Cost) : Cost :=
  ⟨∑ i, (a i).time, Finset.univ.sup fun i => (a i).space, ∑ i, (a i).output⟩

structure Bound (a b : Cost) : Prop where
  time : a.time ≤ b.time
  space : a.space ≤ b.space
  output : a.output ≤ b.output

theorem Bound.add {a b c d : Cost} (h : Bound a b) (k : Bound c d) :
    Bound (a.add c) (b.add d) :=
  ⟨Nat.add_le_add h.time k.time,Nat.add_le_add h.space k.space,Nat.add_le_add h.output k.output⟩

private theorem sum_bound {n b : ℕ} {a : Fin n → ℕ} (h : ∀ i, a i ≤ b) :
    ∑ i, a i ≤ n*b := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem total_bound {n : ℕ} {a : Fin n → Cost} {b : Cost} (h : ∀ i, Bound (a i) b) :
    Bound (total a) (b.repeatRows n) :=
  ⟨sum_bound (a:=fun i => (a i).time) (fun i => (h i).time),
    Finset.sup_le (s:=Finset.univ) (fun i _ => (h i).space),
    sum_bound (a:=fun i => (a i).output) (fun i => (h i).output)⟩

structure Polynomial (a : ℕ → Cost) : Prop where
  time : Poly fun i => (a i).time
  space : Poly fun i => (a i).space
  output : Poly fun i => (a i).output

theorem Polynomial.add {a b : ℕ → Cost} (h : Polynomial a) (k : Polynomial b) :
    Polynomial fun i => (a i).add (b i) :=
  ⟨h.time.add k.time,h.space.add k.space,h.output.add k.output⟩

theorem Polynomial.repeatRows {a : ℕ → Cost} (h : Polynomial a) {n : ℕ → ℕ} (hn : Poly n) :
    Polynomial fun i => (a i).repeatRows (n i) :=
  ⟨hn.mul h.time,h.space,hn.mul h.output⟩

end Cost

variable {p : Profile} {w : ℕ}

/-- Store the emitted word and decoder slots simultaneously. -/
def parse (xs : List (Op p w)) (limit : ℕ) : Cost :=
  let g := cap p w limit
  ⟨charge xs g, (bits xs).length + (tokens xs).length * slot p (w-1) g, (bits xs).length⟩

def parser (p : Profile) (w limit : ℕ) : Cost :=
  let g := cap p w limit
  ⟨g * (4 * slot p (w-1) g), g + g * slot p (w-1) g, g⟩

structure Checked (xs : List (Op p w)) (limit : ℕ) : Prop where
  length : xs.length ≤ limit
  decoded : recover p w (cap p w limit) (bits xs) =
    some (block xs,charge xs (cap p w limit))
  cost : Cost.Bound (parse xs limit) (parser p w limit)

theorem checked {xs : List (Op p w)} {limit : ℕ} (hw : 0 < w) (h : xs.length ≤ limit) :
    Checked xs limit := by
  have hb := bits_le _ h
  obtain ⟨a,b,c⟩ := recover_bits xs hw hb
  exact ⟨h,a,b,Nat.add_le_add hb c,hb⟩

theorem parser_poly {P : ℕ → Profile} {W T : ℕ → ℕ} (hp : Poly fun i => portWidth (P i))
    (hw : Poly W) (ht : Poly T) :
    Cost.Polynomial fun i => parser (P i) (W i) (T i) := by
  have one := Poly.const 1
  have g := SynthReader.cap_poly hw ht hp
  have width := (hw.of_le (f:=fun i => W i - 1) (fun _ => Nat.sub_le _ _)).add one
  have s := ((((Poly.const 23).add ((Poly.const 2).mul hp)).add
    ((Poly.const 3).mul width)).add (Poly.const 5)).add (g.add one)
  exact ⟨g.mul ((Poly.const 4).mul s),g.add (g.mul s),g⟩

section
variable (x : Input) (i : ℕ)
local notation "P" => x.p
local notation "W" => x.w i
local notation "U" => x.u i
local notation "C" => x.c i
local notation "Q" => x.q i
local notation "K" => Expr.K x i
local notation "Y" => Loader.width x i + 1

def wires := Tick.Sweep.wires P W U C Q (2*Q)
def steps := Tick.time P W U C (4*Q) Q
def front := operations P W U C Q

def selector := parser P (wires x i) (steps x i)
def prepare := parser P Y (front x i)
def address := parser P Y (Address.limit x i)
def decision := parser P Y (Decision.limit x i)

def pair := ((selector x i).add (selector x i)).add
  ⟨2*(steps x i+1),portWidth P + wires x i,0⟩

def detector (t : ℕ) := ((prepare x i).add ((address x i).add (decision x i))).add
  ⟨Shadow.setup P t + WideRead.Board.time P W U C Q t,
    WideRead.Board.linkedSpace P W U C Q K t,0⟩

def pairs (q : ℕ) := (1+8*q)*(4*q)

def schedule (t : ℕ) :=
  ((pair x i).repeatRows (pairs Q)).add ((detector x i t).repeatRows (count Q))

def time (t : ℕ) := (schedule x i t).time
def space (t : ℕ) := (schedule x i t).space
def output := (schedule x i 0).output

section
variable [∀ j, NeZero (x.u j)] (z : Packet x.p (x.u i) (x.c i)) (ops : List (Source.Opcode x.p))
  (fit : ops.length ≤ x.q i)
local notation "atSel" => SynthReader.Selector.row W (2*Q) z ops fit
local notation "atPrep" => prepareOps W Q K z

theorem selector_checked (back : Bool) (j : SynthReader.Selector.Phase Q × Fin (4*Q)) :
    Checked (atSel back j) (steps x i) :=
  checked (SynthReader.Selector.positive P W U C Q (2*Q)) (SynthReader.Selector.row_length W (2*Q) z ops fit back j)

theorem prepare_checked (j : Fin (count Q)) :
    Checked (atPrep (SynthReader.Detector.index j) ops fit) (front x i) :=
  checked (Nat.succ_pos _) ((SynthReader.Detector.before W Q K z ops fit).bound j)

theorem address_checked : Checked (Address.ops x i z) (Address.limit x i) :=
  checked (Nat.succ_pos _) (Address.length x i z)

theorem decision_checked : Checked (Decision.ops x i z) (Decision.limit x i) :=
  checked (Nat.succ_pos _) (Decision.length x i z)

def spentPair (j : SynthReader.Selector.Phase Q × Fin (4*Q)) (t : ℕ) :=
  let f := atSel false j
  let b := atSel true j
  ((parse f (steps x i)).add (parse b (steps x i))).add
    ⟨blockPhysical t f + blockPhysical t b, portWidth P + wires x i, 0⟩

theorem pair_bound (j : SynthReader.Selector.Phase Q × Fin (4*Q)) (t : ℕ) :
    Cost.Bound (spentPair x i z ops fit j t) (pair x i) :=
  ((selector_checked x i z ops fit false j).cost.add
    (selector_checked x i z ops fit true j).cost).add
      ⟨SynthReader.Selector.primitive_bound W (2*Q) z ops fit j.1 j.2 t,le_rfl,le_rfl⟩

variable {t : ℕ} (coin : Coins x.p t)
    (a : Bits (PackedDetector.A x.p)) (b : Bits (PackedDetector.F x.p))

def spentTest (j : Fin (count Q)) :=
  let f := atPrep (SynthReader.Detector.index j) ops fit
  let y := Address.ops x i z
  let d := Decision.ops x i z
  let hw := Shadow.setup P t + (portWidth P + (Loader.width x i+1)) +
    (portWidth P + 1) + Horner.scratch P (2*t) + Wide.extra P
  ((parse f (front x i)).add
    ((parse y (Address.limit x i)).add (parse d (Decision.limit x i)))).add
    ⟨Shadow.setup P t + (blockPhysical t f +
      (blockPhysical t y + (WidePort.machine coin a b).2 + blockPhysical t d)),hw,0⟩

theorem detector_bound (j : Fin (count Q)) :
    Cost.Bound (spentTest x i z ops fit coin a b j) (detector x i t) :=
  ((prepare_checked x i z ops fit j).cost.add
    ((address_checked x i z).cost.add (decision_checked x i z).cost)).add
    ⟨Nat.add_le_add_left (SynthReader.Detector.primitive_bound W Q K z ops fit j coin a b) _,
      WideRead.Board.linked_space W U C Q K t, le_rfl⟩

/-- Any sequence of the billed selector addresses, including repeated
passes. Each detector uses the actual query inputs of its own row. -/
theorem schedule_bound
    (seq : Fin (pairs Q) → SynthReader.Selector.Phase Q × Fin (4*Q))
    (key : Fin (count Q) → Bits (PackedDetector.A P))
    (reply : Fin (count Q) → Bits (PackedDetector.F P)) :
    Cost.Bound
      ((Cost.total (fun j => spentPair x i z ops fit (seq j) t)).add
        (Cost.total (fun j => spentTest x i z ops fit coin (key j) (reply j) j)))
      (schedule x i t) :=
  (Cost.total_bound (a:=fun j => spentPair x i z ops fit (seq j) t)
    (fun _ => pair_bound ..)).add
      (Cost.total_bound (a:=fun j => spentTest x i z ops fit coin (key j) (reply j) j)
        (fun _ => detector_bound ..))
end

end
variable {N D : ℕ → ℕ} {X : ℕ → Input}

/-- Costs of each binary row, including the sizes of the actual words.
The smaller address and decision limits agree with the direct readers. -/
theorem rows_poly (h : Stable N X) :
    (Cost.Polynomial fun i => selector (X i) (N i)) ∧
    (Cost.Polynomial fun i => prepare (X i) (N i)) ∧
    (Cost.Polynomial fun i => address (X i) (N i)) ∧
    (Cost.Polynomial fun i => decision (X i) (N i)) := by
  have hp : Poly fun i => portWidth (X i).p := Param.port.poly h
  have hw : Poly fun i => wires (X i) (N i) := ((Expr.selector (2*Expr.q)).good h).value
  have ht : Poly fun i => steps (X i) (N i) := (Expr.sweep.good h).value
  have w := Loader.width_poly h
  have g : Poly fun i => front (X i) (N i) := (Expr.ops.good h).value
  have a : Poly fun i => Address.limit (X i) (N i) :=
    (Poly.const 78).mul (Expr.costA.good h).value
  have d : Poly fun i => Decision.limit (X i) (N i) :=
    (Poly.const 78).mul (Expr.costC.good h).value
  exact ⟨parser_poly hp hw ht,parser_poly hp w g,parser_poly hp w a,parser_poly hp w d⟩

theorem physical_poly (h : Stable N X) (hd : Poly D) :
    (Cost.Polynomial fun i => pair (X i) (N i)) ∧
    (Cost.Polynomial fun i => detector (X i) (N i) (D i)) := by
  have hp : Poly fun i => portWidth (X i).p := Param.port.poly h
  have hw : Poly fun i => wires (X i) (N i) := ((Expr.selector (2*Expr.q)).good h).value
  have ht : Poly fun i => steps (X i) (N i) := (Expr.sweep.good h).value
  have row : Poly fun i => rowBits (X i).p :=
    (((Poly.const 512).mul h.n).add (Poly.const 1025)).of_le
      (fun i => (MatrixOracle.BitContract.row_length (X i).p).le)
  have room : Poly fun i => Expr.K (X i) (N i) := by
    simp_rw [← Expr.reserve_eq]
    exact (Expr.reserve.good h).value
  obtain ⟨dt,ds,_⟩ := WideRead.Board.varying (P:=fun i => (X i).p)
    h.users.value h.caps.value h.work.value h.depth.value room hd h.out h.seed h.salt
    row (Param.hash.poly h) (Param.latch.poly h) (Param.reply.poly h) (Param.addr.poly h)
  obtain ⟨sel,pr,a,d⟩ := rows_poly h
  refine ⟨?_,?_⟩
  · unfold pair
    exact (sel.add sel).add ⟨(Poly.const 2).mul (ht.add (Poly.const 1)),hp.add hw,Poly.const 0⟩
  · unfold detector
    exact (pr.add (a.add d)).add ⟨dt,ds,Poly.const 0⟩

theorem output_eq (x : Input) (i t : ℕ) : (schedule x i t).output = output x i := by
  simp only [output,schedule,Cost.add,Cost.repeatRows,detector]

theorem polynomial (h : Stable N X) (hd : Poly D) :
    (Poly fun i => time (X i) (N i) (D i)) ∧
    (Poly fun i => space (X i) (N i) (D i)) ∧
    (Poly fun i => output (X i) (N i)) := by
  have q : Poly fun i => (X i).q (N i) := h.depth.value
  have freq := ((Poly.const 1).add ((Poly.const 8).mul q)).mul ((Poly.const 4).mul q)
  have tests := (q.add q).add (Poly.const 1)
  obtain ⟨a,b⟩ := physical_poly h hd
  have r : Cost.Polynomial fun i => schedule (X i) (N i) (D i) :=
    (a.repeatRows freq).add (b.repeatRows tests)
  exact ⟨r.time,r.space,r.output.of_le (fun i => (output_eq (X i) (N i) (D i)).ge)⟩

end DiagonalRows
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
