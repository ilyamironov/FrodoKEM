import SynthRecords
import SynthScanApplied
import SynthQuery
import SynthReadPoly

/-! Aggregate work of the binary readers, shared calls, sparse arithmetic
and selected record instructions. Assign independent inputs to successive
executions, including inverse executions. This is a component account.
It excludes preparation of the directories and coherent control circuitry. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Account
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical
open Figure5LimitedEncoding (bits)
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _

def visits (q r : ℕ) := (2*r+1)*((1+8*q)*(4*q))

theorem calls (q r : ℕ) : visits q r * (16*q+10) = (2*r+1)*total q := by
  simp only [visits,total,Nat.mul_assoc]

def perTick (p : Profile) (w u q t x y : ℕ) :=
  2*x + 2*SynthScan.probeTime p.n p.d (8*p.seedSEBytes) (8*p.secBytes)
    (8*p.saltBytes) u (2*(q+q)+2) (addressWidth p) x y +
    Records.limit u (8*p.secBytes) (bits p) t (entryWidth p w)*y

def time (p : Profile) (w u c q n k t r x y : ℕ) :=
  SynthReader.Bill.tightTime p w u c q n k t r * y + visits q r * perTick p w u q t x y

structure Input (p : Profile) (w u q k l : ℕ) where
  before : Stack p w u q k l
  after : Stack p w u q k l
  dest : Val (addressWidth p) → Bool
  restored : Val (addressWidth p) → Bool

section
variable {p : Profile} {u c t d : ℕ} [LinearOrder (Derive p)] [NeZero u] [NeZero c]
variable (cx : Address (Derive p) (addressWidth p)) (ok : BitRecord.Select.Aligned cx)
    (w q k l : ℕ) (le : d ≤ 2*q) (coin : Coins p t) (T : Table p) (z : Packet p u c)
    (hk : SynthField.need p w ≤ k)
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=w) (u:=u) (4*q)
local notation "work" => probeWork cx w q k l coin T z

def step (x y : ℕ) (v : Input p w u q k l) :=
  (body cx w q k l le coin z ok hk).queries*x +
    (work v.before v.dest + work v.after v.restored)*y +
    Records.spent t w q k hk le z coin v.dest (dec v.before.1)*y

theorem step_le (x y : ℕ) (v : Input p w u q k l) :
    step cx ok w q k l le coin T z hk x y v ≤ perTick p w u q t x y := by
  have split : (body cx w q k l le coin z ok hk).queries =
      2+(scan cx w q k l le coin z hk).queries := by
    rw [body_queries,scan_queries]
    omega
  rw [step,split,Nat.add_mul,Nat.add_assoc (2*x) _ ((work _ _ + work _ _)*y)]
  exact Nat.add_le_add (Nat.add_le_add_left
    (scan_time_pair cx w q k l le coin T z hk v.before v.after v.dest v.restored x y) _)
    (Nat.mul_le_mul_right y (Records.spent_le t w q k hk le z coin _ _))

variable (n : ℕ) (ops : List (Source.Opcode p)) (fit : ops.length ≤ q)
    (r x y : ℕ) (v : Fin (visits q r) → Input p w u q k l)
    (a : Fin (2*r+1) → Fin (SynthReader.Detector.count q) → Fin 4 → Fin (PackedDetector.A p) → Bool)
    (b : Fin (2*r+1) → Fin (SynthReader.Detector.count q) → Fin 4 → Fin (PackedDetector.F p) → Bool)

theorem bounded :
    SynthReader.Bill.amplified w n k z ops fit coin r a b * y +
      (∑ i, step cx ok w q k l le coin T z hk x y (v i)) ≤ time p w u c q n k t r x y := by
  refine Nat.add_le_add (Nat.mul_le_mul_right y
    (SynthReader.Bill.amplified_tight w n k z ops fit coin r a b)) ?_
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => step_le cx ok w q k l le coin T z hk x y (v i))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
end

variable {P : ℕ → Profile} {W U C Q N D R X Y : ℕ → ℕ} [∀ i, NeZero (U i)]
    (hN₀ : ∀ i, N i ≤ 2*Q i) (hw : Poly W) (hu : Poly U) (hc : Poly C) (hq : Poly Q)
    (ht : Poly D) (hr : Poly R) (hx : Poly X) (hy : Poly Y)
    (hn : Poly fun i => (P i).n) (hd : Poly fun i => (P i).d)
    (hs : Poly fun i => 8*(P i).seedSEBytes) (hf : Poly fun i => 8*(P i).secBytes)
    (hz : Poly fun i => 8*(P i).saltBytes)
include hN₀ hw hu hc hq ht hr hx hy hn hd hs hf hz in
theorem polynomial :
    Poly fun i => time (P i) (W i) (U i) (C i) (Q i) (N i) (SynthField.need (P i) (W i))
      (D i) (R i) (X i) (Y i) := by
  obtain ⟨_,_,_,reader,_,scanBound,_,_⟩ :=
    Read.polynomial hN₀ hw hu hc hq ht hr hx hy hn hd hs hf hz
  have one := Poly.const 1
  have two := Poly.const 2
  obtain ⟨hp,_,_,he⟩ := Packed.Tick.profile_lengths hn hd hs hf hz
  have hE : Poly (fun i => Physical.entryWidth (P i) (W i)) := by
    simp only [Physical.entryWidth,Pulse.Payload.frame_bits]
    exact one.add ((one.add (((hp.add hs).add (hw.add one)).add (one.add he))).add hf)
  have addr : Poly (fun i => bits (P i)) := hp.of_le (by
    intro i
    unfold portWidth
    omega)
  have work := ((two.mul hx).add (two.mul scanBound)).add
    ((Records.polynomial hu hf addr ht hE).mul hy)
  have freq := ((two.mul hr).add one).mul ((one.add ((Poly.const 8).mul hq)).mul ((Poly.const 4).mul hq))
  exact (reader.mul hy).add (freq.mul work)

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Account
