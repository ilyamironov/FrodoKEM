import FreeBody
import FreePrimitive
import SynthScanApplied
import SynthRecords

/-! Component bounds for one public selection. A packet supplies the public
keys and cached matrices. Charge setup of the private coefficients once,
then charge each private read at reversible Horner cost. The tariff x is
per shared expansion, y is per remaining fixed program operation and g is
per charged primitive. Probe arithmetic and the selected write are explicit
surcharges. Coherent control and routing still have the abstract tariff. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.SelectCost
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout Physical
open Coherent Coherent.Synth
open FreeDetect (Port)
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _

def readGates (p : Profile) (t : ℕ) :=
  2*QuantumLimitedBitCost.reversibleGates (Figure5LimitedEncoding.basis p) (2*t) + p.secBytes*8

def probeBound (p : Profile) (u q x g : ℕ) :=
  SynthScan.probeTime p.n p.d (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) u
    (2*(q+q)+2) (addressWidth p) x g

def time (p : Profile) (w u q t x y g : ℕ) :=
  Shadow.setup p t*g + (4*u*(queryWork t (bits p)*g) + (6*(2*(q+q)+2)+5+2*u+2)*y) +
    2*probeBound p u q x g + (BitRecord.gateBound (entryWidth p w)+1)*g

def scanSpace (p : Profile) (u q : ℕ) :=
  SynthScan.space p.n p.d (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) u
    (2*(q+q)+2) (addressWidth p)

/-- Conservative simultaneous allowance, including separate scan buffers
even where the logical program already provides the corresponding wires. -/
def space (p : Profile) (w u q k l n t : ℕ) :=
  (seedBits t (bits p) + (portWidth p+n+boardBits p w u q k l)) +
    ((bits p)^3+1) + queryWork t (bits p) + scanSpace p u q

variable {p : Profile} {t : ℕ}

/-- All seed bitstrings, including zero coefficients. -/
def seed (p : Profile) (t : ℕ) : Bits (seedBits t (bits p)) ≃ Coins p t :=
  Wire.coefficients p t

theorem measured (coin : Coins p t) (a : Figure5QuantumCPA.Addr p) (b : Bits (p.secBytes*8)) :
    let run := WidePort.machine coin (privateAddr p a) b
    run.1 = (QROM.wordXor b (privateCode p (PrivateCoins.eval coin a)),0) ∧
    run.2 = readGates p t ∧ run.2 ≤ queryWork t (bits p) := by
  intro run
  obtain ⟨good,count⟩ := WidePort.measured coin (privateAddr p a) b
  rw [WidePort.answer_ok] at good
  exact ⟨good,count,count.trans_le (hash_cost p t)⟩

theorem private_work (u : ℕ) (coin : Coins p t)
    (a : Fin (4*u) → Figure5QuantumCPA.Addr p) (b : Fin (4*u) → Bits (p.secBytes*8)) :
    (∑ i, (WidePort.machine coin (privateAddr p (a i)) (b i)).2) = 4*u * readGates p t := by
  refine (Finset.sum_congr (s₁:=Finset.univ) rfl
    (fun i _ => (measured coin (a i) (b i)).2.1)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

/-- The logical board, actual coefficient type and Horner scratch, plus
the scanner's input bits, temporary wires and arithmetic workspace. -/
theorem space_le (p : Profile) (w u q k l n t : ℕ) :
    Storage.bits (Coins p t × Register p n × Aux p u × Port p × Hardware p w u q k l) +
      ((bits p)^3+1) + Horner.scratch p (2*t) +
      (u*(MatrixOracle.Cached.copyWidth p+8*p.secBytes+1) + Arithmetic.bodyBits p + 8*p.saltBytes +
        Fintype.card (TableBits (2*(q+q)+2) (addressWidth p) (8*p.seedSEBytes)) +
        Fintype.card (Val (addressWidth p)) + SynthScan.buffers p u (2*(q+q)+2)) ≤
      space p w u q k l n t := by
  have tmp : Horner.scratch p (2*t) ≤ queryWork t (bits p) := by
    refine (Horner.scratch_bound _ _).trans ?_
    have cost := hash_cost p t
    omega
  have coeff : Storage.bits (Coins p t) ≤ seedBits t (bits p) :=
    (Storage.encoding _ _).mp ⟨(seed p t).symm.toEmbedding⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
    (product coeff (product (UniformGate.width p n) (board_width p w u q k l))) _) tmp)
    (SynthScan.space_limit p u _ _)

section
variable {P : ℕ → Profile} {W U C Q T X Y G : ℕ → ℕ}
    (hw : Poly W) (hu : Poly U) (hc : Poly C) (hq : Poly Q) (ht : Poly T)
    (hx : Poly X) (hy : Poly Y) (hg : Poly G)
    (hn : Poly fun i => (P i).n) (hd : Poly fun i => (P i).d)
    (hs : Poly fun i => 8*(P i).seedSEBytes) (hf : Poly fun i => 8*(P i).secBytes)
    (hz : Poly fun i => 8*(P i).saltBytes)
local notation "need" => (fun i => SynthField.need (P i) (W i))
local notation "tail" => (fun i => WideRead.Board.reserve (P i) (W i) (U i) (C i) (Q i))
local notation "size" => (fun i => Packed.Tick.Sweep.wires (P i) (W i) (U i) (C i) (Q i) (2*Q i))

include hw hu hc hq ht hx hy hg hn hd hs hf hz in
theorem polynomial :
    Poly (fun i => time (P i) (W i) (U i) (Q i) (T i) (X i) (Y i) (G i)) ∧
    Poly (fun i => space (P i) (W i) (U i) (Q i) (need i) (tail i) (size i) (T i)) ∧
    Poly (fun i => seedBits (T i) (bits (P i))) ∧
    Poly (fun i => 4*U i * readGates (P i) (T i)) ∧
    Poly (fun i => 4*(2*(Q i+Q i)+2)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have four := Poly.const 4
  obtain ⟨hp,_,_,he⟩ := Packed.Tick.profile_lengths hn hd hs hf hz
  have addr : Poly (fun i => bits (P i)) := hp.of_le (by
    intro i
    unfold portWidth
    omega)
  have hE : Poly (fun i => Physical.entryWidth (P i) (W i)) := by
    simp only [Physical.entryWidth,Pulse.Payload.frame_bits]
    exact one.add ((one.add (((hp.add hs).add (hw.add one)).add (one.add he))).add hf)
  obtain ⟨hash,seedP⟩ := finite_coins ht addr
  have tensor := (addr.pow 3).add one
  have count := (two.mul (hq.add hq)).add two
  have board := (indexed_polynomial hw hu hc hq hn hd hs hf hz).1
  have room := (SynthScan.polynomial hn hd hs hf hz hu count he hx hg).2
  have width := (((seedP.add board).add tensor).add hash).add room
  have probe := SynthScan.probe_polynomial hn hd hs hf hz hu count he hx hg
  have record := (SynthField.record_poly hE).add one
  have ops := ((((Poly.const 6).mul count).add (Poly.const 5)).add (two.mul hu)).add two
  have body := ((four.mul hu).mul (hash.mul hg)).add (ops.mul hy)
  have elapsed := ((((seedP.add tensor).mul hg).add body).add (two.mul probe)).add (record.mul hg)
  exact ⟨elapsed,width,seedP,(four.mul hu).mul (hash.of_le fun i => hash_cost (P i) (T i)),
    four.mul count⟩
end

end
end Frodo.Security.SeedOnly.UniformGate.Free.SelectCost
