import FreePoly
import FreeWidthIndexed
import MatRowAddress

/-! Reprice private reads by reversible Horner evaluation. The matrix row
cache and coefficient bank are filled once and reused in reverse passes.
Shared reads and the remaining local unitaries retain explicit tariffs.
The synthesis cost of the local unitaries is a separate obligation. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Primitive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def depth (u q r : ℕ) :=
  (2*r+1)*((1+8*q)*(4*q)*(4*u+10)+(8*q+2)*(2*u+2))

def rate (p : Profile) (u q r : ℕ) := queryWork (depth u q r) (bits p)

def setup (p : Profile) (u q r : ℕ) :=
  u*p.n*rowPrice p + Shadow.setup p (depth u q r)

def passPrice (p : Profile) (w u c q v x y : ℕ) :=
  scriptPrice q
    ((4*u+10)*v+(16*q+10)*x+
      (Coherent.Synth.blocks p w q +
        WidePort.Sparse.Held.moves q (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) +
        2*u+6)*y)
    ((2*u+2)*v+(WideRead.Board.operations p w u c q+5-(2*u+2))*y) y

def charge (p : Profile) (w u c q r x y : ℕ) :=
  setup p u q r + ((2*r+1)*passPrice p w u c q (rate p u q r) x y + 2*r*y)

def bankBits (p : Profile) (u q r : ℕ) :=
  addressBits p + (u*(p.n*(p.n*p.d)) + seedBits (depth u q r) (bits p))

def space (p : Profile) (w u c q r : ℕ) :=
  (bankBits p u q r + indexedJointBits p w u c q (SynthField.need p w)
    (WideRead.Board.reserve p w u c q)) + ((bits p)^3+1) + Horner.scratch p (2*depth u q r)

section
variable {p : Profile} {w u c q r : ℕ} {I : Type} [Fintype I]

/-- Every seed string has exactly one coefficient vector and vice versa. -/
def seed (p : Profile) (u q r : ℕ) :
    Bits (seedBits (depth u q r) (bits p)) ≃ Coins p (depth u q r) :=
  Wire.coefficients p _

theorem startup (A : Oracle p) (pk : Fin u → Pub p) (q r : ℕ) :
    (MatrixOracle.Port.fill A pk).perm (MatrixOracle.Port.blank p,MatrixOracle.empty p u) =
      (MatrixOracle.Port.blank p,MatrixOracle.registered A pk) ∧
    (MatrixOracle.Port.fill A pk).aux = 0 ∧
    (MatrixOracle.Port.fill A pk).gates + (seedBits (depth u q r) (bits p) + ((bits p)^3+1)) =
      setup p u q r := by
  obtain ⟨time,room⟩ := MatrixOracle.Port.fill_cost A pk
  exact ⟨MatrixOracle.Port.fill_clean A pk,Nat.eq_zero_of_le_zero room,
    congrArg (fun a => a + Shadow.setup p (depth u q r)) time⟩

theorem measured (u q r : ℕ) (coin : Coins p (depth u q r))
    (a : Figure5QuantumCPA.Addr p) (b : Bits (p.secBytes*8)) :
    let run := WidePort.machine coin (privateAddr p a) b
    run.1 = (QROM.wordXor b (privateCode p (PrivateCoins.eval coin a)),0) ∧
    run.2 ≤ rate p u q r ∧ Horner.scratch p (2*depth u q r) ≤ rate p u q r := by
  intro run
  have cost := hash_cost p (depth u q r)
  obtain ⟨good,count⟩ := WidePort.measured coin (privateAddr p a) b
  rw [WidePort.answer_ok] at good
  exact ⟨good,count.trans_le cost,(Horner.scratch_bound _ _).trans
    (by unfold rate; omega)⟩

theorem private_work (u q r : ℕ) (coin : Coins p (depth u q r))
    (a : Fin (depth u q r) → Figure5QuantumCPA.Addr p)
    (b : Fin (depth u q r) → Bits (p.secBytes*8)) :
    (∑ i, (WidePort.machine coin (privateAddr p (a i)) (b i)).2) ≤
      depth u q r * rate p u q r := by
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => (measured u q r coin (a i) (b i)).2.1)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem charge_le (p : Profile) (w u c q r x y : ℕ) {cost : ℕ}
    (le : cost ≤ passPrice p w u c q (rate p u q r) x y) :
    setup p u q r + ((2*r+1)*cost + 2*r*y) ≤ charge p w u c q r x y :=
  Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _) _

/-- Lowering a private read charges it as one fixed unitary. Remove precisely
those fixed-unitary fees when inserting the private implementation's price. -/
theorem repriced (m : Wire.OracleMonitor p I) (h : Tape p) (r v x y : ℕ) :
    let t := (2*r+1)*m.program.calls
    ((m.atTape h).execute r).charge x y + t*v - t*y =
      (2*r+1)*m.program.weighted v x y + 2*r*y := by
  intro t
  rw [Shared.Monitor.execute,Shared.Circuit.amplify_cost]
  change (2*r+1)*(m.program.lower h).charge x y + 2*r*y + t*v - t*y = _
  rw [Program.weighted_lower]
  have h₀ := congrArg (fun k => (2*r+1)*k) (FreeDetect.weighted m.program v x y)
  rw [Nat.mul_add (2*r+1) (m.program.weighted v x y),Nat.mul_add (2*r+1) (m.program.calls*v),← Nat.mul_assoc (2*r+1) m.program.calls,
      ← Nat.mul_assoc (2*r+1) m.program.calls] at h₀
  unfold t
  omega

theorem monitor_bound (w u c q r x y : ℕ) (m : Wire.OracleMonitor p I) (h : Tape p)
    (calls : m.program.calls = (1+8*q)*(4*q)*(4*u+10)+(8*q+2)*(2*u+2))
    (le : m.program.weighted (rate p u q r) x y ≤ passPrice p w u c q (rate p u q r) x y) :
    setup p u q r + (((m.atTape h).execute r).charge x y +
      depth u q r * rate p u q r - depth u q r * y) ≤ charge p w u c q r x y := by
  have eq := repriced m h r (rate p u q r) x y
  rw [calls] at eq
  exact (congrArg (fun d => setup p u q r + d) eq).trans_le (charge_le p w u c q r x y le)

theorem bank_width (p : Profile) (u q r : ℕ) :
    Storage.bits (MatrixOracle.Port.Addr p × (Fin u → Matrix p) × Coins p (depth u q r)) ≤
      bankBits p u q r :=
  Coherent.Synth.product (Coherent.Synth.bits_size _)
    (Coherent.Synth.product ((Storage.encoding _ _).mp ⟨(encodeCache p u).toEmbedding⟩)
      ((Storage.encoding _ _).mp ⟨(seed p u q r).symm.toEmbedding⟩))

theorem space_le (p : Profile) (w u c q r : ℕ)
    (bound : Storage.bits I ≤ indexedJointBits p w u c q (SynthField.need p w)
      (WideRead.Board.reserve p w u c q)) :
    Storage.bits ((MatrixOracle.Port.Addr p × (Fin u → Matrix p) × Coins p (depth u q r)) × I) +
      ((bits p)^3+1) + Horner.scratch p (2*depth u q r) ≤ space p w u c q r :=
  Nat.add_le_add_right (Nat.add_le_add_right (Coherent.Synth.product (bank_width p u q r) bound) _) _
end

section
variable {P : ℕ → Profile} {W U C Q R X Y : ℕ → ℕ}
    (hw : Poly W) (hu : Poly U) (hc : Poly C) (hq : Poly Q)
    (hr : Poly R) (hx : Poly X) (hy : Poly Y)
    (hn : Poly fun i => (P i).n) (hd : Poly fun i => (P i).d)
    (hs : Poly fun i => 8*(P i).seedSEBytes) (hf : Poly fun i => 8*(P i).secBytes)
    (hz : Poly fun i => 8*(P i).saltBytes)

include hu hq hr in
theorem depth_poly : Poly (fun i => depth (U i) (Q i) (R i)) :=
  (((Poly.const 2).mul hr).add (Poly.const 1)).mul (private_poly hu hq)

include hw hu hc hq hr hx hy hn hd hs hf hz in
theorem polynomial :
    Poly (fun i => charge (P i) (W i) (U i) (C i) (Q i) (R i) (X i) (Y i)) ∧
    Poly (fun i => space (P i) (W i) (U i) (C i) (Q i) (R i)) ∧
    Poly (fun i => seedBits (depth (U i) (Q i) (R i)) (bits (P i))) ∧
    Poly (fun i => rate (P i) (U i) (Q i) (R i)) ∧
    Poly (fun i => depth (U i) (Q i) (R i) * rate (P i) (U i) (Q i) (R i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have passes := (two.mul hr).add one
  have depthP := depth_poly hu hq hr
  have hp := (Packed.Tick.profile_lengths hn hd hs hf hz).1
  have addr : Poly (fun i => bits (P i)) := hp.of_le (by
    intro i
    unfold portWidth
    omega)
  obtain ⟨hash,seedP⟩ := finite_coins depthP addr
  have rowAddr := (Poly.const (8*16)).add hn
  have row := (two.mul rowAddr).add one
  have tensor := (addr.pow 3).add one
  have startupP := ((hu.mul hn).mul row).add (seedP.add tensor)
  have pass := price_poly hw hu hc hq hash hx hy hn hd hs hf hz
  have elapsed := startupP.add ((passes.mul pass).add ((two.mul hr).mul hy))
  have bank := rowAddr.add ((hu.mul (hn.mul (hn.mul hd))).add seedP)
  have joint := (indexed_polynomial hw hu hc hq hn hd hs hf hz).2
  have temp : Poly (fun i => Horner.scratch (P i) (2*depth (U i) (Q i) (R i))) := by
    apply hash.of_le
    intro i
    refine (Horner.scratch_bound _ _).trans ?_
    have cost := hash_cost (P i) (depth (U i) (Q i) (R i))
    omega
  exact ⟨elapsed,((bank.add joint).add tensor).add temp,seedP,hash,depthP.mul hash⟩

end
end
end Frodo.Security.SeedOnly.UniformGate.Free.Primitive
