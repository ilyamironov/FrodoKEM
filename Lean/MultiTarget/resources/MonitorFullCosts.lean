import MonitorCertificate
import UniformExecution

/-! Include all three unary setup counters and the amplification window
search, as well as one bit of time and storage for each bit of the
uniform iteration index. The bounds still use the same measured printer,
parser, seed length and compiled listing. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire SHAKEMatrix
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 310000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (b : Engine a sz)
    (j : ℕ)
local notation "Q" => a.uniform.time j
local notation "w" => placeWidth a sz j
local notation "wg" => placeWidth_gen a sz
local notation "driver" => printers a sz b
local notation "g" => AddressWire.Budget.g driver j
local notation "steps" => UniformGate.probes a
local notation "q₀" => paddedCalls a sz b j

structure Counters (M : ℕ) : Prop where
  uTime : sz.users.time j ≤ M
  cTime : sz.caps.time j ≤ M
  qTime : a.boundGen.time j ≤ M
  uStates : sz.users.machine.states ≤ M
  cStates : sz.caps.machine.states ≤ M
  qStates : a.boundGen.machine.states ≤ M

def fullTime (l : ℕ → ℕ) (n : ℕ) := setupTime sz a n + l n +
  time a sz b (fun i => 2^(l i)-1) n
def fullSpace (l : ℕ → ℕ) (n : ℕ) := setupSpace sz a n + l n +
  space a sz b (fun i => 2^(l i)-1) n

theorem full_poly (l : ℕ → ℕ) (h : Poly fun i => 2^(l i)) :
    Poly (fullTime a sz b l) ∧ Poly (fullSpace a sz b l) := by
  have hl : Poly l := h.of_le fun _ => Nat.lt_two_pow_self.le
  have hr : Poly (fun i => 2^(l i)-1) := h.of_le fun _ => Nat.sub_le _ _
  obtain ⟨ht,hs⟩ := polynomial a sz b _ hr
  have z := Poly.const 0
  have tg := (sz.users.polynomial.add sz.caps.polynomial).add a.boundGen.polynomial
  have sg := ((sz.users.space_poly z).add (sz.caps.space_poly z)).add (a.boundGen.space_poly z)
  exact ⟨(((tg.add (windowTicks_poly (probes_poly a))).add hl).add ht),
    (((sg.add (windowSpace_poly (probes_poly a))).add hl).add hs)⟩

theorem full_modes :
    (Poly (fullTime a sz b (fun _ => 0)) ∧ Poly (fullSpace a sz b (fun _ => 0))) ∧
    (Poly (fullTime a sz b (fun i => logWindow (steps i))) ∧
     Poly (fullSpace a sz b (fun i => logWindow (steps i)))) :=
  ⟨full_poly a sz b _ (Poly.const (2^0)),full_poly a sz b _ (window_poly (probes_poly a))⟩

theorem full_bounds (l : ℕ → ℕ) (M : ℕ)
    (covers : AddressWire.Budget.Covers driver wg steps (fun i => 2^(l i)-1) j M)
    (extra : Counters a sz j M) :
    fullTime a sz b l j ≤ 6516*M^7 ∧ fullSpace a sz b l j ≤ 1004*M^5 := by
  obtain ⟨ht,hs⟩ := explicit_bounds a sz b j _ M covers
  have hp := covers.pos
  have hi := covers.index
  have hq := covers.probes
  have hl : l j ≤ M := by
    have h : l j < 2^(l j) := Nat.lt_two_pow_self
    have le : 2^(l j)-1 ≤ M := covers.rounds
    omega
  have hm2 := Nat.pow_le_pow_right hp (show 1 ≤ 2 by decide)
  have hm5 := Nat.pow_le_pow_right hp (show 1 ≤ 5 by decide)
  have hm7 := Nat.pow_le_pow_right hp (show 2 ≤ 7 by decide)
  simp only [pow_one] at hm2 hm5
  have hwin := Nat.mul_le_mul (show 2*steps j+2 ≤ 4*M by omega)
      (show 16*steps j+12 ≤ 28*M by omega)
  rw [show 4*M*(28*M) = 112*M^2 by ring] at hwin
  rcases extra with ⟨ut,ct,qt,us,cs,qs⟩
  constructor
  · unfold fullTime setupTime windowTicks windowSpace
    omega
  · unfold fullSpace setupSpace windowSpace Uniform.space UniformCircuit.Machine.space
    rw [show symbolWidth Bool = 1 by decide]
    omega

theorem full_certificate (k : ExecutesBody a sz b) (base : Ietf.Primitives)
    (ell : ℕ → ℕ) (mode : Public.Mode) (window : Meter.draws mode = 2^(ell j))
    (M : ℕ) (covers : AddressWire.Budget.Covers driver wg steps (fun n => 2^(ell n)-1) j M)
    (extra : Counters a sz j M) :
    let n := Program.total mode q₀
    let t := UniformGate.probes a j
    MatrixOracle.Monitor.Corresponds a (fun _ : Unit => base) j (build a sz b j) ∧
    (∀ side, bitBranch a sz b j base q₀ (ell j) mode side =
      publicCPABranch base (a.strategy j) (C j) Q Q Q (a.fit j) mode side) ∧
    ∀ (z : Packet p (U j) (C j)) (prefixLen : ℕ), prefixLen ≤ g →
    ∀ i : Fin (2^(ell j)), ∃ cost,
      AddressWire.Binary.Paid.read p w g (AddressWire.Budget.output driver j z) =
        some (listing a sz b j z,cost) ∧
      (2*i.val+1)*(parsed a sz b j z AddressWire.run).program.calls ≤ n ∧
      (∀ coin : Coins p n, ∀ tape, (parsed a sz b j z (AddressWire.seeded coin)).atTape tape =
        actual a sz b j z coin) ∧
      setupTime sz a j + ell j + (AddressWire.Budget.overhead driver wg j + g + cost.time +
          (seedBits n (bits p) + AddressWire.fee n i.val (listing a sz b j z))) ≤ 6516*M^7 ∧
      setupSpace sz a j + ell j + (AddressWire.Budget.buffers driver wg j +
        ((driver).uniform.withClock.1.machine.run j (MatrixOracle.serial true z) prefixLen).space +
        cost.space + ((Storage.bits (AddressWire.Space p (w+1)) + (portWidth p+1) +
          Horner.scratch p (2*n) + seedBits n (bits p)) +
          (2*t+2 + (portWidth p + AddressWire.width p (w+1))))) ≤ 1004*M^5 := by
  intro n t
  refine ⟨corresponds a sz b j _ (k.correct a sz b j),padded_branch a sz b j base k (ell j) mode window,?_⟩
  intro z prefixLen hp i
  have hi : i.val ≤ 2^(ell j)-1 := by have := i.isLt; omega
  obtain ⟨cost,e,f,ht,hs⟩ := paid a sz b j z (fun n => 2^(ell n)-1) prefixLen i.val hp hi
  obtain ⟨xt,xs⟩ := full_bounds a sz b j ell M covers extra
  have hn : n = AddressWire.depth g (2^(ell j)-1) := padded_depth a sz b j (ell j) mode window
  rw [hn]
  exact ⟨cost,e,f,fun coin => seeded_at_any_tape a sz b j z coin,
    (Nat.add_le_add_left ht _).trans xt,(Nat.add_le_add_left hs _).trans xs⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
