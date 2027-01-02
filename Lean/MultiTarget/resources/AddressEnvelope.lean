import AddressPower
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open WidePort.Switch (Lane)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w q : ℕ}

open Simulation UniformCircuit MatrixOracle
open Binary (Listing Printers emit)
namespace Budget
variable {U C W : ℕ → ℕ} {l : ∀ i, Packet p (U i) (C i) → Listing p (W i)}
    (m : Printers (MatrixOracle.Packed.PacketBits p U C) l)
    (wg : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (W n) true))
    (T R : ℕ → ℕ)

/-- A common bound. The three machines are explicit because their
transition tables and clocks cannot be recovered from the bit lengths
of their outputs. -/
structure Covers (i M : ℕ) : Prop where
  pos : 1 ≤ M
  index : i ≤ M
  packet : input p (U i) (C i) ≤ M
  coins : drawBits p (U i) (C i) ≤ M
  users : U i ≤ M
  cap : C i ≤ M
  rows : p.n ≤ M
  address : addressBits p ≤ M
  port : portWidth p ≤ M
  width : W i ≤ M
  probes : T i ≤ M
  rounds : R i ≤ M
  print : g m i ≤ M
  control : m.uniform.withClock.1.machine.states ≤ M
  widthTime : wg.time i ≤ M
  widthStates : wg.machine.states ≤ M
  boundTime : m.uniform.withClock.2.time i ≤ M
  boundStates : m.uniform.withClock.2.machine.states ≤ M

private theorem machine {X : ℕ → Type} {inp : ∀ n, X n → List Bool}
    {out : ∀ n, X n → List Bool} (x : Uniform inp out) {i M b : ℕ}
    (h : 1 ≤ M) (hi : i ≤ M) (hb : b ≤ M) (hs : x.machine.states ≤ M)
    (ht : x.time i ≤ M) : x.space i b ≤ 25*M := by
  unfold Uniform.space Machine.space
  rw [show symbolWidth Bool = 1 by decide]
  omega

theorem bounds {i M : ℕ} (h : Covers m wg T R i M) :
    time m wg T R i ≤ 6400*M^7 ∧ space m wg T R i ≤ 900*M^5 := by
  have h1 := h.pos
  have h2 := Nat.pow_le_pow_right h1 (show 2 ≤ 7 by decide)
  have h3 := Nat.pow_le_pow_right h1 (show 3 ≤ 7 by decide)
  have h5 := Nat.pow_le_pow_right h1 (show 3 ≤ 5 by decide)
  have h6 := Nat.pow_le_pow_right h1 (show 2 ≤ 5 by decide)
  have hm := Nat.pow_le_pow_right h1 (show 1 ≤ 2 by decide)
  simp only [pow_one] at hm
  have hp := h.port
  have hb : bits p ≤ M := by unfold portWidth at hp; omega
  have hc := Nat.pow_le_pow_left hb 3
  have hi := h.packet
  have hd := h.coins
  have ha := h.address
  have he := h.print
  obtain ⟨pt,ps⟩ := kernel_bounds p h1 hp h.width h.probes he h.rounds
  obtain ⟨dt,ds⟩ := parse_bounds p h1 hp h.width he
  constructor
  · have product := Nat.mul_le_mul h.users h.cap
    have rows := Nat.mul_le_mul (Nat.mul_le_mul h.users h.rows)
      (show rowPrice p ≤ 3*M by unfold rowPrice; omega)
    have hw := h.widthTime
    have ht := h.boundTime
    unfold time overhead prep
    ring_nf at rows product
    omega
  · have hw := machine wg h1 h.index (Nat.zero_le _) h.widthStates h.widthTime
    have ht := machine m.uniform.withClock.2 h1 h.index (Nat.zero_le _) h.boundStates h.boundTime
    have hs := machine m.uniform.withClock.1 h1 h.index hi h.control he
    unfold space buffers bank
    omega

end Budget
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
