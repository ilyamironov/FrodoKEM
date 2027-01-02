import MonitorScale

/-! End-to-end execution once the five lists have been printed and parsed.
The source and profile scale includes the length of a single instruction
body. It does not include the printer clock, the number of compiled gates,
the compiled work width or the size of the coefficient bank. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open PublicGen
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {q w t m i : ℕ}

open AddressWire.Binary (Listing instructions)

private theorem one_pass (l : Listing p w) (hp : 1 ≤ m) (hh : portWidth p ≤ m)
    (hn : instructions l ≤ 147000000000*m^12) (hcount : l.probes.length ≤ 2*m)
    (ht : t ≤ 198*m^4)
    (hc : ((AddressWire.interpret AddressWire.run l).compile q).program.calls ≤ 66*m^3) :
    AddressWire.passFee t l ≤ 17100000000000*m^13 := by
  have hs := (evaluation_bound p hp hh ht).2
  have h1 := Nat.pow_le_pow_right hp (show 1 ≤ 13 by decide)
  have h10 := Nat.pow_le_pow_right hp (show 10 ≤ 13 by decide)
  simp only [pow_one] at h1
  have loc := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn)
    (show localRate (portWidth p) ≤ 29*m by unfold localRate; omega)
  have calls := Nat.mul_le_mul hc hs
  refine (AddressWire.split_pass l t q).trans ?_
  rw [show 4*(147000000000*m^12)*(29*m) = 17052000000000*m^13 by ring] at loc
  rw [show 66*m^3*(8713*m^7) = 575058*m^10 by ring] at calls
  omega

private theorem all_passes (l : Listing p w) (hp : 1 ≤ m) (hh : portWidth p ≤ m)
    (hw : w ≤ 70356342*m^10) (ht : t ≤ 198*m^4) (hi : i ≤ m)
    (h : AddressWire.passFee t l ≤ 17100000000000*m^13) :
    seedBits t (bits p) + AddressWire.fee t i l ≤ 52000000000000*m^14 := by
  have hs := (evaluation_bound p hp hh ht).1
  have h1 := Nat.pow_le_pow_right hp (show 1 ≤ 10 by decide)
  have h5 := Nat.pow_le_pow_right hp (show 5 ≤ 14 by decide)
  have h11 := Nat.pow_le_pow_right hp (show 11 ≤ 14 by decide)
  simp only [pow_one] at h1
  have he : AddressWire.extra p ≤ m := by unfold AddressWire.extra; unfold portWidth at hh; omega
  have reflect : AddressWire.reflection p w ≤ 423000000*m^10 := by
    apply (elementary 0 _ false).1.trans
    unfold flagRate AddressWire.width
    omega
  have runs := Nat.mul_le_mul (show 2*i+1 ≤ 3*m by omega) h
  have inv := Nat.mul_le_mul hi
    (show (phaseSequence false).length + AddressWire.reflection p w ≤ 424000000*m^10 by
      rw [show (phaseSequence false).length = 6 by rfl]; omega)
  rw [show 3*m*(17100000000000*m^13) = 51300000000000*m^14 by ring] at runs
  rw [show m*(424000000*m^10) = 424000000*m^11 by ring] at inv
  unfold AddressWire.fee
  omega

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (b : Engine a sz)
    (j : ℕ) (z : Packet p (U j) (C j))
local notation "Q" => a.uniform.time j
local notation "L" => List.length (b.code j z)
local notation "cb" => Program.calls (AddressWire.run (b.code j z))
local notation "ls" => listing a sz b j z
local notation "d" => placeWidth a sz j

theorem execution (m r i : ℕ) (cov : Expr.Covers (ofFamily a sz) j m)
    (hl : L ≤ m) (hr : r ≤ m) (hi : i ≤ r) :
    let t := capacity Q (U j) cb r
    let w := d + 1
    t ≤ 198*m^4 ∧
      seedBits t (bits p) ≤ 396*m^5 ∧
      seedBits t (bits p) + AddressWire.fee t i ls ≤ 52000000000000*m^14 ∧
      Storage.bits (AddressWire.Space p w) + (portWidth p+1) + Horner.scratch p (2*t) +
        seedBits t (bits p) + (2*(Q+Q)+2+(portWidth p + AddressWire.width p w)) ≤ 141000000*m^10 := by
  intro t w
  have hp := cov.pos
  have hh : portWidth p ≤ m := cov.param .port
  have hq : Q ≤ m := cov.clock
  have hu₀ : U j ≤ m := cov.users
  have hw := Detector.width_bound a sz j m cov
  have hn := (instructions_le a sz b j z m cov).trans (gates_bound hp hl)
  have hc₀ := (AddressWire.count_le (b.code j z)).trans hl
  have ht : t ≤ 198*m^4 := capacity_bound hp hq hu₀ hc₀ hr
  have hc : ((AddressWire.interpret AddressWire.run ls).compile (Q+Q)).program.calls ≤ 66*m^3 := by
    have count := private_reads a sz b j z (Q+Q)
    rw [(AddressWire.Budget.packet (printers a sz b) j z).1] at count
    exact count.le.trans (pass_calls hp hq hu₀ hc₀)
  have count : (ls).probes.length = Q+Q := (image a sz b j z).count
  have burn := one_pass ls hp hh hn (by omega) ht hc
  exact ⟨ht,(evaluation_bound p hp hh ht).1,
    all_passes ls hp hh hw ht (hi.trans hr) burn,
    (Nat.add_le_add_right (AddressWire.charged (ls).boot t).2 _).trans
      (storage_bound p hp hh ht hw hq)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
