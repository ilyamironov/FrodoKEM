import MatScheduleGame

/-! Runtime accounting for a size-indexed selection of schedules. The
three clocks bound the selected machines only at the chosen input size.
The cache flag may also vary with that size. This result does not assert
a uniform way to choose a machine from the family. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind UniformCircuit
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open MatrixOracle (rowPrice)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7500

theorem diagonal_time {p : Profile} {U W C V : ℕ → ℕ}
    (sz : Sizes U C) (a : Source.Family p U W) (f : ℕ → MatrixOracle.Schedule p U C V)
    (h : Poly (fun n => (f n).uniform.time n)) (hw : Poly V)
    (hg : Poly (fun n => (f n).widthGen.time n))
    (hb : Poly (fun n => (f n).boundGen.time n))
    (L : ℕ → ℕ) (hl : Poly (fun n => 2^L n)) :
    Poly (fun n => MatrixOracle.time sz a (f n) L n) := by
  obtain ⟨hu,hc⟩ := sz.polynomial
  have rows : Poly (fun n => (f n).rowCalls n) :=
    (hu.mul (Poly.const p.n)).of_le fun n => by
      unfold MatrixOracle.Schedule.rowCalls
      split <;> omega
  have input : Poly (fun n => (f n).inputLen n) := by
    unfold MatrixOracle.Schedule.inputLen
    apply Poly.add (inputSize_poly p hu hc)
    exact (hu.mul (Poly.const (p.n*(p.n*p.d)))).of_le fun n => by split <;> omega
  have slots : Poly (fun n => slot p (V n) ((f n).uniform.time n)) :=
    (((Poly.const _).add ((Poly.const 3).mul (hw.add (Poly.const 1)))).add
      (Poly.const 5)).add (h.add (Poly.const 1))
  have front : Poly (fun n => (f n).frontend n) :=
    ((((((((h.add hg).add hb).add input).add (hu.mul hc)).add (drawBits_poly p hu hc)).add
      (h.mul ((Poly.const 4).mul slots))).add (Poly.const ((bits p)^3))).add
      (Poly.const 1)).add (rows.mul (Poly.const (rowPrice p)))
  have nbits : Poly L := hl.of_le fun _ => Nat.lt_two_pow_self.le
  have sweeps := (Poly.const 2).mul hl
  have passes : Poly (fun n => pass ((f n).uniform.time n)) :=
    ((Poly.const 10).mul h).add (Poly.const 7)
  have q : Poly (fun n => (f n).bound n (L n)) :=
    (sweeps.sub (g:=fun _ => 1)).mul passes
  obtain ⟨hash,seed⟩ := finite_coins q (Poly.const (bits p))
  have unit := rate_poly p (probes_poly a) hw
  have prep := (((front.add nbits).add seed).add unit)
  have gen := (sz.users.polynomial.add sz.caps.polynomial).add a.boundGen.polynomial
  exact (gen.add (windowTicks_poly (probes_poly a))).add
    (prep.add ((q.add sweeps).mul (unit.add hash)))

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch
