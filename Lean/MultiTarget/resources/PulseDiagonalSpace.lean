import MatScheduleGame

/-! Separate the finite control charge from the rest of the schedule's
space budget. This equality retains the three extra cells charged by
Machine.space, the bank and the private evaluator's workspace. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind UniformCircuit
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open MatrixOracle (addressBits)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7500

variable {p : Profile} {U W C V : ℕ → ℕ}
def states (f : MatrixOracle.Schedule p U C V) :=
  f.uniform.machine.states + f.widthGen.machine.states + f.boundGen.machine.states

def tapeSpace (α : Type) [Fintype α] (n i k : ℕ) :=
  1 + 3*(n+i+3+2*k) + (symbolWidth α+1)*k

theorem tapeSpace_poly (α : Type) [Fintype α] {i k : ℕ → ℕ} (hi : Poly i) (hk : Poly k) :
    Poly (fun n => tapeSpace α n (i n) (k n)) := by
  have pre := ((Poly.size.add hi).add (Poly.const 3)).add ((Poly.const 2).mul hk)
  exact ((Poly.const 1).add ((Poly.const 3).mul pre)).add
    ((Poly.const (symbolWidth α+1)).mul hk)

def dataBank (f : MatrixOracle.Schedule p U C V) (n : ℕ) :=
  tapeSpace (Token p) n (f.inputLen n) (f.uniform.time n) +
  tapeSpace Bool n 0 (f.widthGen.time n) + tapeSpace Bool n 0 (f.boundGen.time n) +
  f.uniform.time n * slot p (V n) (f.uniform.time n) +
  f.inputLen n + drawBits p (U n) (C n) + (bits p)^3 + 1 + f.portBits

theorem bank_eq (f : MatrixOracle.Schedule p U C V) (n : ℕ) :
    f.bank n = states f + dataBank f n := by
  unfold MatrixOracle.Schedule.bank Uniform.space Machine.space states dataBank tapeSpace
  omega

theorem space_eq (sz : Sizes U C) (a : Source.Family p U W) (f : MatrixOracle.Schedule p U C V)
    (L : ℕ → ℕ) (n : ℕ) :
    MatrixOracle.space sz a f L n = states f +
      (setupSpace sz a n + (dataBank f n + L n + seedBits (f.bound n (L n)) (bits p) +
        unitCost p (probes a n) (V n) (f.bound n (L n)))) := by
  unfold MatrixOracle.space MatrixOracle.Schedule.space MatrixOracle.Schedule.memory
  rw [bank_eq]
  omega

theorem states_le (sz : Sizes U C) (a : Source.Family p U W) (f : MatrixOracle.Schedule p U C V)
    (L : ℕ → ℕ) (n : ℕ) :
    states f ≤ MatrixOracle.space sz a f L n :=
  (Nat.le_add_right _ _).trans_eq (space_eq sz a f L n).symm

theorem diagonal_space
    (sz : Sizes U C) (a : Source.Family p U W) (f : ℕ → MatrixOracle.Schedule p U C V)
    (h : Poly (fun n => (f n).uniform.time n)) (hw : Poly V)
    (hg : Poly (fun n => (f n).widthGen.time n))
    (hb : Poly (fun n => (f n).boundGen.time n))
    (L : ℕ → ℕ) (hl : Poly (fun n => 2^L n)) :
    Poly (fun n => MatrixOracle.space sz a (f n) L n - states (f n)) := by
  obtain ⟨hu,hc⟩ := sz.polynomial
  have input : Poly (fun n => (f n).inputLen n) := by
    unfold MatrixOracle.Schedule.inputLen
    apply Poly.add (inputSize_poly p hu hc)
    exact (hu.mul (Poly.const (p.n*(p.n*p.d)))).of_le fun n => by split <;> omega
  have slots : Poly (fun n => slot p (V n) ((f n).uniform.time n)) :=
    (((Poly.const _).add ((Poly.const 3).mul (hw.add (Poly.const 1)))).add
      (Poly.const 5)).add (h.add (Poly.const 1))
  have z := Poly.const 0
  have port : Poly (fun n => (f n).portBits) :=
    (Poly.const (addressBits p)).of_le fun n => by
      unfold MatrixOracle.Schedule.portBits
      split <;> omega
  have bank : Poly (fun n => dataBank (f n) n) :=
    ((((((((tapeSpace_poly (Token p) input h).add (tapeSpace_poly Bool z hg)).add
      (tapeSpace_poly Bool z hb)).add (h.mul slots)).add input).add (drawBits_poly p hu hc)).add
      (Poly.const ((bits p)^3))).add (Poly.const 1)).add port
  have nbits : Poly L := hl.of_le fun _ => Nat.lt_two_pow_self.le
  have sweeps := (Poly.const 2).mul hl
  have passes : Poly (fun n => pass ((f n).uniform.time n)) :=
    ((Poly.const 10).mul h).add (Poly.const 7)
  have q : Poly (fun n => (f n).bound n (L n)) :=
    (sweeps.sub (g:=fun _ => 1)).mul passes
  obtain ⟨hash,seed⟩ := finite_coins q (Poly.const (bits p))
  have unit := rate_poly p (probes_poly a) hw
  have mem := ((sz.users.space_poly z).add (sz.caps.space_poly z)).add (a.boundGen.space_poly z)
  simp only [space_eq,Nat.add_sub_cancel_left]
  exact (mem.add (windowSpace_poly (probes_poly a))).add
    (((bank.add nbits).add seed).add (unit.add hash))

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch
