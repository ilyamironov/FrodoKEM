import Mathlib.Data.Fintype.BigOperators
import BitContract
import BitGenerator

/-! Discharge the numerical part of the contract using the six actual
finite controls and their runtimes. The input serialization and symbol
widths do not require any additional implementation hypotheses. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.BitContract
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind UniformCircuit BitBudget
open Frodo.KEM (Profile)
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users caps work wires : ℕ → ℕ}

theorem token_width (p : Profile) :
    symbolWidth (Token p) ≤ 23 + 2*portWidth p := by
  apply Nat.clog_le_of_le_pow
  have port : Fintype.card (Header p) ≤ 2^portWidth p := by
    calc
      _ ≤ Fintype.card (Bits (portWidth p)) :=
        Fintype.card_le_of_injective _ (portCode p).injective
      _ = _ := by unfold Bits; rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have tag : Fintype.card Tag ≤ 2^23 := by decide
  change Fintype.card (Tag × Header p × Header p) ≤ _
  rw [Fintype.card_prod,Fintype.card_prod,two_mul,pow_add,pow_add]
  exact Nat.mul_le_mul tag (Nat.mul_le_mul port port)

variable (s : Sizes users caps) (a : Source.Family p users work)
  (b : Schedule p users caps wires)

/-- The same polynomial bounds the number of states and steps for
each source-size, description, width and limit generator. -/
structure Machines (cs : List ℕ) (n : ℕ) : Prop where
  users : Fits s.users n (BitBudget.eval cs (size (caps:=caps) a n))
  capsGen : Fits s.caps n (BitBudget.eval cs (size (caps:=caps) a n))
  sourceClock : Fits a.boundGen n (BitBudget.eval cs (size (caps:=caps) a n))
  emit : Fits b.uniform n (BitBudget.eval cs (size (caps:=caps) a n))
  width : Fits b.widthGen n (BitBudget.eval cs (size (caps:=caps) a n))
  targetClock : Fits b.boundGen n (BitBudget.eval cs (size (caps:=caps) a n))

private theorem triple {x y z m : ℕ} (a : x ≤ m) (b : y ≤ m) (c : z ≤ m) :
    x+y+z ≤ 3*m := by omega

theorem of_machines (cs : List ℕ) (n : ℕ) (h : Machines s a b cs n) :
    Paid s a b (overhead cs) n := by
  let S := size (caps:=caps) a n
  let g := BitBudget.eval cs S
  have hn : n ≤ S := by unfold S size scale; omega
  have d := lengths s a b n 0 (Or.inl rfl)
  have tin : b.inputLen n ≤ S := d.input
  have port : portWidth p ≤ S := d.port
  have step : probes a n ≤ S := d.probes
  have sym := (token_width p).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 port) _)
  have su := ram_le s.users h.users hn (Nat.zero_le _) (bool_width S)
  have sc := ram_le s.caps h.capsGen hn (Nat.zero_le _) (bool_width S)
  have sq := ram_le a.boundGen h.sourceClock hn (Nat.zero_le _) (bool_width S)
  have se := ram_le b.uniform h.emit hn tin sym
  have sw := ram_le b.widthGen h.width hn (Nat.zero_le _) (bool_width S)
  have sb := ram_le b.boundGen h.targetClock hn (Nat.zero_le _) (bool_width S)
  have tm : windowTicks (probes a n) ≤ (2*S+2)*(16*S+12) := by
    unfold windowTicks windowSpace; gcongr
  have sp : windowSpace (probes a n) ≤ (2*S+2)*(16*S+12) := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
    unfold windowSpace; omega
  have setup : setupTime s a n ≤ 3*g + (2*S+2)*(16*S+12) := by
    exact Nat.add_le_add (triple h.users.2 h.capsGen.2 h.sourceClock.2) tm
  have memory : setupSpace s a n ≤ 3*ram S g + (2*S+2)*(16*S+12) :=
    Nat.add_le_add (triple su sc sq) sp
  have emit : b.uniform.time n + b.widthGen.time n + b.boundGen.time n ≤ 3*g :=
    triple h.emit.2 h.width.2 h.targetClock.2
  have storage : b.uniform.space n (b.inputLen n) + b.widthGen.space n 0 +
      b.boundGen.space n 0 ≤ 3*ram S g := triple se sw sb
  have wires_le : wires n ≤ g :=
    (show wires n ≤ b.widthGen.time n by simpa using b.widthGen.length n ()).trans h.width.2
  have clock_le : b.uniform.time n ≤ g := h.emit.2
  unfold Paid
  rw [overhead_eq]
  change Bill.Implementation _ (3*g + (2*S+2)*(16*S+12) + 3*ram S g)
  constructor
  · exact setup.trans (Nat.le_add_right _ _)
  · exact memory.trans (by omega)
  · exact emit.trans (by omega)
  · exact storage.trans (by omega)
  · exact clock_le.trans (by omega)
  · exact wires_le.trans (by omega)

theorem necessary (cs : List ℕ) (n : ℕ) (h : Paid s a b cs n) :
    Machines s a b cs n := by
  have t := h.setup
  have m := h.auxiliary
  have e := h.emit
  have r := h.memory
  dsimp only [actual,setupTime,setupSpace] at t m e r
  constructor
  · apply fits_of_cost _ (a:=0) <;> omega
  · apply fits_of_cost _ (a:=0) <;> omega
  · apply fits_of_cost _ (a:=0) <;> omega
  · apply fits_of_cost _ (a:=b.inputLen n) <;> omega
  · apply fits_of_cost _ (a:=0) <;> omega
  · apply fits_of_cost _ (a:=0) <;> omega

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.BitContract
