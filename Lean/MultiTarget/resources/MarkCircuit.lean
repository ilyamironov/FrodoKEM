import MarkCompare
import MarkPredicate
import MarkGateVerified

/-! The elementary bit program for one slot. The circuit is independent
of the values on its inputs, including both oracle replies and old flags. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (Rank anyOf any_eval any_size both either eqBit)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open AddressWire.Install (Moves)
open RowCheck (SlotRow)
variable {p : Profile} {u : ℕ}

def formula (p : Profile) (u : ℕ) := expression (test p) u
def dataBits (p : Profile) (u : ℕ) := u * Fintype.card (Pin p)
def scratchBits (p : Profile) (u : ℕ) := 3*(formula p u).size+2
def width (p : Profile) (u : ℕ) := dataBits p u + scratchBits p u + 1

def emit (p : Profile) (u : ℕ) : List (AddressWire.Instr p (width p u)) :=
  MarkGate.code p (formula p u) (source u) (k:=scratchBits p u) le_rfl

def data (m : Fin u → Input p) : Bits (dataBits p u) :=
  fun k =>
    let ab : Fin u × Fin (Fintype.card (Pin p)) := finProdFinEquiv.symm k
    pins (m ab.1) (Rank.enum _ ab.2)

theorem read_data (m : Fin u → Input p) :
    data m ∘ source u = bundle (pins ∘ m) := by
  funext a
  change data m (source u a) = pins (m a.1) a.2
  unfold data source
  rw [Equiv.symm_apply_apply]
  exact congrArg (pins (m a.1)) ((Rank.enum (Pin p)).apply_symm_apply a.2)

def hit (m : Fin u → Input p) := (formula p u).eval (data m ∘ source u)
theorem hit_iff (m : Fin u → Input p) :
    hit m = true ↔
      (∃ i, chosen (m i) = true) ∧
      ∃ j, same (m j) = true ∧ body (m j) = true ∧ ∀ k, k < j → same (m k) ≠ true := by
  rw [hit,read_data]
  exact test_iff_conditions m

variable (h : Tape p) (T : Table p) (bus : AddressWire.Bus p) (r : Header p)
local notation "V" => Assembly.gate h T (AddressWire.run (emit p u))
local notation "state" => MarkGate.point (scratchBits p u) bus r

/-- Both endpoints have identical inputs, header and bus, and all scratch
zero. The target is allowed to start either true or false. -/
theorem moves (m : Fin u → Input p) (b : Bool) :
    Moves V (state (data m) b) (state (data m) (b ^^ hit m)) :=
  MarkGate.moves (formula p u) (source u) le_rfl h T bus r (data m) b

theorem twice (m : Fin u → Input p) (b : Bool) :
    Moves V (state (data m) (b ^^ hit m)) (state (data m) b) := by
  have back := moves h T bus r m (b ^^ hit m)
  rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at back
  exact back

theorem seeded {t : ℕ} (coin : Coins p t) (u : ℕ) :
    (AddressWire.compile coin (emit p u)).run T =
      Assembly.gate (PrivateCoins.eval coin) T (AddressWire.run (emit p u)) :=
  MarkGate.seeded (formula p u) (source u) le_rfl coin T

variable [NeZero u] (keys : Fin u → Pub p) (A : Fin u → MatrixOracle.Matrix p)
    (dg : Fin u → Field p) (who : Fin u) (ct : Body p) (salt : Salt p)
    (o : Option (SlotRow p)) (ans : Bits (rowBits p))
local notation "ins" => inputs keys A dg who ct salt o ans
local notation "spec" => SynthScan.test keys A dg who ct salt o ans

theorem computes : hit ins = (spec false).flag :=
  Bool.eq_iff_iff.mpr ((hit_iff _).trans (test_iff keys A dg who ct salt o ans).symm)

theorem correct (b : Bool) :
    Moves V (state (data ins) b) (state (data ins) (spec b).flag) := by
  rw [SynthScan.test_target,← computes]
  exact moves h T bus r _ b

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
